/* cores.c: a crew of pinned threads that run a phase's parts at once (cores.h). */
#define _GNU_SOURCE
#include "cores/cores.h"

#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>

struct Crew {
    size_t n, *cpu;
    bool sleeps;                                 /* an idle core sleeps at once: it shares its core, or the sanitizer watches */
    pthread_t *thread;
    pthread_mutex_t lock;
    pthread_cond_t wake;
    atomic_uint gen, done, sleeping, risen, stop, spin; /* risen: sleepers up this phase; spin: pauses before a core sleeps */
    atomic_uint held;                            /* a thread is running a phase on the crew */
    Part *part; void *ctx; size_t parts;           /* the phase: its parts and what they work on */
    Weight *before;                              /* the weight of the parts before each, or none: every part weighs alike */
    cpu_set_t may, free;                         /* the cores the program may use, and those of them no crew thread sits on */
};

typedef struct { Crew *crew; size_t core; } Seat;

/* An idle core spins as long as a wake takes (the last one measured, counted by the caller in the same pauses), so a phase within
 * it pays nothing and one after it pays the wake once more: the ski rental. The last and not the most ever measured: one wake the
 * system slowed kept eleven cores spinning through 29% of a hearing's time on the processor (December 14). Under the thread
 * sanitizer every load of a shared word takes a lock of its own, and eleven cores polling one word kept the twelfth from ever
 * writing it (the PC, December 7): there they sleep at once. */
#if defined(__has_feature)
#if __has_feature(thread_sanitizer)
#define CHECKED_THREADS true
#endif
#endif
#ifndef CHECKED_THREADS
#define CHECKED_THREADS false
#endif

static void pause_a_little(void) {
#if defined(__x86_64__)
    __builtin_ia32_pause();
#endif
}

static void pin(size_t cpu) {
    cpu_set_t s;
    CPU_ZERO(&s);
    CPU_SET(cpu, &s);
    pthread_setaffinity_np(pthread_self(), sizeof s, &s);
}

static size_t first_sibling(size_t cpu) {               /* the lowest-numbered thread of cpu's physical core */
    const char *form = "/sys/devices/system/cpu/cpu%zu/topology/thread_siblings_list";
    char path[snprintf(NULL, 0, form, cpu) + 1];      /* as long as the path is */
    FILE *f = (snprintf(path, sizeof path, form, cpu), fopen(path, "r"));
    size_t first = cpu;
    if (f) {
        if (fscanf(f, "%zu", &first) != 1) first = cpu;
        fclose(f);
    }
    return first;
}

/* Where core t's run of parts starts: the first part whose weight before it reaches t shares of the whole, by halving. */
static size_t run_from(const Crew *c, size_t t) {
    size_t w = c->before ? c->before(c->ctx, c->parts) : c->parts, share = w / c->n * t + w % c->n * t / c->n; /* t shares of w, whole */
    if (!c->before) return share;
    if (t == c->n) return c->parts;
    size_t lo = 0, hi = c->parts;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (c->before(c->ctx, mid) < share) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

static void work(Crew *c, size_t t) {
    size_t from = run_from(c, t), to = run_from(c, t + 1);
    if (from < to) c->part(c->ctx, t, from, to);
}

static void *sit(void *arg) {
    Seat *s = arg;
    Crew *c = s->crew;
    size_t t = s->core, seen = 0;
    free(s);
    pin(c->cpu[t]);
    for (;;) {
        size_t g;
        for (size_t spin = 0; (g = atomic_load(&c->gen)) == seen; spin++) {
            pause_a_little();
            if (!c->sleeps && spin < atomic_load_explicit(&c->spin, memory_order_relaxed)) continue;
            pthread_mutex_lock(&c->lock);           /* nothing to do for a while: sleep until the next phase */
            atomic_fetch_add(&c->sleeping, 1u);
            while (atomic_load(&c->gen) == seen) pthread_cond_wait(&c->wake, &c->lock);
            atomic_fetch_sub(&c->sleeping, 1u), atomic_fetch_add(&c->risen, 1u);
            pthread_mutex_unlock(&c->lock);
            spin = 0;
        }
        seen = g;
        if (atomic_load(&c->stop)) return NULL;
        work(c, t);
        atomic_fetch_add(&c->done, 1u);
    }
}

Crew *crew_open(size_t want) {
    cpu_set_t may;
    if (sched_getaffinity(0, sizeof may, &may)) { CPU_ZERO(&may); CPU_SET(0, &may); }
    Crew *c = calloc(1, sizeof *c);
    c->may = may;
    c->cpu = calloc(CPU_SETSIZE + (size_t)want, sizeof *c->cpu);
    if (!c->cpu) { fputs("cores: out of memory\n", stderr); exit(1); }
    /* An assigned set can contain just the second hardware thread
     * of each core. Seat the first permitted sibling on each core.
     * Falling back to CPU zero could pin outside the assignment. */
    cpu_set_t represented, seated;
    CPU_ZERO(&represented);
    CPU_ZERO(&seated);
    for (size_t cpu = 0; cpu < CPU_SETSIZE && (!want || c->n < want); cpu++) {
        if (!CPU_ISSET(cpu,&may)) continue;
        size_t core = first_sibling(cpu);
        if (core >= CPU_SETSIZE) core = cpu;
        if (CPU_ISSET(core,&represented)) continue;
        CPU_SET(core,&represented);
        CPU_SET(cpu,&seated);
        c->cpu[c->n++] = cpu;
    }
    if (!c->n) { fputs("cores: no permitted processor\n",stderr); exit(1); }
    c->sleeps = CHECKED_THREADS;
    for (size_t cpu = 0; cpu < CPU_SETSIZE && c->n < want; cpu++) /* more than the cores: each core's other threads, and a thread
                                                                  * idle sleeps at once, for the core it shares */
        if (CPU_ISSET(cpu, &may) && !CPU_ISSET(cpu, &seated)) c->cpu[c->n++] = cpu, c->sleeps = true;
    for (size_t threads = c->n; c->n < want; c->n++) c->cpu[c->n] = c->cpu[c->n % threads], c->sleeps = true; /* more than the
                                                  * threads there are: round again */
    c->free = may;
    for (size_t t = 0; t < c->n; t++) CPU_CLR(c->cpu[t], &c->free);
    if (!CPU_COUNT(&c->free)) c->free = may;      /* every thread sat on: work beside goes anywhere */
    c->thread = calloc(c->n, sizeof *c->thread);
    pthread_mutex_init(&c->lock, NULL);
    pthread_cond_init(&c->wake, NULL);
    pin(c->cpu[0]);
    for (size_t t = 1; t < c->n; t++) {
        Seat *s = malloc(sizeof *s);
        *s = (Seat){c, t};
        if (pthread_create(&c->thread[t], NULL, sit, s)) { fputs("cores: no thread\n", stderr); exit(1); }
    }
    return c;
}

size_t crew_size(const Crew *c) { return c ? c->n : 1; }

void crew_run(Crew *c, size_t parts, Part *part, void *ctx) { crew_weighed(c, parts, NULL, part, ctx); }

void crew_weighed(Crew *c, size_t parts, Weight *before, Part *part, void *ctx) {
    if (!c || c->n == 1 || parts < 2 || atomic_exchange(&c->held, 1u)) { part(ctx, 0, 0, parts); return; } /* or another thread
                                                  * holds the crew: the caller alone, whose result is the same */
    c->part = part, c->ctx = ctx, c->parts = parts, c->before = before;
    atomic_store(&c->done, 0u), atomic_store(&c->risen, 0u);
    atomic_fetch_add(&c->gen, 1u);
    unsigned asleep = atomic_load(&c->sleeping), took = 0; /* unmeasured if a core did its part and slept again first */
    if (asleep) {
        pthread_mutex_lock(&c->lock), pthread_cond_broadcast(&c->wake), pthread_mutex_unlock(&c->lock);
        while (!c->sleeps && atomic_load(&c->risen) < asleep && atomic_load(&c->done) != c->n - 1) pause_a_little(), took++;
        if (atomic_load(&c->risen) >= asleep) atomic_store(&c->spin, took);
    }
    work(c, 0);
    while (atomic_load(&c->done) != c->n - 1)
        if (!c->sleeps) pause_a_little();
        else sched_yield();
    atomic_store(&c->held, 0u);
}

void crew_close(Crew *c) {
    if (!c) return;
    atomic_store(&c->stop, 1u);
    atomic_fetch_add(&c->gen, 1u);
    pthread_mutex_lock(&c->lock);
    pthread_cond_broadcast(&c->wake);
    pthread_mutex_unlock(&c->lock);
    for (size_t t = 1; t < c->n; t++) pthread_join(c->thread[t], NULL);
    pthread_mutex_destroy(&c->lock);
    pthread_cond_destroy(&c->wake);
    free(c->thread), free(c->cpu), free(c);
}

void crew_loose(const Crew *c) { if (c) pthread_setaffinity_np(pthread_self(), sizeof c->may, &c->may); }

struct Aside { pthread_t thread; void (*fn)(void *); void *ctx; };

static void *aside_run(void *arg) {
    Aside *a = arg;
    a->fn(a->ctx);
    return NULL;
}

Aside *aside_begin(const Crew *c, void (*fn)(void *ctx), void *ctx) {
    Aside *a = malloc(sizeof *a);
    pthread_attr_t at;
    bool made = a && !pthread_attr_init(&at);
    if (made && c) pthread_attr_setaffinity_np(&at, sizeof c->free, &c->free); /* not on a crew thread's: a crew thread woken
                                                  * where work beside runs waited for the system to give it back its thread, a
                                                  * hundred thousand pauses and more, 876 times in one hearing (December 15) */
    if (a) *a = (Aside){.fn = fn, .ctx = ctx};
    made = made && !pthread_create(&a->thread, &at, aside_run, a);
    if (a && (pthread_attr_destroy(&at), made)) return a;
    free(a), fn(ctx);
    return NULL;
}

void aside_end(Aside *a) {
    if (a) pthread_join(a->thread, NULL), free(a);
}
