/* cores.c: a crew of pinned threads that run a phase's parts at once (cores.h). */
#define _GNU_SOURCE
#include "cores/cores.h"

#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>

struct Crew {
    u32 n, *cpu, shared;                         /* shared: more threads than cores, so an idle one sleeps at once, for its sibling */
    _Atomic u64 spin, called;                    /* called: when the last phase was; spin: in cycles, how long the last core that
                                                  * slept took to wake, as long as an idle one spins: at most twice a sleep's cost */
    pthread_t *thread;
    pthread_mutex_t lock;
    pthread_cond_t wake;
    atomic_uint gen, done, sleeping, stop;
    Part *part;
    void *ctx;
    u32 parts;
    Weight *before;                              /* the weight of the parts before each, or none: every part weighs alike */
};

typedef struct { Crew *crew; u32 core; } Seat;

static u64 cycles(void) { return __builtin_readcyclecounter(); } /* the processor's own count of its time */

static void pause_a_little(void) {
#if defined(__x86_64__)
    __builtin_ia32_pause();
#endif
}

static void pin(u32 cpu) {
    cpu_set_t s;                                 /* as many processors as the system's set holds */
    CPU_ZERO(&s);
    CPU_SET(cpu, &s);
    pthread_setaffinity_np(pthread_self(), sizeof s, &s);
}

static u32 first_sibling(u32 cpu) {               /* the lowest-numbered thread of cpu's physical core */
    char *path;
    if (asprintf(&path, "/sys/devices/system/cpu/cpu%u/topology/thread_siblings_list", cpu) < 0) refuse("memory");
    FILE *f = fopen(path, "r");
    free(path);
    unsigned first = cpu;
    if (f) {
        if (fscanf(f, "%u", &first) != 1) first = cpu;
        fclose(f);
    }
    return first;
}

/* Where core t's run of parts starts: the first part whose weight before it reaches t shares of the whole, by halving. */
static u32 run_from(const Crew *c, u32 t) {
    if (!c->before) return (u32)((u64)c->parts * t / c->n);
    if (t == c->n) return c->parts;
    u64 share = c->before(c->ctx, c->parts) * t / c->n;
    u32 lo = 0, hi = c->parts;
    while (lo < hi) {
        u32 mid = lo + (hi - lo) / 2;
        if (c->before(c->ctx, mid) < share) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

static void work(Crew *c, u32 t) {
    u32 from = run_from(c, t), to = run_from(c, t + 1);
    if (from < to) c->part(c->ctx, t, from, to);
}

static void *sit(void *arg) {
    Seat *s = arg;
    Crew *c = s->crew;
    u32 t = s->core, seen = 0;
    free(s);
    pin(c->cpu[t]);
    for (;;) {
        u32 g;
        for (u64 from = cycles(); (g = atomic_load(&c->gen)) == seen;) {
            pause_a_little();
            if (!c->shared && cycles() - from < c->n * atomic_load_explicit(&c->spin, memory_order_relaxed)) continue;
            pthread_mutex_lock(&c->lock);           /* nothing to do for a while: sleep until the next phase */
            atomic_fetch_add(&c->sleeping, 1u);
            while (atomic_load(&c->gen) == seen) pthread_cond_wait(&c->wake, &c->lock);
            atomic_fetch_sub(&c->sleeping, 1u);
            pthread_mutex_unlock(&c->lock);
            atomic_store_explicit(&c->spin, cycles() - atomic_load(&c->called), memory_order_relaxed); /* what the sleep cost */
        }
        seen = g;
        if (atomic_load(&c->stop)) return NULL;
        work(c, t);
        atomic_fetch_add(&c->done, 1u);
    }
}

Crew *crew_open(u32 want) {
    cpu_set_t may;
    if (sched_getaffinity(0, sizeof may, &may)) { CPU_ZERO(&may); CPU_SET(0, &may); }
    Crew *c = nought(1, sizeof *c);
    c->cpu = nought(CPU_SETSIZE + (size_t)want, sizeof *c->cpu);
    for (u32 cpu = 0; cpu < CPU_SETSIZE && (!want || c->n < want); cpu++)
        if (CPU_ISSET(cpu, &may) && first_sibling(cpu) == cpu) c->cpu[c->n++] = cpu;
    if (!c->n) c->cpu[c->n++] = 0;
    for (u32 cores = c->n; c->n < want; c->n++) c->cpu[c->n] = c->cpu[c->n % cores], c->shared = 1; /* more than there are: round
                                                  * again, and a core idle sleeps at once, for the core it shares */
    c->thread = nought(c->n, sizeof *c->thread);
    pthread_mutex_init(&c->lock, NULL);
    pthread_cond_init(&c->wake, NULL);
    pin(c->cpu[0]);
    for (u32 t = 1; t < c->n; t++) {
        Seat *s = resized(NULL, 1, sizeof *s);
        *s = (Seat){c, t};
        if (pthread_create(&c->thread[t], NULL, sit, s)) { fputs("cores: no thread\n", stderr); exit(1); }
    }
    return c;
}

u32 crew_size(const Crew *c) { return c ? c->n : 1; }

u32 crew_cpu(const Crew *c, u32 core) { return c ? c->cpu[core] : 0; }

void crew_run(Crew *c, u32 parts, Part *part, void *ctx) { crew_weighed(c, parts, NULL, part, ctx); }

void crew_weighed(Crew *c, u32 parts, Weight *before, Part *part, void *ctx) {
    if (!c || c->n == 1 || parts < 2) { part(ctx, 0, 0, parts); return; }
    c->part = part, c->ctx = ctx, c->parts = parts, c->before = before;
    atomic_store(&c->done, 0u);
    atomic_store(&c->called, cycles());
    atomic_fetch_add(&c->gen, 1u);
    if (atomic_load(&c->sleeping)) {
        pthread_mutex_lock(&c->lock);
        pthread_cond_broadcast(&c->wake);
        pthread_mutex_unlock(&c->lock);
    }
    work(c, 0);
    while (atomic_load(&c->done) != c->n - 1)
        if (!c->shared) pause_a_little();
        else sched_yield();
}

void crew_close(Crew *c) {
    if (!c) return;
    atomic_store(&c->stop, 1u);
    atomic_fetch_add(&c->gen, 1u);
    pthread_mutex_lock(&c->lock);
    pthread_cond_broadcast(&c->wake);
    pthread_mutex_unlock(&c->lock);
    for (u32 t = 1; t < c->n; t++) pthread_join(c->thread[t], NULL);
    pthread_mutex_destroy(&c->lock);
    pthread_cond_destroy(&c->wake);
    free(c->thread), free(c->cpu), free(c);
}
