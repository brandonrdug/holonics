/* cores.c: a crew of pinned threads that run a phase's parts at once (cores.h). */
#define _GNU_SOURCE
#include "cores/cores.h"

#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>

struct Crew {
    u32 n, *cpu;
    pthread_t *thread;
    pthread_mutex_t lock;
    pthread_cond_t wake;
    atomic_uint gen, done, sleeping, stop;
    Part *part;
    void *ctx;
    u32 parts;
};

typedef struct { Crew *crew; u32 core; } Seat;

/* How long an idle core spins before it sleeps. Under the thread sanitizer every load of a shared word takes a lock of the
 * sanitizer's own, and eleven cores polling one word kept the twelfth from ever writing it (the PC, December 7): there they sleep
 * almost at once. */
#if defined(__has_feature)
#if __has_feature(thread_sanitizer)
#define CHECKED_THREADS 1
#endif
#endif
#ifdef CHECKED_THREADS
enum { SPIN = 1u << 4 };
#else
enum { SPIN = 1u << 14 };
#endif

static void pause_a_little(void) {
#if defined(__x86_64__)
    __builtin_ia32_pause();
#endif
}

static void pin(u32 cpu) {
    cpu_set_t s;
    CPU_ZERO(&s);
    CPU_SET(cpu, &s);
    pthread_setaffinity_np(pthread_self(), sizeof s, &s);
}

static u32 first_sibling(u32 cpu) {               /* the lowest-numbered thread of cpu's physical core */
    char path[96];
    snprintf(path, sizeof path, "/sys/devices/system/cpu/cpu%u/topology/thread_siblings_list", cpu);
    FILE *f = fopen(path, "r");
    unsigned first = cpu;
    if (f) {
        if (fscanf(f, "%u", &first) != 1) first = cpu;
        fclose(f);
    }
    return first;
}

static void work(Crew *c, u32 t) {
    u32 from = (u32)((u64)c->parts * t / c->n), to = (u32)((u64)c->parts * (t + 1) / c->n);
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
        for (u32 spin = 0; (g = atomic_load(&c->gen)) == seen; spin++) {
            pause_a_little();
            if (spin < SPIN) continue;
            pthread_mutex_lock(&c->lock);           /* nothing to do for a while: sleep until the next phase */
            atomic_fetch_add(&c->sleeping, 1u);
            while (atomic_load(&c->gen) == seen) pthread_cond_wait(&c->wake, &c->lock);
            atomic_fetch_sub(&c->sleeping, 1u);
            pthread_mutex_unlock(&c->lock);
            spin = 0;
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
    Crew *c = calloc(1, sizeof *c);
    c->cpu = calloc(CPU_SETSIZE, sizeof *c->cpu);
    if (!c->cpu) { fputs("cores: out of memory\n", stderr); exit(1); }
    for (u32 cpu = 0; cpu < CPU_SETSIZE && (!want || c->n < want); cpu++)
        if (CPU_ISSET(cpu, &may) && first_sibling(cpu) == cpu) c->cpu[c->n++] = cpu;
    if (!c->n) c->cpu[c->n++] = 0;
    c->thread = calloc(c->n, sizeof *c->thread);
    pthread_mutex_init(&c->lock, NULL);
    pthread_cond_init(&c->wake, NULL);
    pin(c->cpu[0]);
    for (u32 t = 1; t < c->n; t++) {
        Seat *s = malloc(sizeof *s);
        *s = (Seat){c, t};
        if (pthread_create(&c->thread[t], NULL, sit, s)) { fputs("cores: no thread\n", stderr); exit(1); }
    }
    return c;
}

u32 crew_size(const Crew *c) { return c ? c->n : 1; }

u32 crew_cpu(const Crew *c, u32 core) { return c ? c->cpu[core] : 0; }

void crew_run(Crew *c, u32 parts, Part *part, void *ctx) {
    if (!c || c->n == 1 || parts < 2) { part(ctx, 0, 0, parts); return; }
    c->part = part, c->ctx = ctx, c->parts = parts;
    atomic_store(&c->done, 0u);
    atomic_fetch_add(&c->gen, 1u);
    if (atomic_load(&c->sleeping)) {
        pthread_mutex_lock(&c->lock);
        pthread_cond_broadcast(&c->wake);
        pthread_mutex_unlock(&c->lock);
    }
    work(c, 0);
    while (atomic_load(&c->done) != c->n - 1) pause_a_little();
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
