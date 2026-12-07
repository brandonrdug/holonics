/* cores.h: the processor's cores as one of her media (docs/NETWORK.md, module `cores`).
 *
 * A crew is one thread on each physical core the program may use, the first thread of each core's siblings, each pinned to its
 * core; the caller is core 0. A phase is a run of parts: core t takes the t-th of equal runs in order, works them, and the phase
 * ends when every core has. A part touches only what it owns (a contact, a ring), so a phase needs no lock and its result is the
 * same on any number of cores. Between phases an idle core spins a little, then sleeps until the next. */
#ifndef CORES_H
#define CORES_H

#include "number/number.h"

typedef void Part(void *ctx, u32 core, u32 from, u32 to);  /* parts [from, to), worked on core `core` */
typedef struct Crew Crew;

Crew *crew_open(u32 want);                       /* want 0: every physical core; else at most `want` of them, in order */
u32 crew_size(const Crew *c);                    /* its cores; a null crew is the caller alone */
u32 crew_cpu(const Crew *c, u32 core);           /* the processor core `core` is pinned to */
void crew_run(Crew *c, u32 parts, Part *part, void *ctx); /* one phase, ended on every core when it returns */
void crew_close(Crew *c);

#endif
