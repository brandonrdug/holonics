/* cores.h: the processor's cores as one of her media (docs/NETWORK.md, module `cores`).
 *
 * A crew is one thread on each physical core the program may use, the first thread of each core's siblings, each pinned to its
 * core; the caller is core 0. A phase is a run of parts: core t takes the t-th of equal runs in order, works them, and the phase
 * ends when every core has. A part touches only what it owns (a contact, a ring), so a phase needs no lock and its result is the
 * same on any number of cores. Runs may instead be of equal work, when the caller says what the parts before each weigh: core t
 * then takes the parts whose weight before them lies in the t-th of equal shares of the whole. Between phases an idle core spins
 * as long as a wake last took, then sleeps until the next. */
#ifndef CORES_H
#define CORES_H

#include "number/number.h"

typedef void Part(void *ctx, size_t core, size_t from, size_t to);  /* parts [from, to), worked on core `core` */
typedef size_t Weight(void *ctx, size_t part);         /* the work of the parts before `part`, never less than of those before part - 1 */
typedef struct Crew Crew;

Crew *crew_open(size_t want);                       /* want 0: every physical core; else `want` threads on them in order, then on
                                                  * each core's other threads, round again past the last: more threads than
                                                  * there are check that a phase's result does not hang on how its parts are
                                                  * split, some cores given none */
size_t crew_size(const Crew *c);                    /* its cores; a null crew is the caller alone */
void crew_run(Crew *c, size_t parts, Part *part, void *ctx); /* one phase, ended on every core when it returns; where another
                                                  * thread is running a phase, the caller works this one alone as core 0, so two
                                                  * threads run phases at once only on parts that share no core's room */
void crew_weighed(Crew *c, size_t parts, Weight *before, Part *part, void *ctx); /* the same, each core a run of equal work */
void crew_close(Crew *c);
void crew_loose(const Crew *c);                     /* the caller on any core the crew may use (a fork keeps core 0's pin) */

/* Work beside: fn on a thread of its own, on any core the crew may use, while the caller goes on (fn may run the crew's phases, the
 * caller leaving it alone) till the caller waits for it; worked at once where no thread can be had. */
typedef struct Aside Aside;
Aside *aside_begin(const Crew *c, void (*fn)(void *ctx), void *ctx);
void aside_end(Aside *a);

#endif
