/* places.card.c: the places on the card (places.h). The steps are places.h's own, the ones the processor runs. A gather lane wears
 * only its landmark's landing; a unit lane reads its landmark's family and writes its own word; a cycle lane writes its own ring
 * row; a try lane writes only its candidate and landmark's counts and worn texts; a write lane its own row; the step and the pick
 * are one lane each. No two lanes of a launch touch one word, so the result is the same in any order. */
#include "card/kernel.h"
#include "places/places.h"

KERNEL pl_gathers(PlLanes L) { pl_gather_lane(&L, thread_index()); }

KERNEL pl_units(PlLanes L) { pl_unit_lane(&L, thread_index()); }

KERNEL pl_cycles(PlLanes L) { pl_cycle_lane(&L, thread_index()); }

KERNEL pl_tries(PlLanes L) { pl_try_lane(&L, thread_index()); }

KERNEL pl_steps(PlLanes L) { pl_step_lane(&L, thread_index()); }

KERNEL pl_writes(PlLanes L) { pl_write_lane(&L, thread_index()); }

KERNEL pl_picks(PlLanes L) { pl_pick_lane(&L, thread_index()); }

#ifndef __NVPTX__
CARD_RUN(pl_gathers, PlLanes)
CARD_RUN(pl_units, PlLanes)
CARD_RUN(pl_cycles, PlLanes)
CARD_RUN(pl_tries, PlLanes)
CARD_RUN(pl_steps, PlLanes)
CARD_RUN(pl_writes, PlLanes)
CARD_RUN(pl_picks, PlLanes)
const CardLane places_lanes[] = {{"pl_gathers", pl_gathers_lane}, {"pl_units", pl_units_lane}, {"pl_cycles", pl_cycles_lane},
                                 {"pl_tries", pl_tries_lane},     {"pl_steps", pl_steps_lane}, {"pl_writes", pl_writes_lane},
                                 {"pl_picks", pl_picks_lane},     {NULL, NULL}};
#endif
