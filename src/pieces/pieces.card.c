/* pieces.card.c: the pieces on the card (pieces.h). The steps are pieces.h's own, the ones the processor runs. A split lane counts
 * only its own piece; a way lane writes its own out row, its own way's counts and worn texts, reading the keys; the wear is one
 * lane. No two lanes of a launch touch one word, so the result is the same in any order. */
#include "card/kernel.h"
#include "pieces/pieces.h"

KERNEL pc_splits(PcLanes L) { pc_split_lane(&L, thread_index()); }

KERNEL pc_ways(PcLanes L) { pc_way_lane(&L, thread_index()); }

KERNEL pc_wears(PcLanes L) { pc_wear_lane(&L, thread_index()); }

KERNEL pc_writes(PcLanes L) { pc_write_lane(&L, thread_index()); }

#ifndef __NVPTX__
CARD_RUN(pc_splits, PcLanes)
CARD_RUN(pc_ways, PcLanes)
CARD_RUN(pc_wears, PcLanes)
CARD_RUN(pc_writes, PcLanes)
const CardLane pieces_lanes[] = {{"pc_splits", pc_splits_lane}, {"pc_ways", pc_ways_lane}, {"pc_wears", pc_wears_lane},
                                 {"pc_writes", pc_writes_lane}, {NULL, NULL}};
#endif
