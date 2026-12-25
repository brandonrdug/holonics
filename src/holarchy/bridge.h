/* Age-0 Level-1 -> Level-0 PathWitness bridge (Age0DoobTelescope.lean, TransferPrice.lean).
 * Ephemeral per-passage state: cleared on reset, zero durable state. */
#ifndef HOLARCHY_BRIDGE_H
#define HOLARCHY_BRIDGE_H

#include "number/number.h"
#include <stdbool.h>
#include <stddef.h>

typedef unsigned _BitInt(SPAN_PLACES << 1 << 1) BridgeWide;

typedef struct {
    size_t key, stamp;
    BridgeWide a, b, c, d;
} BridgeSlot;

typedef struct {
    Count sum, residue, a, b, tmp;
    size_t wave, share;
} BridgeSplit;

typedef struct {
    BridgeSlot *node_tab, *unit_tab;
    size_t node_cap, node_mask, node_used;
    size_t unit_cap, unit_mask, unit_used;
    size_t *unit_list, unit_list_cap;
    BridgeWide *branch, *branch_str;
    size_t branch_cap;
    size_t *last_base, *last_guided, *last_str, *last_tmp;
    size_t last_cap, last_n;
    size_t gen;
    bool open, blended, has_ord, has_str, saw_word;
    bool carry_valid;
    size_t carry_base, carry_ord, carry_str;
    BridgeWide root_paid, admitted, weighted_mass;
    BridgeWide ord_admitted, str_admitted, ord_wmass, str_wmass;
    size_t root_count, root_total;
    Count upper, lower, str_w, tmp_sum;
    BridgeSplit split;
} FaceBridge;

struct Holarchy;
struct Simplex;

void bridge_reset(FaceBridge *fb);
void bridge_free(FaceBridge *fb);
void bridge_prepare(struct Holarchy *h);
void bridge_apply(void *self, const struct Simplex *s, size_t *drive);
void bridge_follow(struct Holarchy *h, size_t said);

#endif
