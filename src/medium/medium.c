/* medium.c: the dealer and the meeting (medium.h). */
#include "medium/medium.h"

static size_t sum(size_t a, size_t b) { size_t z; HELD_ADD(&z, a, b, "a dealer's position"); return z; }

static bool owed_more(const Owed *a, const Owed *b) { return sum(a->owed, b->paid) > sum(b->owed, a->paid); }

void medium_deal(size_t *got, size_t n, const size_t *width, Owed *at, size_t k) {
    size_t total = 0;
    for (size_t i = 0; i < k; i++) total = sum(total, width[i]);
    if (!total) return;
    for (size_t c = 0; c < n; c++) {
        size_t best = 0;
        for (size_t i = 0; i < k; i++) {
            at[i].owed = sum(at[i].owed, width[i]);
            if (i && owed_more(&at[i], &at[best])) best = i;
        }
        at[best].paid = sum(at[best].paid, total), got[best] = sum(got[best], 1);
        size_t met = at[best].owed < at[best].paid ? at[best].owed : at[best].paid;
        at[best].owed -= met, at[best].paid -= met;
    }
}

void medium_meet(size_t *fore, size_t *back, size_t *heat) {
    size_t met = *fore < *back ? *fore : *back;
    *fore -= met, *back -= met, *heat = sum(*heat, sum(met, met));
}
