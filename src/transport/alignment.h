/* Registration of two live series of observations. Both directions of
 * delay cost the same. No names, tokens or timestamps enter the fit. */
#ifndef TRANSPORT_ALIGNMENT_H
#define TRANSPORT_ALIGNMENT_H

#include "transport/relation.h"

typedef struct Offset Offset;
typedef struct {
    size_t from, to, width, ticks, starts;
    Offset *lag;
    size_t n, cap, *tail, have, room;
    bool issued;
    size_t dropped, elected;
    size_t *pending, waiting, reserved;
    Relation space;
    bool witnessed;
    Corroboration proof;
} Alignment;

/* A positive delay means y came later. A tie or no paid delay
 * returns a null pointer. A valid relation is borrowed until the next
 * observation. No query changes registration. */
typedef struct {
    const Relation *span;
    Ratio delay;
    size_t common, supported, refuted;
    const Relation *local;
} Registration;

void alignment_init(Alignment *s, size_t from, size_t to);
void alignment_hear(Alignment *s, const size_t *y, const size_t *x);
Registration alignment_read(const Alignment *s);
/* Close a successful calibration into an independent, sealed relation.
 * On a tie or insufficient evidence it stays open and returns false. */
bool alignment_take(Alignment *s, Relation *out);
void alignment_free(Alignment *s);
#endif
