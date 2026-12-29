/* Registration of two live series of observations. Both directions of
 * delay cost the same. No names, tokens or timestamps enter the fit. */
#ifndef TRANSPORT_ALIGNMENT_H
#define TRANSPORT_ALIGNMENT_H

#include "transport/relation.h"

typedef struct Offset Offset;
typedef struct ApproxLag ApproxLag;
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
    ApproxLag *apx;
    size_t apx_n, apx_cap;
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

/* Tier 2 residual-bounded centered-Gram lag alignment (integer, zero-float,
 * permutation- and scale-invariant). Used when exact Q-rank refuses noise. */
typedef struct { Ratio delay; size_t score_q16, peak_ratio_q16, n_obs, from, to; bool sealed; } ApproxReg;
typedef struct { size_t from, to, n_obs, score_q16; Ratio delay; size_t *pos_w, *neg_w, *mu_y, *mu_x, var_x_sum; bool sealed; } ApproxMap;

void alignment_init(Alignment *s, size_t from, size_t to);
void alignment_hear(Alignment *s, const size_t *y, const size_t *x);
Registration alignment_read(const Alignment *s);
/* Close a successful calibration into an independent, sealed relation.
 * On a tie or insufficient evidence it stays open and returns false. */
bool alignment_take(Alignment *s, Relation *out);
ApproxReg alignment_read_approx(const Alignment *s);
bool alignment_take_approx(Alignment *s, ApproxMap *out);
void approx_map_free(ApproxMap *m);
void approx_map_project(const ApproxMap *m, const size_t *x, size_t *y_pos, size_t *y_neg);
void alignment_free(Alignment *s);
#endif
