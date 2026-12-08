/* places.h: a number's places on a ring located from what she heard (docs/THE_LAW.md, a number's places; experiment 12,
 * reference/derive.py places).
 *
 * Families. At each line the world answers after a turn, for each landmark heard before the turn (a symbol, or a road: a symbol
 * heard right after another, at its last place), w is the symbol just before the turn, u the symbol just beyond the landmark (before
 * its first symbol), and y the last symbol of the world's answer before its line's end: the family keeps one landing y for each
 * (w, u), worn as line 5 wears (the same again one deeper, another one shallower, let go at nought and set by the next).
 * The class: a family's unit is a w whose landings hold two or more symbols and move none; a full cycle is a w whose moves, followed
 * from the unit, come back to it through every symbol the unit holds. The first family with a unit and a full cycle is the class;
 * from then on only its own family is worn. Its candidates for the step are its full cycles, each ordering a ring from the unit, a
 * symbol's count its steps from the unit.
 * Stretches: runs of a ring's symbols. Read back from the turn: the stretch between a landmark's last place and the turn, then the
 * stretch beyond the landmark, and one more wherever the landmark lies right beyond the last; place k is the k-th symbol back.
 * Ways: a landmark's stretches meet in one of the ring's own moves: turned (each place's counts dealt on its ring), turned back
 * (every stretch with the landmark beyond it is dealt the other way round) or scaled (each count of a place of one stretch passes
 * the whole other, shifted by its place). The counts on ring k lap onto ring k + 1 (experiment 2), those dealt the other way lap
 * back, and a lap back past the top writes nothing. Under every candidate each landmark keeps the answers it was tried on and how
 * many each way agreed with; where a way agreed, what the world wrote before the answer's stretch (the lead, eight symbols at most)
 * and the symbol after it (the tail) are worn. The step is the candidate whose ring the class's own landmark missed least, then
 * agreed with most. Writing, at a turn: among the landmarks whose way agreed more often than it missed and whose stretches fit,
 * the one that agreed most (the first heard among equals) writes its lead, the rings from the top, and its tail.
 *
 * Twin: an adding machine's wheels (Pascal's: a wheel a place, a carry where a wheel passes nought; Leibniz's: a product by
 * passes), the operation chosen by fit from a fixed set. Here the wheel is not given: which symbols turn, their order, the unit and
 * the step are located from what she heard; the ways are the ring's own moves (a turn, its crossing the other way, a scaling).
 *
 * Symbols are held in the order first met, then roads in the order met (nl = k + room for roads); that order is the order among
 * equals. The lane steps below are the module's own: the processor runs them lane after lane and the card runs them from
 * places.card.c. Whole numbers only; a count dealt the other way is counted apart, never given a sign.
 */
#ifndef PLACES_H
#define PLACES_H

#include "card/card.h"

#include <stdint.h>

typedef uint32_t u32;
typedef uint64_t u64;

enum { PL_NONE = UINT32_MAX, PL_TURN = 256, PL_WAYS = 3, PL_LEAD = 8, PL_LEADW = PL_LEAD + 2 };
enum { PL_TURNED, PL_BACK, PL_SCALED };

/* What a lane sees. fam: per landmark, w and u, a landing and its depth; tried: per candidate (its step's symbol) and landmark;
 * agree: per candidate, landmark and way; lead: the same, its length, up to PL_LEAD symbols and its depth; tail: a symbol and its
 * depth. ring: per candidate, its length (nought: no full cycle), its symbols from the unit, and each symbol's count (PL_NONE: off
 * the ring). p: the passage the turn closed (symbols by their place in the order met; PL_NONE where never met); a: the world's
 * answer to its line's end; list: the landmarks heard in the passage, in the order first heard, each with the symbol beyond it
 * (only up to the passage's last symbol, for the families); roads: each road's two symbols. out and scratch: each lane its own
 * `each` and `outs` words. */
typedef struct {
    u32 *fam, *tried, *agree, *lead, *tail, *ring, *out, *scratch;
    const u32 *p, *a, *list, *roads, *held;
    u32 k, nl, np, na, nlist, w, y, newline, cls, unit, nheld, step, force, given, each, outs;
} PlLanes;

static inline u32 *pl_cell(const PlLanes *L, u32 l, u32 w, u32 u) { return &L->fam[(((u64)l * L->k + w) * L->k + u) * 2]; }

static inline void pl_wear(u32 *at, u32 y) {          /* line 5 on one landing */
    if (at[0] == PL_NONE || !at[1]) at[0] = y, at[1] = 1;
    else if (at[0] == y) at[1]++;
    else at[1]--;
}

/* The landmark's symbols: one, or a road's two. */
static inline u32 pl_text(const PlLanes *L, u32 l, u32 *t) {
    if (l < L->k) return t[0] = l, 1;
    return t[0] = L->roads[2 * (l - L->k)], t[1] = L->roads[2 * (l - L->k) + 1], 2;
}

/* The full cycle of move g through unit e in landmark l's family, its symbols into `o`: its length, or nought. `held`: k flags,
 * the symbols the unit holds, and the unit; nheld of them. */
static inline u32 pl_cycle(const PlLanes *L, u32 l, u32 e, u32 g, const u32 *held, u32 nheld, u32 *o) {
    u32 ever = 0, n = 1;
    for (u32 u = 0; u < L->k; u++) ever += pl_cell(L, l, g, u)[0] != PL_NONE;
    o[0] = e;
    for (;;) {
        const u32 *c = pl_cell(L, l, g, o[n - 1]);
        if (c[0] == PL_NONE || !c[1] || c[0] == e || n > ever || n >= L->k) break;
        o[n++] = c[0];
    }
    const u32 *c = pl_cell(L, l, g, o[n - 1]);
    if (n <= 2 || c[0] == PL_NONE || !c[1] || c[0] != e || n != nheld) return 0;
    for (u32 j = 0; j < n; j++)
        if (!held[o[j]]) return 0;
    return n;
}

/* The unit's held symbols into `held` (k flags, the unit among them): their number, or nought if fewer than two or one is moved. */
static inline u32 pl_held(const PlLanes *L, u32 l, u32 e, u32 *held) {
    u32 n = 0;
    for (u32 u = 0; u < L->k; u++) {
        const u32 *c = pl_cell(L, l, e, u);
        held[u] = c[0] != PL_NONE && c[1];
        if (held[u] && c[0] != u) return 0;
        n += held[u];
    }
    if (n < 2) return 0;
    u32 unit = !held[e];
    held[e] = 1;
    return n + unit;
}

/* The stretches of landmark l in passage p under a ring (`at`: each symbol's count or PL_NONE), as (start, end) pairs into `st`,
 * the one between the landmark and the turn first: their number, or nought where they do not fit. */
static inline u32 pl_stretches(const PlLanes *L, const u32 *p, u32 np, u32 l, const u32 *at, u32 *st) {
    u32 t[2], nt = pl_text(L, l, t), last = PL_NONE, n = 0;
    for (u32 i = 0; i + nt <= np; i++)
        if (p[i] == t[0] && (nt == 1 || p[i + 1] == t[1])) last = i;
    if (last == PL_NONE) return 0;
    for (u32 i = last + nt; i < np; i++)
        if (p[i] != PL_NONE && at[p[i]] != PL_NONE && (i == last + nt || p[i - 1] == PL_NONE || at[p[i - 1]] == PL_NONE)) {
            if (n++) return 0;
            u32 j = i;
            while (j < np && p[j] != PL_NONE && at[p[j]] != PL_NONE) j++;
            st[0] = i, st[1] = j;
        }
    if (n != 1) return 0;
    for (u32 j = last;;) {
        u32 s = j;
        while (s > 0 && p[s - 1] != PL_NONE && at[p[s - 1]] != PL_NONE) s--;
        if (s == j) return n > 1 ? n : 0;
        st[2 * n] = s, st[2 * n + 1] = j, n++;
        if (s < nt || p[s - nt] != t[0] || (nt == 2 && p[s - 1] != t[1])) return n;
        j = s - nt;
    }
}

/* The stretches met in a way, under a ring of `size` symbols: its places, top first, as counts into `digits`; their number, or
 * PL_NONE where a lap back passes the top. `on`, `back`: room for np + 8 counts each. */
static inline u32 pl_value(u32 way, const u32 *p, const u32 *st, u32 nst, const u32 *at, u32 size, u32 np, u32 *on, u32 *back,
                           u32 *digits) {
    u32 room = np + 8, top = 0;
    for (u32 j = 0; j < room; j++) on[j] = back[j] = 0;
    if (way == PL_SCALED) {
        on[0] = 1, top = 1;
        for (u32 i = 0; i < nst; i++) {
            u32 len = st[2 * i + 1] - st[2 * i], ntop = top + len;
            for (u32 j = 0; j < ntop + 1 && j < room; j++) back[j] = 0;
            for (u32 a = 0; a < top; a++)
                for (u32 b = 0; b < len; b++) back[a + b] += on[a] * at[p[st[2 * i + 1] - 1 - b]];
            u32 carry = 0;
            for (u32 j = 0; j < ntop || carry; j++) {
                u32 v = back[j] + carry;
                on[j] = v % size, carry = v / size;
                if (j + 1 > top) top = j + 1;
            }
            if (ntop > top) top = ntop;
            for (u32 j = 0; j < room; j++) back[j] = 0;
        }
    } else
        for (u32 i = 0; i < nst; i++) {
            u32 *dealt = way == PL_BACK && i + 1 < nst ? back : on, len = st[2 * i + 1] - st[2 * i];
            for (u32 b = 0; b < len; b++) dealt[b] += at[p[st[2 * i + 1] - 1 - b]];
            if (len > top) top = len;
        }
    u32 n = 0;
    for (u32 j = 0; j < room - 1 && (j < top || on[j] || back[j]); j++) {
        if (on[j] >= back[j]) {
            u32 d = on[j] - back[j];
            digits[n++] = d % size, on[j + 1] += d / size;
        } else {
            u32 d = back[j] - on[j];
            digits[n++] = (size - d % size) % size, back[j + 1] += (d + size - 1) / size;
        }
        if (j + 1 >= top && back[j + 1] && !on[j + 1]) return PL_NONE;
    }
    while (n > 1 && !digits[n - 1]) n--;
    for (u32 j = 0; j < n / 2; j++) {
        u32 s = digits[j];
        digits[j] = digits[n - 1 - j], digits[n - 1 - j] = s;
    }
    return n;
}

/* A ring row: its length, then k symbols from the unit, then k counts. */
static inline u32 *pl_ring(const PlLanes *L, u32 g) { return &L->ring[(u64)g * (2 * L->k + 1)]; }

/* Gather: landmark i of the list wears its family's landing. */
static inline void pl_gather_lane(const PlLanes *L, u32 i) {
    if (i < L->nlist) pl_wear(pl_cell(L, L->list[2 * i], L->w, L->list[2 * i + 1]), L->y);
}

/* Class: landmark i of the list, its first unit (in the order met) that has a full cycle, or PL_NONE, into out[i]. */
static inline void pl_unit_lane(const PlLanes *L, u32 i) {
    if (i >= L->nlist) return;
    u32 l = L->list[2 * i], *held = L->scratch + (u64)i * L->each, *o = held + L->k;
    L->out[i] = PL_NONE;
    for (u32 e = 0; e < L->k; e++) {
        u32 n = pl_held(L, l, e, held);
        if (!n) continue;
        for (u32 g = 0; g < L->k; g++)
            if (pl_cycle(L, l, e, g, held, n, o)) {
                L->out[i] = e;
                return;
            }
    }
}

/* Candidates: move g's full cycle through the class's unit and the symbols it held when the class was found, as ring row g. */
static inline void pl_cycle_lane(const PlLanes *L, u32 g) {
    if (g >= L->k) return;
    u32 *r = pl_ring(L, g);
    r[0] = pl_cycle(L, L->cls, L->unit, g, L->held, L->nheld, r + 1);
    for (u32 u = 0; u < L->k; u++) r[1 + L->k + u] = PL_NONE;
    for (u32 j = 0; j < r[0]; j++) r[1 + L->k + r[1 + j]] = j;
}

/* The answer split under a ring: where its stretch starts and ends. */
static inline void pl_split(const PlLanes *L, const u32 *at, u32 *s, u32 *e) {
    u32 i = 0;
    while (i < L->na && (L->a[i] == PL_NONE || at[L->a[i]] == PL_NONE)) i++;
    u32 j = i;
    while (j < L->na && L->a[j] != PL_NONE && at[L->a[j]] != PL_NONE) j++;
    *s = i, *e = j;
}

/* Tries: candidate g = v / nlist and landmark i = v % nlist: tried, and each way that agreed with the world's answer. */
static inline void pl_try_lane(const PlLanes *L, u32 v) {
    if (v >= L->k * L->nlist) return;
    u32 g = v / L->nlist, i = v % L->nlist, l = L->list[2 * i], *r = pl_ring(L, g);
    if (!r[0]) return;
    const u32 *at = r + 1 + L->k;
    u32 *st = L->scratch + (u64)v * L->each, *on = st + 2 * (L->np + 1), *back = on + L->np + 8, *dig = back + L->np + 8;
    u32 nst = pl_stretches(L, L->p, L->np, l, at, st);
    if (!nst) return;
    u64 gl = (u64)g * L->nl + l;
    L->tried[gl]++;
    u32 s, e;
    pl_split(L, at, &s, &e);
    for (u32 w = 0; w < PL_WAYS; w++) {
        u32 n = pl_value(w, L->p, st, nst, at, r[0], L->np, on, back, dig), same = n == e - s;
        for (u32 j = 0; same && j < n; j++) same = r[1 + dig[j]] == L->a[s + j];
        if (!same) continue;
        u64 c = gl * PL_WAYS + w;
        L->agree[c]++;
        if (s <= PL_LEAD) {
            u32 *ld = L->lead + c * PL_LEADW, eq = ld[0] == s;
            for (u32 j = 0; eq && j < s; j++) eq = ld[1 + j] == L->a[j];
            if (ld[0] == PL_NONE || !ld[PL_LEADW - 1]) {
                ld[0] = s, ld[PL_LEADW - 1] = 1;
                for (u32 j = 0; j < s; j++) ld[1 + j] = L->a[j];
            } else if (eq) ld[PL_LEADW - 1]++;
            else ld[PL_LEADW - 1]--;
        }
        pl_wear(L->tail + c * 2, e < L->na ? L->a[e] : L->newline);
    }
}

/* The step: among the candidates, the one whose ring the class's landmark missed least, then agreed with most (the first met
 * among equals); out[0], or PL_NONE. With a ring given, candidate 0. */
static inline void pl_step_lane(const PlLanes *L, u32 v) {
    if (v) return;
    u32 best = PL_NONE, bm = 0, bk = 0;
    for (u32 g = 0; g < L->k; g++) {
        if (!pl_ring(L, g)[0]) continue;
        if (L->given != PL_NONE) {
            best = g;
            break;
        }
        u64 gl = (u64)g * L->nl + L->cls;
        u32 t = L->tried[gl], kk = 0;
        for (u32 w = 0; w < PL_WAYS; w++)
            if (L->agree[gl * PL_WAYS + w] > kk) kk = L->agree[gl * PL_WAYS + w];
        if (!t || (L->force != PL_NONE && L->force != g)) continue;
        if (best == PL_NONE || t - kk < bm || (t - kk == bm && kk > bk)) best = g, bm = t - kk, bk = kk;
    }
    L->out[0] = best;
}

/* A landmark's way under the step: the way that agreed most (the first among equals), if it agreed more often than it missed. */
static inline u32 pl_way(const PlLanes *L, u32 l) {
    u64 gl = (u64)L->step * L->nl + l;
    u32 best = 0;
    for (u32 w = 1; w < PL_WAYS; w++)
        if (L->agree[gl * PL_WAYS + w] > L->agree[gl * PL_WAYS + best]) best = w;
    return 2 * (u64)L->agree[gl * PL_WAYS + best] > L->tried[gl] ? best : PL_NONE;
}

/* Writes: landmark i of the list, its way and value under the step into its out row: agreements (PL_NONE: none), way, places. */
static inline void pl_write_lane(const PlLanes *L, u32 i) {
    if (i >= L->nlist) return;
    u32 *o = L->out + (u64)i * L->outs, l = L->list[2 * i], *r = pl_ring(L, L->step), w = pl_way(L, l);
    o[0] = PL_NONE;
    if (w == PL_NONE) return;
    u32 *st = L->scratch + (u64)i * L->each, *on = st + 2 * (L->np + 1), *back = on + L->np + 8;
    u32 nst = pl_stretches(L, L->p, L->np, l, r + 1 + L->k, st);
    if (!nst) return;
    u32 n = pl_value(w, L->p, st, nst, r + 1 + L->k, r[0], L->np, on, back, o + 3);
    if (n == PL_NONE) return;
    o[0] = L->agree[((u64)L->step * L->nl + l) * PL_WAYS + w], o[1] = w, o[2] = n;
}

/* The pick: the listed landmark whose way agreed most, the first heard among equals; its place in the list into out[nlist * outs]. */
static inline void pl_pick_lane(const PlLanes *L, u32 v) {
    if (v) return;
    u32 best = PL_NONE;
    for (u32 i = 0; i < L->nlist; i++) {
        u32 a = L->out[(u64)i * L->outs];
        if (a != PL_NONE && (best == PL_NONE || a > L->out[(u64)best * L->outs])) best = i;
    }
    L->out[(u64)L->nlist * L->outs] = best;
}

typedef struct {
    u32 k, nl, nseen, nroads, records, at_class, at_ring, force, given, ngiven, newline;
    u32 index[PL_TURN + 1], *sym, *road, *roads;   /* symbols in the order met; each (symbol, symbol)'s road; each road's two */
    u32 *fam, *tried, *agree, *lead, *tail, *ring, *out, *scratch, *list, *pos, *givens;
    u32 *p, np, cap, *prompt, nprompt, promptcap, *a, na, acap, *pass, passcap, answering, last;
    u32 listcap, outcap, scratchcap;
    u32 cls, unit, step, *held, nheld;             /* the class's landmark and unit, and what the unit held when it was found;
                                                    * the step (a symbol), PL_NONE until found */
    Card *card;
    u64 dfam, dtried, dagree, dlead, dtail, dring, dout, dscratch, dlist, dp, da, droads, dheld;
    size_t outroom, scratchroom, ioroom;
} Places;

extern const CardLane places_lanes[];

/* Room for k symbols and that many roads. force: a symbol taken as the step whatever it misses (PL_NONE: none); given: a ring given
 * by these symbols in order (NULL: located), of `ngiven`. */
void pl_init(Places *s, u32 k, u32 roads, u32 force, const u32 *given, u32 ngiven, Card *card);
void pl_free(Places *s);
void pl_hear(Places *s, u32 x);                    /* the world said x (a byte) or let go (PL_TURN) */
u32 pl_write(Places *s, const u32 *prompt, u32 n, u32 *out, u32 most);  /* she writes after the heard passage and this prompt,
                                                    * nothing learned: the symbols into out, their number, or PL_NONE */
u32 pl_tried(Places *s, u32 g, u32 l);             /* read back: answers tried under candidate g at landmark l */
u32 pl_agreed(Places *s, u32 g, u32 l, u32 way);
u32 pl_candidate(Places *s, u32 g, u32 *ring);     /* candidate g's ring (symbols) into `ring`: its length, nought if none */
u32 pl_way_of(Places *s, u32 l);                   /* landmark l's way under the step, or PL_NONE */
#endif
