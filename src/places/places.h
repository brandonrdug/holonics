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
 * Stretches: runs of a ring's symbols; place k of one is its k-th symbol back. A landmark holds no symbol of the ring, and reads its
 * stretches back from the turn in one of four ways. It separates them: the stretch between its last place and the turn, then the
 * stretch beyond it, and one more wherever it lies right beyond the last. Or it heads them: every stretch between its last place
 * and the turn, two or more, with no line's end in the landmark or between it and the last of them. Or it encloses a passage of
 * any symbols: those between the symbol just beyond it and that symbol's last place, on its line, and beside it the passage that
 * symbol encloses first on the line (its first two places). Or it follows stretches: the one stretch between it and the turn, then
 * every stretch before it on its line, in the order heard.
 * Ways: a landmark's stretches meet in one of the ring's own moves: turned (each place's counts dealt on its ring), turned back
 * (every stretch with the landmark beyond it is dealt the other way round) or scaled (each count of a place of one stretch passes
 * the whole other, shifted by its place); or they are swept (laid on the rings and met in the order the brush comes to them, ring
 * 0 first) or the last swept is taken. Or ring 0 keeps the clock of arrivals (line 3: whatever lies where the brush arrives has
 * met it): a passage's symbols arriving one count each (the ring's own time); the times the enclosed passage lies where the other
 * passage arrives, symbol by symbol (meets); or the stretches that arrive before the first that meets the one followed (met at;
 * none meets: nothing). A symbol never met meets nothing. The counts on ring k lap onto ring k + 1 (experiment 2), those dealt
 * the other way lap back, and a lap back past the top writes nothing.
 * Under every candidate each landmark keeps the answers it was tried on in each reading and how many each way agreed with; a way
 * agrees where its stretches are all of the answer's. Where it agreed, what the answer held before its first stretch (the lead),
 * between its first two, and after its last with the line's end (the tail) are worn, eight symbols each at most. The step is the
 * candidate whose ring the class's own landmark missed least, then agreed with most. A landmark's way is the reading and way that
 * agreed most, kept while it agreed with every answer that reading was tried on. Writing, at a turn: among the landmarks that
 * keep a way and whose stretches fit, the one that agreed most (the first heard among equals) writes its lead, the rings from the
 * top with what lies between its stretches, and its tail.
 *
 * Twin: an adding machine's wheels (Pascal's: a wheel a place, a carry where a wheel passes nought; Leibniz's: a product by
 * passes), a card sorter's passes (Hollerith's, a column a pass, the lowest first), a text search's count of matches (left to
 * right, none overlapping) and a linear search's first index, the operation chosen by fit from a fixed set. Here the wheel is not given: which symbols turn, their order, the unit and the step are located from what she heard; the
 * ways are the ring's own moves and its own time.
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

enum { PL_NONE = UINT32_MAX, PL_TURN = 256, PL_MOVES = 5, PL_READS = 4, PL_RW = 2 * PL_MOVES + 3, PL_LEAD = 8, PL_LEADW = PL_LEAD + 2 };
enum { PL_TURNED, PL_BACK, PL_SCALED, PL_SWEPT, PL_LAST, PL_ARRIVALS, PL_MEETS, PL_MET_AT };   /* ways: five on stretches, three
                                                                                              * by arrivals */
enum { PL_SEPARATES, PL_HEADS, PL_ENCLOSES, PL_FOLLOWS };   /* readings */

/* A reading and a way together (rw): the five ways separating, the five heading, then arrivals and meets enclosed, met at
 * following. */
static inline u32 pl_rw_reading(u32 rw) { return rw < 2 * PL_MOVES ? rw / PL_MOVES : rw < 2 * PL_MOVES + 2 ? PL_ENCLOSES : PL_FOLLOWS; }
static inline u32 pl_rw_way(u32 rw) { return rw < 2 * PL_MOVES ? rw % PL_MOVES : PL_ARRIVALS + rw - 2 * PL_MOVES; }

/* What a lane sees. fam: per landmark, w and u, a landing and its depth; tried: per candidate (its step's symbol), landmark and
 * reading; agree: per candidate, landmark, reading and way; lead: the same, three worn texts (what the answer held before its first
 * stretch, between its first two, after its last with the line's end), each its length, up to PL_LEAD symbols and its depth.
 * ring: per candidate, its length (nought: no full cycle), its symbols from the unit, and each symbol's count (PL_NONE: off the
 * ring). p: the passage the turn closed (symbols by their place in the order met; PL_NONE where never met); a: the world's
 * answer to its line's end; list: the landmarks heard in the passage, in the order first heard, each with the symbol beyond it
 * (only up to the passage's last symbol, for the families); roads: each road's two symbols. out and scratch: each lane its own
 * `each` and `outs` words. */
typedef struct {
    u32 *fam, *tried, *agree, *lead, *ring, *out, *scratch;
    const u32 *p, *a, *list, *roads, *held;
    u32 k, nl, np, na, nlist, w, y, newline, cls, unit, nheld, step, force, given, each, outs;
} PlLanes;

static inline u32 *pl_cell(const PlLanes *L, u32 l, u32 w, u32 u) { return &L->fam[(((u64)l * L->k + w) * L->k + u) * 2]; }

static inline void pl_wear(u32 *at, u32 y) {          /* line 5 on one landing */
    if (at[0] == PL_NONE || !at[1]) at[0] = y, at[1] = 1;
    else if (at[0] == y) at[1]++;
    else at[1]--;
}

/* Line 5 on a worn text of up to PL_LEAD symbols (its length, its symbols, its depth): x[0..n), then `end` unless PL_NONE; a text
 * longer than PL_LEAD is not kept. */
static inline void pl_wear_text(u32 *ld, const u32 *x, u32 n, u32 end) {
    u32 m = n + (end != PL_NONE), eq = ld[0] == m;
    if (m > PL_LEAD) return;
    for (u32 j = 0; eq && j < n; j++) eq = ld[1 + j] == x[j];
    if (eq && end != PL_NONE) eq = ld[1 + n] == end;
    if (ld[0] == PL_NONE || !ld[PL_LEADW - 1]) {
        ld[0] = m, ld[PL_LEADW - 1] = 1;
        for (u32 j = 0; j < n; j++) ld[1 + j] = x[j];
        if (end != PL_NONE) ld[1 + n] = end;
    } else if (eq) ld[PL_LEADW - 1]++;
    else ld[PL_LEADW - 1]--;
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

static inline u32 pl_on(const u32 *at, u32 x) { return x != PL_NONE && at[x] != PL_NONE; }   /* a symbol on the ring */

/* The stretches of landmark l in passage p under a ring (`at`: each symbol's count or PL_NONE), in a reading, as (start, end) pairs
 * into `st`, the one nearest the turn first: their number, or nought where they do not fit. */
static inline u32 pl_stretches(const PlLanes *L, const u32 *p, u32 np, u32 l, const u32 *at, u32 reading, u32 *st) {
    u32 t[2], nt = pl_text(L, l, t), last = PL_NONE, n = 0;
    for (u32 j = 0; j < nt; j++)
        if (at[t[j]] != PL_NONE) return 0;
    for (u32 i = 0; i + nt <= np; i++)
        if (p[i] == t[0] && (nt == 1 || p[i + 1] == t[1])) last = i;
    if (last == PL_NONE) return 0;
    u32 line = last;                                   /* where the landmark's line starts */
    while (line > 0 && (L->newline == PL_NONE || p[line - 1] != L->newline)) line--;
    if (reading == PL_ENCLOSES) {
        u32 u = last + nt, e = u, first = u, second = PL_NONE;
        if (u >= np || p[u] == PL_NONE) return 0;
        for (u32 i = u + 1; i < np; i++)
            if (p[i] == p[u]) e = i;
        for (u32 i = last; i < e; i++)
            if (L->newline != PL_NONE && p[i] == L->newline) return 0;
        if (e == u) return 0;
        for (u32 i = u; i + 1 > line; i--)
            if (p[i] == p[u]) first = i;
        for (u32 i = e; i > first; i--)
            if (p[i] == p[u]) second = i;
        st[0] = u + 1, st[1] = e, st[2] = first + 1, st[3] = second;
        return 2;
    }
    if (reading == PL_FOLLOWS) {                       /* the one stretch after it, then those before it on its line */
        u32 end = 0;
        for (u32 i = last + nt; i < np; i++)
            if (pl_on(at, p[i]) && (i == last + nt || !pl_on(at, p[i - 1]))) {
                if (n++) return 0;
                u32 j = i;
                while (j < np && pl_on(at, p[j])) j++;
                st[0] = i, st[1] = end = j;
            }
        if (!n) return 0;
        for (u32 i = last; i + 1 < end; i++)
            if (L->newline != PL_NONE && p[i] == L->newline) return 0;
        for (u32 i = line; i < last; i++)
            if (pl_on(at, p[i]) && (i == line || !pl_on(at, p[i - 1]))) {
                u32 j = i;
                while (j < last && pl_on(at, p[j])) j++;
                st[2 * n] = i, st[2 * n + 1] = j, n++;
            }
        return n > 1 ? n : 0;
    }
    for (u32 i = last + nt; i < np; i++)
        if (p[i] != PL_NONE && at[p[i]] != PL_NONE && (i == last + nt || p[i - 1] == PL_NONE || at[p[i - 1]] == PL_NONE)) {
            if (n++ && reading == PL_SEPARATES) return 0;
            u32 j = i;
            while (j < np && p[j] != PL_NONE && at[p[j]] != PL_NONE) j++;
            st[2 * n - 2] = i, st[2 * n - 1] = j;
        }
    if (reading == PL_HEADS) {
        if (n < 2) return 0;
        for (u32 i = last; i < st[2 * n - 1]; i++)
            if (L->newline != PL_NONE && p[i] == L->newline) return 0;
        for (u32 j = 0; j < n / 2; j++)
            for (u32 e = 0; e < 2; e++) {
                u32 x = st[2 * j + e];
                st[2 * j + e] = st[2 * (n - 1 - j) + e], st[2 * (n - 1 - j) + e] = x;
            }
        return n;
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

/* The stretches met in a way, under a ring of `size` symbols: its places, top first, as counts into `digits`, PL_NONE between two
 * stretches written; their number, or PL_NONE where a lap back passes the top or nothing meets. Swept: the brush laps ring 0 from
 * the unit, then ring 1, each lap dealing the stretches in the order the last one left them; last: the stretch it leaves last.
 * Meets and met at: ring 0's count of arrivals. `on`, `back`: room for np + 8 counts each. */
static inline u32 pl_value(u32 way, const u32 *p, const u32 *st, u32 nst, const u32 *at, u32 size, u32 np, u32 *on, u32 *back,
                           u32 *digits) {
    u32 room = np + 8, top = 0;
    for (u32 j = 0; j < room; j++) on[j] = back[j] = 0;
    if (way == PL_SWEPT || way == PL_LAST) {
        for (u32 i = 0; i < nst; i++)
            if ((on[i] = i, st[2 * i + 1] - st[2 * i] > top)) top = st[2 * i + 1] - st[2 * i];
        for (u32 k = 0; k < top; k++) {
            u32 m = 0;
            for (u32 d = 0; d < size; d++)
                for (u32 i = 0; i < nst; i++) {
                    u32 x = on[i], len = st[2 * x + 1] - st[2 * x];
                    if ((k < len ? at[p[st[2 * x + 1] - 1 - k]] : 0) == d) back[m++] = x;
                }
            for (u32 i = 0; i < nst; i++) on[i] = back[i];
        }
        u32 n = 0, from = way == PL_LAST ? nst - 1 : 0;
        for (u32 i = from; i < nst; i++) {
            if (i > from) digits[n++] = PL_NONE;
            for (u32 j = st[2 * on[i]]; j < st[2 * on[i] + 1]; j++) digits[n++] = at[p[j]];
        }
        return n;
    }
    if (way == PL_ARRIVALS) on[0] = st[1] - st[0], top = 1;
    else if (way == PL_MEETS) {                        /* the enclosed passage, each time it lies where the other arrives */
        u32 len = st[1] - st[0], i = st[2];
        if (!len) return PL_NONE;
        top = 1;
        while (i + len <= st[3]) {
            u32 j = 0;
            while (j < len && p[i + j] != PL_NONE && p[i + j] == p[st[0] + j]) j++;
            if (j == len) on[0]++, i += len;
            else i++;
        }
    } else if (way == PL_MET_AT) {                     /* the stretches that arrive before the first that meets the one followed */
        u32 i = 1, len = st[1] - st[0];
        for (; i < nst; i++) {
            u32 j = 0;
            if (st[2 * i + 1] - st[2 * i] != len) continue;
            while (j < len && p[st[2 * i] + j] == p[st[0] + j]) j++;
            if (j == len) break;
        }
        if (i == nst) return PL_NONE;
        on[0] = i - 1, top = 1;
    }
    else if (way == PL_SCALED) {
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

/* The answer read whole under a ring: cut[0] where its first stretch starts (na: none), cut[1] where it ends, cut[2] where the
 * second starts (cut[1]: none), cut[3] where the last ends. */
static inline void pl_split(const PlLanes *L, const u32 *at, u32 *cut) {
    u32 n = 0;
    cut[0] = cut[1] = cut[2] = cut[3] = L->na;
    for (u32 i = 0; i < L->na; i++) {
        if (!pl_on(at, L->a[i])) continue;
        if (i == 0 || !pl_on(at, L->a[i - 1])) {
            if (n == 0) cut[0] = i;
            else if (n == 1) cut[2] = i;
            n++;
        }
        if (n == 1) cut[1] = i + 1;
        cut[3] = i + 1;
    }
    if (n < 2) cut[2] = cut[1];
}

/* The answer's stretches are a value's (PL_NONE between two of its stretches), every one of them. */
static inline u32 pl_same(const PlLanes *L, const u32 *r, const u32 *at, const u32 *dig, u32 n, u32 from) {
    u32 i = from;
    if (i >= L->na) return 0;
    for (u32 j = 0; j < n; j++) {
        if (dig[j] == PL_NONE) {
            if (i < L->na && pl_on(at, L->a[i])) return 0;
            while (i < L->na && !pl_on(at, L->a[i])) i++;
            if (i == L->na) return 0;
        } else if (i >= L->na || L->a[i] != r[1 + dig[j]]) return 0;
        else i++;
    }
    if (i < L->na && pl_on(at, L->a[i])) return 0;
    while (i < L->na && !pl_on(at, L->a[i])) i++;
    return i == L->na;
}

/* Tries: candidate g = v / nlist and landmark i = v % nlist: tried in each reading, and each way that agreed with the world's
 * answer. */
static inline void pl_try_lane(const PlLanes *L, u32 v) {
    if (v >= L->k * L->nlist) return;
    u32 g = v / L->nlist, i = v % L->nlist, l = L->list[2 * i], *r = pl_ring(L, g);
    if (!r[0]) return;
    const u32 *at = r + 1 + L->k;
    u32 *st = L->scratch + (u64)v * L->each, *on = st + 2 * (L->np + 1), *back = on + L->np + 8, *dig = back + L->np + 8;
    u32 cut[4];
    pl_split(L, at, cut);
    for (u32 rd = 0; rd < PL_READS; rd++) {
        u32 nst = pl_stretches(L, L->p, L->np, l, at, rd, st);
        if (!nst) continue;
        u64 gl = (u64)g * L->nl + l;
        L->tried[gl * PL_READS + rd]++;
        for (u32 rw = 0; rw < PL_RW; rw++) {
            if (pl_rw_reading(rw) != rd) continue;
            u32 n = pl_value(pl_rw_way(rw), L->p, st, nst, at, r[0], L->np, on, back, dig);
            if (n == PL_NONE || !pl_same(L, r, at, dig, n, cut[0])) continue;
            u64 c = gl * PL_RW + rw;
            L->agree[c]++;
            u32 *kept = L->lead + c * 3 * PL_LEADW;
            pl_wear_text(kept, L->a, cut[0], PL_NONE);
            pl_wear_text(kept + PL_LEADW, L->a + cut[1], cut[2] - cut[1], PL_NONE);
            pl_wear_text(kept + 2 * PL_LEADW, L->a + cut[3], L->na - cut[3], L->newline);
        }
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
        u32 have = 0, gm = 0, gk = 0;              /* the reading the landmark missed least in, then agreed with most */
        for (u32 rd = 0; rd < PL_READS; rd++) {
            u64 gl = (u64)g * L->nl + L->cls;
            u32 t = L->tried[gl * PL_READS + rd], kk = 0;
            for (u32 rw = 0; rw < PL_RW; rw++)
                if (pl_rw_reading(rw) == rd && L->agree[gl * PL_RW + rw] > kk) kk = L->agree[gl * PL_RW + rw];
            if (t && (!have || t - kk < gm || (t - kk == gm && kk > gk))) have = 1, gm = t - kk, gk = kk;
        }
        if (!have || (L->force != PL_NONE && L->force != g)) continue;
        if (best == PL_NONE || gm < bm || (gm == bm && gk > bk)) best = g, bm = gm, bk = gk;
    }
    L->out[0] = best;
}

/* A landmark's way under the step: the reading and way that agreed most (the first among equals), kept while it agreed with every
 * answer its reading was tried on. */
static inline u32 pl_way(const PlLanes *L, u32 l) {
    u64 gl = (u64)L->step * L->nl + l;
    u32 best = 0;
    for (u32 rw = 1; rw < PL_RW; rw++)
        if (L->agree[gl * PL_RW + rw] > L->agree[gl * PL_RW + best]) best = rw;
    u32 t = L->tried[gl * PL_READS + pl_rw_reading(best)];
    return t && L->agree[gl * PL_RW + best] == t ? best : PL_NONE;
}

/* Writes: landmark i of the list, its way and value under the step into its out row: agreements (PL_NONE: none), reading and way,
 * places. */
static inline void pl_write_lane(const PlLanes *L, u32 i) {
    if (i >= L->nlist) return;
    u32 *o = L->out + (u64)i * L->outs, l = L->list[2 * i], *r = pl_ring(L, L->step), rw = pl_way(L, l);
    o[0] = PL_NONE;
    if (rw == PL_NONE) return;
    u32 *st = L->scratch + (u64)i * L->each, *on = st + 2 * (L->np + 1), *back = on + L->np + 8;
    u32 nst = pl_stretches(L, L->p, L->np, l, r + 1 + L->k, pl_rw_reading(rw), st);
    if (!nst) return;
    u32 n = pl_value(pl_rw_way(rw), L->p, st, nst, r + 1 + L->k, r[0], L->np, on, back, o + 3);
    if (n == PL_NONE) return;
    o[0] = L->agree[((u64)L->step * L->nl + l) * PL_RW + rw], o[1] = rw, o[2] = n;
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
    u32 *fam, *tried, *agree, *lead, *ring, *out, *scratch, *list, *pos, *givens;
    u32 *p, np, cap, *prompt, nprompt, promptcap, *a, na, acap, *pass, passcap, answering, last;
    u32 listcap, outcap, scratchcap;
    u32 cls, unit, step, *held, nheld;             /* the class's landmark and unit, and what the unit held when it was found;
                                                    * the step (a symbol), PL_NONE until found */
    Card *card;
    u64 dfam, dtried, dagree, dlead, dring, dout, dscratch, dlist, dp, da, droads, dheld;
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
u32 pl_tried(Places *s, u32 g, u32 l, u32 reading); /* read back: answers tried under candidate g at landmark l in a reading */
u32 pl_agreed(Places *s, u32 g, u32 l, u32 rw);    /* ... and agreed with in a reading and way (rw) */
u32 pl_candidate(Places *s, u32 g, u32 *ring);     /* candidate g's ring (symbols) into `ring`: its length, nought if none */
u32 pl_way_of(Places *s, u32 l);                   /* landmark l's reading and way under the step, or PL_NONE */
#endif
