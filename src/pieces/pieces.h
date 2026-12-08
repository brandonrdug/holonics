/* pieces.h: a line's pieces, keyed by the piece that starts their clause (docs/THE_LAW.md, a line's pieces; experiment 13,
 * reference/derive.py pieces).
 *
 * Pieces: the runs of symbols between places of the symbol met most (the first met among equals). The line: the pieces heard
 * since the passage's last line's end. Keys: a piece f that starts a clause keeps, for a piece x, one landing (a piece), set at its
 * first wear and kept only while no answer contradicts it; a key contradicted holds nothing again (the version space at the key).
 * A piece splits a line where, heard after the line's first piece, the clauses it starts (it, and every piece up to its next place
 * or the turn; the line's start starts one more) number the world's answer's pieces, kept while that held on every line it was
 * heard on. A line's clauses: split at every piece kept as splitting, read back from the turn. Ways, on each clause: the slot (its
 * first piece the family; the first later piece whose key that family has not contradicted is mapped) or each (every later piece
 * mapped). Under the family of the line's first piece each way keeps the answers it was tried on (as many pairs as the answer's
 * pieces, every key set and kept) and those it agreed with; where it agreed, what the answer held before its first piece (the
 * lead) and after its last with the line's end (the tail) are worn, eight symbols each at most. Both ways read the keys as they
 * stood; then both wear them, the slot first. Writing: the way that agreed most (the slot among equals) writes the lead, the
 * keys' landings with the symbol met most between, and the tail.
 *
 * Twin: head-driven grammar (the head of a phrase decides the agreement; a relative pronoun opens a clause) with its lexicon,
 * and a substitution key learned from known plaintext one pair at a time; the head rules and which word opens a clause given.
 * Here no word is given a class: a determiner or adjective is skipped because its key was contradicted, a word splits because the
 * answers count its clauses, and the pieces are cut where the brush meets one symbol most.
 *
 * Pieces are held in a tree of their symbols on the processor (a piece is the node its last symbol reaches), in the order met; the
 * keys, the splitting counts and the ways' counts live in the lanes' memory. The lane steps below are the module's own: the
 * processor runs them lane after lane and the card runs them from pieces.card.c. Whole numbers only.
 */
#ifndef PIECES_H
#define PIECES_H

#include "card/card.h"

#include <stdint.h>

typedef uint32_t u32;
typedef uint64_t u64;

enum { PC_NONE = UINT32_MAX, PC_TURN = 256, PC_WAYS = 2, PC_LEAD = 8, PC_LEADW = PC_LEAD + 2, PC_KEY = 4 };
enum { PC_SLOT, PC_EACH };                          /* ways */

/* What a lane sees. head: per piece, its first key (PC_NONE: none); pool: the keys, PC_KEY words each (the piece mapped, its
 * landing, kept (worn: its depth), the family's next key), pool[0] the keys held; split: per piece, lines tried and agreed as
 * splitting; tried, agree: per piece and way, as the family of a line's first piece; lead: per piece and way, the worn lead and
 * tail (each its length, up to PC_LEAD symbols and its depth). w: the line's pieces (PC_NONE where never met); ans: the answer's
 * pieces; dist: the line's pieces after its first, each once; a: the answer's symbols, its lead before cut[0], its tail from
 * cut[1]; out: per way, its pairs' number, then each pair's family and piece, then their landings. */
typedef struct {
    u32 *head, *pool, *split, *tried, *agree, *lead, *out;
    const u32 *w, *ans, *dist, *a;
    u32 nw, nans, ndist, na, cut0, cut1, newline, keys, outs, worn, splitting;
} PcLanes;

static inline u32 *pc_key(const PcLanes *L, u32 f, u32 x) {  /* family f's key for x, or NULL */
    if (f == PC_NONE || x == PC_NONE) return 0;
    for (u32 e = L->head[f]; e != PC_NONE; e = L->pool[(u64)e * PC_KEY + 3])
        if (L->pool[(u64)e * PC_KEY] == x) return &L->pool[(u64)e * PC_KEY];
    return 0;
}

static inline u32 pc_held(const PcLanes *L, u32 f, u32 x) {   /* the landing the key holds, or PC_NONE */
    const u32 *k = pc_key(L, f, x);
    return k && k[2] ? k[1] : PC_NONE;
}

static inline u32 pc_dead(const PcLanes *L, u32 f, u32 x) {   /* contradicted (never, where keys are worn) */
    const u32 *k = pc_key(L, f, x);
    return k && !L->worn && !k[2];
}

static inline u32 pc_splitter(const PcLanes *L, u32 x) {
    return L->splitting && x != PC_NONE && L->split[2 * (u64)x] && L->split[2 * (u64)x] == L->split[2 * (u64)x + 1];
}

/* A way's pairs over the line's clauses read back from the turn, into ps (family, piece): their number. A clause starts at the
 * line's first piece and at every later piece that splits. */
static inline u32 pc_pairs(const PcLanes *L, u32 way, u32 *ps) {
    u32 n = 0, end = L->nw;
    for (u32 i = L->nw; i-- > 0;) {
        if (i && !pc_splitter(L, L->w[i])) continue;
        u32 f = L->w[i];
        if (way == PC_EACH)
            for (u32 j = i + 1; j < end; j++) ps[2 * n] = f, ps[2 * n + 1] = L->w[j], n++;
        else {
            u32 x = PC_NONE, j = i + 1;
            while (j < end && pc_dead(L, f, L->w[j])) j++;
            if (j < end) x = L->w[j];
            ps[2 * n] = f, ps[2 * n + 1] = x, n++;
        }
        end = i;
    }
    return n;
}

/* Line 5 on a worn text of up to PC_LEAD symbols (its length, its symbols, its depth): x[0..n), then `end` unless PC_NONE. */
static inline void pc_wear_text(u32 *ld, const u32 *x, u32 n, u32 end) {
    u32 m = n + (end != PC_NONE), eq = ld[0] == m;
    if (m > PC_LEAD) return;
    for (u32 j = 0; eq && j < n; j++) eq = ld[1 + j] == x[j];
    if (eq && end != PC_NONE) eq = ld[1 + n] == end;
    if (ld[0] == PC_NONE || !ld[PC_LEADW - 1]) {
        ld[0] = m, ld[PC_LEADW - 1] = 1;
        for (u32 j = 0; j < n; j++) ld[1 + j] = x[j];
        if (end != PC_NONE) ld[1 + n] = end;
    } else if (eq) ld[PC_LEADW - 1]++;
    else ld[PC_LEADW - 1]--;
}

/* Splits: the line's piece i (after its first, each once) tried as splitting. */
static inline void pc_split_lane(const PcLanes *L, u32 i) {
    if (i >= L->ndist) return;
    u32 x = L->dist[i], places = 0;
    for (u32 j = 1; j < L->nw; j++) places += L->w[j] == x;
    L->split[2 * (u64)x]++, L->split[2 * (u64)x + 1] += places + 1 == L->nans;
}

/* Ways: way v's pairs into its out row, then, where they number the answer's pieces and every key holds, tried and agreed under
 * the family of the line's first piece, the lead and tail worn where it agreed. */
static inline void pc_way_lane(const PcLanes *L, u32 v) {
    if (v >= PC_WAYS) return;
    u32 *o = L->out + (u64)v * L->outs, n = pc_pairs(L, v, o + 1);
    o[0] = n;
    if (n != L->nans) return;
    u32 same = 1;
    for (u32 j = 0; j < n; j++) {
        u32 y = o[1 + 2 * j + 1] == PC_NONE ? PC_NONE : pc_held(L, o[1 + 2 * j], o[1 + 2 * j + 1]);
        if (y == PC_NONE) return;
        same &= y == L->ans[j];
    }
    u64 c = (u64)L->w[0] * PC_WAYS + v;
    L->tried[c]++;
    if (!same) return;
    L->agree[c]++;
    pc_wear_text(L->lead + c * 2 * PC_LEADW, L->a, L->cut0, PC_NONE);
    pc_wear_text(L->lead + c * 2 * PC_LEADW + PC_LEADW, L->a + L->cut1, L->na - L->cut1, L->newline);
}

/* Wear: one lane. Each way whose pairs number the answer's pieces wears its keys, the slot first: a key never set is set (taken
 * from the pool, PC_NONE in out[2 * outs] where the pool is full); a kept key another landing contradicts is let go; worn keys
 * by line 5. */
static inline void pc_wear_lane(const PcLanes *L, u32 v) {
    if (v) return;
    for (u32 way = 0; way < PC_WAYS; way++) {
        const u32 *o = L->out + (u64)way * L->outs;
        if (o[0] != L->nans) continue;
        for (u32 j = 0; j < o[0]; j++) {
            u32 f = o[1 + 2 * j], x = o[1 + 2 * j + 1], y = L->ans[j], *k = pc_key(L, f, x);
            if (x == PC_NONE) continue;
            if (!k) {
                if (L->pool[0] + 1 >= L->keys) {
                    L->out[2 * (u64)L->outs] = PC_NONE;
                    return;
                }
                u32 e = ++L->pool[0];
                k = &L->pool[(u64)e * PC_KEY], k[0] = x, k[1] = y, k[2] = 1, k[3] = L->head[f], L->head[f] = e;
            } else if (L->worn) {
                if (!k[2]) k[1] = y, k[2] = 1;
                else if (k[1] == y) k[2]++;
                else k[2]--;
            } else if (k[1] != y) k[2] = 0;
        }
    }
}

/* Writes: way v's pairs and their landings into its out row (its number, pairs, landings; PC_NONE in place of the number where a
 * key holds nothing). */
static inline void pc_write_lane(const PcLanes *L, u32 v) {
    if (v >= PC_WAYS) return;
    u32 *o = L->out + (u64)v * L->outs, n = pc_pairs(L, v, o + 1);
    o[0] = n;
    for (u32 j = 0; j < n; j++) {
        u32 x = o[1 + 2 * j + 1], y = x == PC_NONE ? PC_NONE : pc_held(L, o[1 + 2 * j], x);
        o[1 + 2 * n + j] = y;
        if (y == PC_NONE) o[0] = PC_NONE;
    }
}

typedef struct {
    u32 k, nseen, index[PC_TURN + 1], *sym, *met, newline;      /* symbols in the order met; each one's count */
    u32 npieces, room, *child, *next, *last, *up;                /* the pieces' tree: first child, next sibling, last symbol, parent */
    u32 keys, worn, splitting, cut;                               /* room for keys; controls */
    u32 *head, *pool, *split, *tried, *agree, *lead, *out, *mark;
    u32 *p, np, cap, *prompt, nprompt, promptcap, *a, na, acap, answering, records;
    u32 *w, wcap, *ans, anscap, *dist, distcap, outcap, *pass, passcap;
    Card *card;
    u64 dhead, dpool, dsplit, dtried, dagree, dlead, dout, dw, dans, ddist, da;
    size_t outroom, ioroom;
} Pieces;

extern const CardLane pieces_lanes[];

/* Room for k symbols, `pieces` pieces and `keys` keys. worn: keys worn by line 5 instead of kept while uncontradicted; splitting:
 * nought keeps every line one clause; cut: pieces cut at the cut-th symbol met most (0: the most). */
void pc_init(Pieces *s, u32 k, u32 pieces, u32 keys, u32 worn, u32 splitting, u32 cut, Card *card);
void pc_free(Pieces *s);
void pc_hear(Pieces *s, u32 x);                     /* the world said x (a byte) or let go (PC_TURN) */
u32 pc_write(Pieces *s, const u32 *prompt, u32 n, u32 *out, u32 most);  /* she writes after the heard passage and this prompt
                                                     * (none: the passage the last turn closed), nothing learned: the symbols
                                                     * into out, their number, or PC_NONE */
u32 pc_separator(Pieces *s);                        /* the symbol pieces are cut at (a byte), or PC_NONE */
u32 pc_text(Pieces *s, u32 piece, char *to, u32 most);   /* a piece's symbols into `to`, their number */
u32 pc_count(Pieces *s, u32 piece, u32 what);       /* read back, per piece: 0, 1 tried and agreed as splitting; 2, 3 tried and
                                                     * agreed as a family by the slot; 4, 5 by each */
u32 pc_way_of(Pieces *s, u32 f);                    /* family f's way (PC_SLOT, PC_EACH), or PC_NONE where none agreed */
void pc_keys(Pieces *s, u32 *kept, u32 *contradicted);
#endif
