/* pieces.c: the pieces' processor half (pieces.h). The processor cuts the passage into pieces and holds their tree; where there is
 * a card, the keys, the splitting counts and the ways' counts live there: a line's pieces and the answer's cross to it at each line
 * the world answers, and only what she writes comes home. Without one, the processor runs the same lane steps one after another. */
#include "pieces/pieces.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { BLOCK = 128 };

static void *room(size_t n, size_t size) {
    void *p = calloc(n ? n : 1, size);
    if (!p) { fputs("pieces: no room\n", stderr); exit(1); }
    return p;
}

static void *on_card(u64 at) { return (void *)(uintptr_t)at; }

static void grow(u32 **at, u32 *cap, u32 need) {
    if (need <= *cap) return;
    u32 c = *cap ? *cap : 64;
    while (c < need) c *= 2;
    u32 *p = realloc(*at, (size_t)c * sizeof **at);
    if (!p) { fputs("pieces: no room\n", stderr); exit(1); }
    *at = p, *cap = c;
}

static u64 sizes(const Pieces *s, u32 which) {      /* words: head, split, ways' counts, worn texts, pool */
    u64 n = s->room;
    return which == 0 ? n : which == 1 ? 2 * n : which == 2 ? n * PC_WAYS : which == 3 ? n * PC_WAYS * 2 * PC_LEADW
                                                                                       : (u64)s->keys * PC_KEY;
}

void pc_init(Pieces *s, u32 k, u32 pieces, u32 keys, u32 worn, u32 splitting, u32 cut, Card *card) {
    memset(s, 0, sizeof *s);
    if (k > PC_TURN) { fputs("pieces: a symbol is a byte, so at most 256 are met\n", stderr); exit(1); }
    s->k = k, s->room = pieces + 1, s->keys = keys, s->worn = worn, s->splitting = splitting, s->cut = cut, s->card = card;
    s->newline = PC_NONE, s->npieces = 1;          /* node 0 is the tree's root, no piece */
    for (u32 x = 0; x <= PC_TURN; x++) s->index[x] = PC_NONE;
    s->sym = room(k, sizeof *s->sym), s->met = room(k, sizeof *s->met);
    s->child = room(s->room, sizeof(u32)), s->next = room(s->room, sizeof(u32)), s->last = room(s->room, sizeof(u32));
    s->up = room(s->room, sizeof(u32)), s->mark = room(s->room, sizeof(u32));
    for (u32 j = 0; j < s->room; j++) s->child[j] = s->next[j] = PC_NONE;
    s->head = room(sizes(s, 0), sizeof(u32)), s->split = room(sizes(s, 1), sizeof(u32));
    s->tried = room(sizes(s, 2), sizeof(u32)), s->agree = room(sizes(s, 2), sizeof(u32));
    s->lead = room(sizes(s, 3), sizeof(u32)), s->pool = room(sizes(s, 4), sizeof(u32));
    for (u64 e = 0; e < sizes(s, 0); e++) s->head[e] = PC_NONE;
    for (u64 e = 0; e < sizes(s, 3); e += PC_LEADW) s->lead[e] = PC_NONE;
    if (!card) return;
    u64 *at[] = {&s->dhead, &s->dsplit, &s->dtried, &s->dagree, &s->dlead, &s->dpool};
    u32 *from[] = {s->head, s->split, s->tried, s->agree, s->lead, s->pool}, which[] = {0, 1, 2, 2, 3, 4};
    for (u32 j = 0; j < 6; j++) {
        *at[j] = card_alloc(card, sizes(s, which[j]) * sizeof(u32));
        card_put(card, *at[j], from[j], sizes(s, which[j]) * sizeof(u32));
    }
}

void pc_free(Pieces *s) {
    if (s->card) {
        card_wait(s->card);
        u64 at[] = {s->dhead, s->dpool, s->dsplit, s->dtried, s->dagree, s->dlead, s->dout, s->dw, s->dans, s->ddist, s->da};
        for (u32 j = 0; j < sizeof at / sizeof *at; j++)
            if (at[j]) card_free(s->card, at[j]);
    }
    free(s->sym), free(s->met), free(s->child), free(s->next), free(s->last), free(s->up), free(s->mark), free(s->head);
    free(s->split), free(s->tried), free(s->agree), free(s->lead), free(s->pool), free(s->out), free(s->p), free(s->prompt);
    free(s->a), free(s->w), free(s->ans), free(s->dist), free(s->pass);
    memset(s, 0, sizeof *s);
}

static u32 symbol(Pieces *s, u32 x) {
    if (s->index[x] != PC_NONE) return s->index[x];
    if (s->nseen == s->k) { fprintf(stderr, "pieces: more than %u symbols met\n", s->k); exit(1); }
    s->sym[s->nseen] = x;
    if (x == '\n') s->newline = s->nseen;
    return s->index[x] = s->nseen++;
}

/* The symbol pieces are cut at: the cut-th met most (from nought), the first met among equals; PC_NONE while fewer are met. */
static u32 separator(const Pieces *s) {
    u32 best = PC_NONE, above = PC_NONE;            /* above: the last taken, by (count down, order met up) */
    for (u32 r = 0; r <= s->cut; r++, above = best) {
        best = PC_NONE;
        for (u32 x = 0; x < s->nseen; x++) {
            u32 after = above == PC_NONE || s->met[x] < s->met[above] || (s->met[x] == s->met[above] && x > above);
            if (after && (best == PC_NONE || s->met[x] > s->met[best])) best = x;
        }
        if (best == PC_NONE) return PC_NONE;
    }
    return best;
}

/* The piece q[0..n) is, its node; taken when first met if `take`, else PC_NONE where never met. */
static u32 piece(Pieces *s, const u32 *q, u32 n, u32 take) {
    u32 at = 0;
    for (u32 i = 0; i < n; i++) {
        u32 c = s->child[at];
        while (c != PC_NONE && s->last[c] != q[i]) c = s->next[c];
        if (c == PC_NONE) {
            if (!take || q[i] == PC_NONE) return PC_NONE;
            if (s->npieces == s->room) { fprintf(stderr, "pieces: more than %u pieces met\n", s->room - 1); exit(1); }
            c = s->npieces++, s->last[c] = q[i], s->up[c] = at, s->next[c] = s->child[at], s->child[at] = c;
        }
        at = c;
    }
    return at;
}

/* The pieces of q[0..n) cut at `sep` into `to` (their nodes), each one's start and end into `ends` if given: their number. */
static u32 cut_up(Pieces *s, const u32 *q, u32 n, u32 sep, u32 take, u32 **to, u32 *cap, u32 *ends) {
    u32 m = 0;
    for (u32 i = 0; i < n;) {
        if (q[i] == sep) { i++; continue; }
        u32 j = i;
        while (j < n && q[j] != sep) j++;
        grow(to, cap, m + 1);
        (*to)[m] = piece(s, q + i, j - i, take);
        if (ends) {
            if (!m) ends[0] = i;
            ends[1] = j;
        }
        m++, i = j;
    }
    return m;
}

static u32 line_start(const Pieces *s, const u32 *q, u32 n) {
    u32 i = n;
    while (i > 0 && (s->newline == PC_NONE || q[i - 1] != s->newline)) i--;
    return i;
}

static PcLanes lanes(Pieces *s, u32 nw, u32 nans, u32 ndist, u32 cut0, u32 cut1, u32 na) {
    u32 outs = 1 + 3 * (nw > nans ? nw : nans) + 1;
    grow(&s->out, &s->outcap, 2 * outs + 1);
    PcLanes L = {s->head, s->pool, s->split, s->tried, s->agree, s->lead, s->out, s->w, s->ans, s->dist, s->a, nw, nans, ndist,
                 na, cut0, cut1, s->newline, s->keys, outs, s->worn, s->splitting};
    if (!s->card) return L;
    size_t oneed = (2 * (size_t)outs + 1) * sizeof(u32), ioneed = ((size_t)nw + nans + na + 8) * sizeof(u32);
    if (oneed > s->outroom) {
        if (s->dout) card_free(s->card, s->dout);
        s->dout = card_alloc(s->card, oneed), s->outroom = oneed;
    }
    if (ioneed > s->ioroom) {
        if (s->dw) card_free(s->card, s->dw), card_free(s->card, s->dans), card_free(s->card, s->ddist), card_free(s->card, s->da);
        s->dw = card_alloc(s->card, ioneed), s->dans = card_alloc(s->card, ioneed), s->ddist = card_alloc(s->card, ioneed);
        s->da = card_alloc(s->card, ioneed), s->ioroom = ioneed;
    }
    if (nw) card_put(s->card, s->dw, s->w, (size_t)nw * sizeof(u32));
    if (nans) card_put(s->card, s->dans, s->ans, (size_t)nans * sizeof(u32));
    if (ndist) card_put(s->card, s->ddist, s->dist, (size_t)ndist * sizeof(u32));
    if (na) card_put(s->card, s->da, s->a, (size_t)na * sizeof(u32));
    PcLanes C = {on_card(s->dhead), on_card(s->dpool), on_card(s->dsplit), on_card(s->dtried), on_card(s->dagree),
                 on_card(s->dlead), on_card(s->dout), on_card(s->dw), on_card(s->dans), on_card(s->ddist), on_card(s->da),
                 nw, nans, ndist, na, cut0, cut1, s->newline, s->keys, outs, s->worn, s->splitting};
    return C;
}

static void run(Pieces *s, const char *kernel, void (*lane)(const PcLanes *, u32), PcLanes *L, u32 n) {
    if (!n) return;
    if (!s->card) {
        for (u32 v = 0; v < n; v++) lane(L, v);
        return;
    }
    void *args[] = {L};
    card_launch(s->card, kernel, (n + BLOCK - 1) / BLOCK, n < BLOCK ? n : BLOCK, args);
}

static u32 fetched(Pieces *s, u64 word) {
    u32 v;
    if (!s->card) return s->out[word];
    card_wait(s->card), card_get(s->card, &v, s->dout + word * sizeof(u32), sizeof v);
    return v;
}

static void home(Pieces *s, u32 *to, u64 at, u64 word, u64 n) {
    if (s->card) card_wait(s->card), card_get(s->card, to + word, at + word * sizeof(u32), n * sizeof(u32));
}

/* The world has written its answer to the passage the last turn closed, to its line's end. */
static void settle(Pieces *s) {
    u32 sep = separator(s), ends[2] = {0, 0};
    s->records++;
    if (sep == PC_NONE) return;
    u32 from = line_start(s, s->prompt, s->nprompt);
    u32 nw = cut_up(s, s->prompt + from, s->nprompt - from, sep, 1, &s->w, &s->wcap, NULL);
    u32 nans = cut_up(s, s->a, s->na, sep, 1, &s->ans, &s->anscap, ends);
    if (!nw || !nans) return;
    u32 ndist = 0;
    grow(&s->dist, &s->distcap, nw);
    for (u32 j = 1; j < nw; j++)
        if (!s->mark[s->w[j]]) s->mark[s->w[j]] = 1, s->dist[ndist++] = s->w[j];
    for (u32 j = 0; j < ndist; j++) s->mark[s->dist[j]] = 0;
    PcLanes L = lanes(s, nw, nans, ndist, ends[0], ends[1], s->na);
    run(s, "pc_splits", pc_split_lane, &L, ndist);
    s->out[2 * (u64)L.outs] = 0;
    if (s->card) card_put(s->card, s->dout + 2 * (u64)L.outs * sizeof(u32), s->out + 2 * (u64)L.outs, sizeof(u32));
    run(s, "pc_ways", pc_way_lane, &L, PC_WAYS);
    run(s, "pc_wears", pc_wear_lane, &L, 1);
    if (fetched(s, 2 * (u64)L.outs) == PC_NONE) { fprintf(stderr, "pieces: more than %u keys\n", s->keys - 1); exit(1); }
}

void pc_hear(Pieces *s, u32 x) {
    if (x == PC_TURN) {
        grow(&s->prompt, &s->promptcap, s->np + 1);
        if (s->np) memcpy(s->prompt, s->p, (size_t)s->np * sizeof *s->p);
        s->nprompt = s->np, s->np = 0, s->answering = 1, s->na = 0;
        return;
    }
    u32 slot = symbol(s, x);
    s->met[slot]++;
    grow(&s->p, &s->cap, s->np + 1);
    s->p[s->np++] = slot;
    if (!s->answering) return;
    if (x == '\n') {
        settle(s);
        s->answering = 0;
    } else {
        grow(&s->a, &s->acap, s->na + 1);
        s->a[s->na++] = slot;
    }
}

u32 pc_separator(Pieces *s) {
    u32 sep = separator(s);
    return sep == PC_NONE ? PC_NONE : s->sym[sep];
}

u32 pc_text(Pieces *s, u32 piece, char *to, u32 most) {
    u32 n = 0, at = piece;
    while (at && at != PC_NONE) n++, at = s->up[at];
    if (n > most) return 0;
    for (u32 i = n, b = piece; i-- > 0; b = s->up[b]) to[i] = (char)s->sym[s->last[b]];
    return n;
}

u32 pc_count(Pieces *s, u32 piece, u32 what) {
    u64 e = what < 2 ? 2 * (u64)piece + what : (u64)piece * PC_WAYS + (what - 2) / 2;
    u32 *at = what < 2 ? s->split : what % 2 ? s->agree : s->tried;
    home(s, at, what < 2 ? s->dsplit : what % 2 ? s->dagree : s->dtried, e, 1);
    return at[e];
}

u32 pc_way_of(Pieces *s, u32 f) {
    if (f == PC_NONE) return PC_NONE;
    u32 slot = pc_count(s, f, 3), each = pc_count(s, f, 5);
    return each > slot ? PC_EACH : slot ? PC_SLOT : PC_NONE;
}

void pc_keys(Pieces *s, u32 *kept, u32 *contradicted) {
    home(s, s->pool, s->dpool, 0, 1);
    u32 n = s->pool[0];
    home(s, s->pool, s->dpool, 0, (u64)(n + 1) * PC_KEY);
    *kept = *contradicted = 0;
    for (u32 e = 1; e <= n; e++) s->pool[(u64)e * PC_KEY + 2] ? (*kept)++ : (*contradicted)++;
}

u32 pc_write(Pieces *s, const u32 *prompt, u32 n, u32 *out, u32 most) {
    u32 sep = separator(s), np = n ? s->np + n : s->nprompt;
    if (sep == PC_NONE) return PC_NONE;
    grow(&s->pass, &s->passcap, np + 1);
    if (n) {
        if (s->np) memcpy(s->pass, s->p, (size_t)s->np * sizeof *s->p);
        for (u32 i = 0; i < n; i++) s->pass[s->np + i] = prompt[i] < PC_TURN ? s->index[prompt[i]] : PC_NONE;
    } else if (np)
        memcpy(s->pass, s->prompt, (size_t)np * sizeof *s->p);
    u32 from = line_start(s, s->pass, np);
    u32 nw = cut_up(s, s->pass + from, np - from, sep, 0, &s->w, &s->wcap, NULL);
    if (!nw || s->w[0] == PC_NONE) return PC_NONE;
    u32 f = s->w[0], way = pc_way_of(s, f), o = 0;
    if (way == PC_NONE) return PC_NONE;
    PcLanes L = lanes(s, nw, 0, 0, 0, 0, 0);
    run(s, "pc_writes", pc_write_lane, &L, PC_WAYS);
    u64 row = (u64)way * L.outs;
    u32 m = fetched(s, row);
    if (m == PC_NONE) return PC_NONE;
    u32 kept[2 * PC_LEADW], text[256];
    u64 c = ((u64)f * PC_WAYS + way) * 2 * PC_LEADW;
    home(s, s->lead, s->dlead, c, 2 * PC_LEADW);
    memcpy(kept, s->lead + c, sizeof kept);
    for (u32 j = 0; kept[0] != PC_NONE && j < kept[0] && o < most; j++) out[o++] = s->sym[kept[1 + j]];
    for (u32 j = 0; j < m; j++) {
        if (j && o < most) out[o++] = s->sym[sep];
        u32 y = fetched(s, row + 1 + 2 * m + j), t = 0;
        for (u32 at = y; at && t < 256; at = s->up[at]) text[t++] = s->sym[s->last[at]];
        while (t && o < most) out[o++] = text[--t];
    }
    for (u32 j = 0; kept[PC_LEADW] != PC_NONE && j < kept[PC_LEADW] && o < most; j++) out[o++] = s->sym[kept[PC_LEADW + 1 + j]];
    return o;
}
