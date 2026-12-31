/* counters.c: paired delimiter counters and the open word (ring.h).
 * Split from monolith ring.c (Holonics v2 Phase 1). */
#include "ring/ring.h"
#include <sched.h>
#include <stdlib.h>
#include <string.h>

/* ---- counters ------------------------------------------------------------------------------------------------------------ */

static Word *word_of(Counters *c) { return &c->place[c->here]; }

void counters_enter(Counters *c, size_t k) {
    if (k >= c->n_place) {
        size_t cap = room_past(k + 1);
        c->place = resized(c->place, cap, sizeof *c->place);
        memset(c->place + c->n_place, 0, (cap - c->n_place) * sizeof *c->place);
        c->n_place = cap;
    }
    c->here = k;
    if (!c->place[k].at) c->place[k].at = nought(c->kinds, sizeof *c->place[k].at);
}

void counters_init(Counters *c, size_t kinds) {
    memset(c, 0, sizeof *c);
    c->kinds = kinds, c->count = nought(kinds, sizeof *c->count), c->pair = nought(hold_product(kinds, kinds, "the pairs"), sizeof *c->pair);
    c->ahead = nought(hold_product(kinds, kinds, "the pairs"), sizeof *c->ahead), c->level = nought(kinds * kinds, sizeof *c->level);
    c->opens = nought(kinds + kinds, sizeof *c->opens), c->shuts = c->opens + kinds;
    c->opened_at = nought(kinds + kinds, sizeof *c->opened_at), c->closed_at = c->opened_at + kinds;
    counters_enter(c, 0);
}

static void tables_free(Counters *c) {
    for (size_t j = 0; j < c->n_tried; j++) free(c->pair[c->tried[j]].table), c->pair[c->tried[j]].table = NULL;
    c->n_tried = 0;
}

void counters_free(Counters *c) {
    tables_free(c);
    free(c->count), free(c->pair), free(c->ahead), free(c->level), free(c->tried), free(c->factorial.at);
    for (size_t k = 0; k < c->n_place; k++) {
        Word *w = &c->place[k];
        for (size_t j = 0; j < w->n_grave; j++) free(w->grave[j].at);
        free(w->at), free(w->word), free(w->grave);
    }
    free(c->place), free(c->letter), free(c->opens), free(c->rows), free(c->tilts), free(c->tilted), free(c->opened_at);
    memset(c, 0, sizeof *c);
}

/* Every pair's level moves on a symbol at the place: its kind is heard once more there, and a pair stands as far above its
 * start or below as its two kinds' counts there are apart. The symbol's own row is read against every other kind's count at
 * once, the kinds in order beside each other (its row against itself only ever records its own count, read by no pair). */
static void move(Counters *c, size_t sym) {
    size_t K = c->kinds, *at = word_of(c)->at, a = ++at[sym], *ahead = c->ahead + sym * K, *level = c->level + sym * K;
    for (size_t other = 0; other < K; other++) {
        size_t o = at[other], d = a > o ? a - o : 0, l = a > o ? 0 : a;
        ahead[other] = d > ahead[other] ? d : ahead[other], level[other] = l > level[other] ? l : level[other];
    }
}

size_t counters_reach(const Counters *c, size_t a, size_t b) { return c->ahead[a * c->kinds + b] + c->ahead[b * c->kinds + a]; }

static size_t pair_most(const Counters *c, size_t a, size_t b) {
    size_t x = c->level[a * c->kinds + b], y = c->level[b * c->kinds + a];
    return x > y ? x : y;
}

size_t counters_letter_as(Counters *c, size_t sym, size_t heard) {
    if (sym >= c->kinds) return 0;
    if (!c->as_of) return c->opens[sym] ? 1 : c->shuts[sym] ? 1 + 1 : 0;
    while (atomic_load_explicit(&c->beside, memory_order_acquire) && atomic_load_explicit(&c->weighed, memory_order_acquire) < heard) sched_yield();
    size_t o = atomic_load_explicit(&c->opened_at[sym], memory_order_relaxed), s = atomic_load_explicit(&c->closed_at[sym], memory_order_relaxed);
    return o && o <= heard ? 1 : s && s <= heard ? 1 + 1 : 0;
}

size_t counters_innermost(const Counters *c) {
    const Word *w = &c->place[c->here];
    return w->n_word ? w->word[w->n_word - 1].letter + 1 : 0;
}

size_t counters_guard(const Counters *c, size_t sym) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    if (!c->n_letters || sym >= c->kinds || !c->shuts[sym] || c->here >= c->n_place) return one;
    const Word *w = &c->place[c->here];
    size_t letter = c->shuts[sym] - 1;
    if (w->n_word) return w->word[w->n_word - 1].letter == letter ? one : 0;
    if (!c->rows) return one;
    size_t empty = c->rows[sym], total = 0;
    for (size_t r = 0; r <= c->n_letters; r++) total += c->rows[r * c->kinds + sym];
    if ((empty << (CHAR_BIT >> 1)) < total) return 0;
    return one;
}

static size_t last_open(const Word *w, size_t letter) { /* where the word's last such letter is; the word's length for none */
    for (size_t k = w->n_word; k-- > 0;)
        if (w->word[k].letter == letter) return k;
    return w->n_word;
}

/* The places a letter lasts before it is let go: the first at which the closed that lasted as many are no more than the never
 * closed. */
static void weigh(Letter *l) {
    size_t tail = 0, p = SPAN_PLACES + 1;
    while (p > 0 && tail + l->lasted[p] <= l->gone) tail += l->lasted[p], p--;
    l->let_go_at = p + 1;
}

static Graves *graves(Word *w, size_t letter) { /* the place's let go of a letter, with room for every letter */
    if (letter >= w->n_grave) {
        size_t n = letter + 1;
        w->grave = resized(w->grave, n, sizeof *w->grave);
        memset(w->grave + w->n_grave, 0, (n - w->n_grave) * sizeof *w->grave), w->n_grave = n;
    }
    return &w->grave[letter];
}

static void bury(Counters *c, Open o) { /* a letter never closed */
    Word *w = word_of(c);
    Graves *g = graves(w, o.letter);
    g->at = room_for(g->at, &g->cap, g->n + 1, sizeof *g->at);
    g->at[g->n++] = (Gone){o.opened, hold_places(w->clock - o.opened)};
    c->letter[o.letter].gone++, weigh(&c->letter[o.letter]);
}

/* The word moves on a symbol. As she hears (learns), how long letters last is counted and letters are let go. */
static void say(Counters *c, size_t sym, bool learns) {
    Word *w = word_of(c);
    size_t now = w->clock;
    if (c->opens[sym]) {
        w->word = room_for(w->word, &w->word_cap, w->n_word + 1, sizeof *w->word);
        w->word[w->n_word++] = (Open){c->opens[sym] - 1, now};
    } else if (c->shuts[sym]) {
        Letter *l = &c->letter[c->shuts[sym] - 1];
        Graves *g = graves(w, c->shuts[sym] - 1);
        size_t at = last_open(w, c->shuts[sym] - 1);
        if (at < w->n_word && (!learns || !g->n || g->at[g->n - 1].opened < w->word[at].opened)) {
            while (w->n_word - 1 > at) { /* the letters above it were never closed */
                w->n_word--;
                if (learns) bury(c, w->word[w->n_word]), c->seen_through++;
            }
            w->n_word--;
            if (learns) l->lasted[hold_places(now - w->word[w->n_word].opened)]++, weigh(l);
        } else if (learns && g->n) { /* its letter was let go: taken back, a place past where it was let go at most */
            Gone d = g->at[--g->n];
            size_t p = hold_places(now - d.opened);
            l->gone--, l->lasted[p < d.places + 1 ? p : d.places + 1]++, weigh(l), c->taken_back++;
        } else if (learns) c->alone++;
    }
    for (size_t k = 0; k < w->n_word;) {
        Open o = w->word[k];
        if (hold_places(now - o.opened) < c->letter[o.letter].let_go_at) {
            k++;
            continue;
        }
        memmove(w->word + k, w->word + k + 1, (w->n_word - k - 1) * sizeof *w->word), w->n_word--;
        if (learns) bury(c, o), c->let_go++;
    }
}

static bool pair_flips(const Counters *c, size_t a, size_t b) {
    size_t K = c->kinds, aa = c->ahead[a * K + b], ab = c->ahead[b * K + a];
    return (ab > aa) || (ab == aa && c->level[a * K + b] > c->level[b * K + a]);
}

static void join(Counters *c, size_t pair) { /* a kept pair joins the word, and the word's counts are laid anew */
    size_t K = c->kinds, a = pair / K, b = pair % K;
    bool flip = pair_flips(c, a, b);
    size_t open_sym = flip ? b : a, shut_sym = flip ? a : b;
    c->letter = room_for(c->letter, &c->letters_cap, c->n_letters + 1, sizeof *c->letter);
    Letter *l = &c->letter[c->n_letters++];
    memset(l, 0, sizeof *l), l->pair = open_sym * K + shut_sym, l->let_go_at = 1;
    c->opens[open_sym] = c->shuts[shut_sym] = c->n_letters;
    atomic_store_explicit(&c->opened_at[open_sym], c->heard, memory_order_relaxed);
    atomic_store_explicit(&c->closed_at[shut_sym], c->heard, memory_order_relaxed);
    free(c->rows), c->rows = nought((c->n_letters + 1) * K, sizeof *c->rows);
}

/* A word ages on a reading as well as a lesson. Retire its stale
 * openings on the same clock without training on their expiry. */
void counters_follow(Counters *c, size_t sym) {
    word_of(c)->clock++;
    move(c, sym), say(c, sym, false);
}

void counters_rest(Counters *c) {
    Word *w = word_of(c);
    memset(w->at, 0, c->kinds * sizeof *w->at), w->n_word = 0;
}

void counters_tilts(const Counters *c, size_t *tilt) {
    size_t K = c->kinds, one = (size_t)1 << HOLD_FRACTION;
    for (size_t x = 0; x < K; x++) tilt[x] = one;
    if (!c->n_letters) return;
    size_t *whole = nought(K + K + K, sizeof *whole), *low = whole + K, *at = low + K;
    for (size_t x = 0; x < K; x++) at[x] = one / K;
    for (size_t r = 0; r <= c->n_letters; r++)
        for (size_t x = 0; x < K; x++) whole[x] += c->rows[r * K + x];
    ring_share(whole, at, K, low), ring_above_nought(low, K);
    ring_share(c->rows + counters_innermost(c) * K, low, K, at);
    for (size_t x = 0; x < K; x++) tilt[x] = (at[x] << HOLD_FRACTION) / low[x];
    if (c->banded) {
        /* A delimiter can change the odds of entering a band. It
         * has no observation of the position inside a turn. Preserve
         * the conditional proportions there, by taking the ratio of
         * sums before division. Separate roundoff had given every
         * nonzero level zero support after a sitting of prose. */
        size_t a = 0, b = 0;
        for (size_t x = 0; x < K; x++) if (x-c->first < c->banded) a += at[x], b += low[x];
        if (!b) refuse("a counter without its band");
        size_t rate = (a << HOLD_FRACTION) / b;
        for (size_t x = 0; x < K; x++) if (x-c->first < c->banded) tilt[x] = rate;
    }
    free(whole);
}

typedef struct { size_t pair, surplus, counted, reach; } CandPair;
static bool cand_better(CandPair x, CandPair y) {
    return x.surplus != y.surplus ? x.surplus > y.surplus : (x.counted != y.counted ? x.counted > y.counted : x.reach < y.reach);
}

void counters_hear(Counters *c, size_t sym) {
    size_t K = c->kinds;
    if (sym >= K) refuse("a symbol past the kinds the counters were given");
    c->heard++, word_of(c)->clock++;
    if (word_of(c)->clock > c->longest) c->longest = word_of(c)->clock;
    const size_t *at = word_of(c)->at;
    for (size_t j = 0; j < c->n_tried; j++) { /* every pair tried counts the symbol at its level, before the level moves: its start
                                                * and above first, then below */
        Counter *p = &c->pair[c->tried[j]];
        size_t lesser = at[c->tried[j] / K], greater = at[c->tried[j] % K];
        if (p->table) p->table[(lesser >= greater ? lesser - greater : c->bound + greater - lesser) * K + sym]++, p->counted++;
    }
    c->count[sym]++;
    move(c, sym);
    if (c->rows) c->rows[counters_innermost(c) * K + sym]++; /* counted at the innermost letter, before the word moves */
    say(c, sym, true);
    for (size_t j = 0; j < c->n_tried; j++) { /* a pair past the bound its table was laid over is tried no more */
        Counter *p = &c->pair[c->tried[j]];
        if (p->table && counters_reach(c, c->tried[j] / K, c->tried[j] % K) > c->bound) free(p->table), p->table = NULL;
    }
    if (c->heard & (c->heard - 1)) return;
    /* what she has heard has doubled: weigh tried pairs and join in descending MDL surplus order (zero a < b chirality) */
    size_t name = (hold_places(K * (K - 1) >> 1) + hold_places(c->heard)) << HOLD_FRACTION, rows = c->bound + c->bound + 1;
    size_t *cell = nought(K, sizeof *cell), n_cand = 0;
    CandPair *cand = c->n_tried ? nought(c->n_tried, sizeof *cand) : NULL;
    for (size_t j = 0; j < c->n_tried; j++) {
        Counter *p = &c->pair[c->tried[j]];
        if (!p->table || p->kept_at || !p->counted) continue;
        size_t with = 0;
        memset(cell, 0, K * sizeof *cell);
        for (size_t r = 0; r < rows; r++) {
            with = hold_sum(with, ring_said(&c->factorial, p->table + r * K, K), "a table's places");
            for (size_t x = 0; x < K; x++) cell[x] += p->table[r * K + x];
        }
        size_t sc = ring_said(&c->factorial, cell, K);
        if (sc <= with + name) continue;
        size_t a = c->tried[j] / K, b = c->tried[j] % K, aa = c->ahead[a * K + b], ab = c->ahead[b * K + a];
        bool flip = pair_flips(c, a, b);
        size_t shut = flip ? a : b, out_tot = 0, open_tot = 0, opp_tot = 0, open_shut = 0;
        for (size_t x = 0; x < K; x++) out_tot += p->table[x];
        for (size_t r = 1; r <= c->bound; r++) {
            size_t ra = 0, rb = 0;
            for (size_t x = 0; x < K; x++) ra += p->table[r * K + x], rb += p->table[(c->bound + r) * K + x];
            open_tot += flip ? rb : ra, opp_tot += flip ? ra : rb, open_shut += p->table[(flip ? c->bound + r : r) * K + shut];
        }
        /* Reject adjacent digrams (zero/sub-unit interior), inverted pairs, and two-sided drifted pairs. */
        if (!open_shut || open_tot <= opp_tot || open_tot < (open_shut << 1) || (!out_tot && aa && ab)) continue;
        p->kept_at = c->heard;
        cand[n_cand++] = (CandPair){c->tried[j], sc - (with + name), p->counted, aa + ab};
    }
    for (size_t i = 1; i < n_cand; i++) {
        CandPair cur = cand[i];
        size_t k = i;
        while (k && cand_better(cur, cand[k - 1])) cand[k] = cand[k - 1], k--;
        cand[k] = cur;
    }
    for (size_t i = 0; i < n_cand; i++) {
        size_t a = cand[i].pair / K, b = cand[i].pair % K;
        if (!c->opens[a] && !c->shuts[a] && !c->opens[b] && !c->shuts[b]) join(c, cand[i].pair);
    }
    free(cand), free(cell);
    tables_free(c);
    c->bound = hold_places(c->longest); /* a level wanders over a place's own stream: the places of the longest one's */
    for (size_t a = 0; a < K; a++)
        for (size_t b = a + 1; b < K; b++) {
            Counter *p = &c->pair[a * K + b];
            if (counters_reach(c, a, b) > c->bound || pair_most(c, a, b) < c->bound * c->bound) continue;
            p->table = nought((c->bound + c->bound + 1) * K, sizeof *p->table), p->counted = 0;
            c->tried = room_for(c->tried, &c->tried_cap, c->n_tried + 1, sizeof *c->tried);
            c->tried[c->n_tried++] = a * K + b;
        }
    atomic_store_explicit(&c->weighed, c->heard, memory_order_release); /* the letters as of it, for a reader beside */
}


/* ---- knowers ------------------------------------------------------------------------------------------------------------ */

static void counters_heard(void *self, size_t sym) {
    if (sym < ((Counters *)self)->kinds) counters_hear(self, sym);
}

static void counters_followed(void *self, size_t sym) {
    if (sym < ((Counters *)self)->kinds) counters_follow(self, sym);
}

static void counters_rested(void *self) { counters_rest(self); }
static void counters_entered(void *self, size_t k) { counters_enter(self, k); }

static bool counters_says(void *self, size_t *tilt, size_t n_sym, size_t *state) {
    Counters *c = self;
    if (!c->n_letters) return false;
    size_t K = c->kinds, rows = c->n_letters + 1, r = counters_innermost(c);
    if (c->tilts_heard != c->heard + 1) { /* she has heard since: every row's tilts found again as it is asked */
        c->tilts = resized(c->tilts, rows * K, sizeof *c->tilts), c->tilted = resized(c->tilted, rows, sizeof *c->tilted);
        memset(c->tilted, 0, rows * sizeof *c->tilted), c->tilts_heard = c->heard + 1;
    }
    if (!c->tilted[r]) counters_tilts(c, c->tilts + r * K), c->tilted[r] = true;
    for (size_t x = 0; x < n_sym; x++) tilt[x] = x < K ? c->tilts[r * K + x] : (size_t)1 << HOLD_FRACTION;
    *state = r;
    return true;
}

Knower counters_knower(Counters *c) { return (Knower){c, counters_heard, counters_followed, counters_rested, counters_says, false, false, NULL, counters_entered, NULL, NULL, NULL, NULL, NULL, NULL}; }


static void io_sparse_sz(Io *io, size_t **p, size_t n) {
    if (!io->out) free(*p), *p = nought(n + 1, sizeof **p);
    size_t nz = 0;
    if (io->out) for (size_t i = 0; i < n; i++) nz += (*p)[i] != 0;
    io_size(io, &nz);
    if (!nz) return;
    bool ok = n <= UINT_MAX;
    if (io->out) for (size_t i = 0; i < n && ok; i++) if ((*p)[i] > UINT_MAX) ok = false;
    unsigned char w = io->out ? (unsigned char)(ok ? sizeof(word) : sizeof(size_t)) : 0;
    io_bytes(io, &w, 1);
    size_t wd = w;
    if (wd != sizeof(word) && wd != sizeof(size_t)) refuse("an unknown counter width");
    if (wd == sizeof(word)) {
        word *b = nought(nz << 1, sizeof *b);
        if (io->out) {
            for (size_t i = 0, q = 0; i < n; i++) if ((*p)[i]) b[q++] = (word)i, b[q++] = (word)(*p)[i];
            io_bytes(io, b, (nz << 1) * sizeof *b);
        } else {
            io_bytes(io, b, (nz << 1) * sizeof *b);
            for (size_t i = 0; i < nz; i++) {
                if (b[i << 1] >= n) refuse("a counter cell past its table");
                (*p)[b[i << 1]] = b[(i << 1) + 1];
            }
        }
        free(b);
    } else {
        size_t *b = nought(nz << 1, sizeof *b);
        if (io->out) {
            for (size_t i = 0, q = 0; i < n; i++) if ((*p)[i]) b[q++] = i, b[q++] = (*p)[i];
            io_bytes(io, b, (nz << 1) * sizeof *b);
        } else {
            io_bytes(io, b, (nz << 1) * sizeof *b);
            for (size_t i = 0; i < nz; i++) {
                if (b[i << 1] >= n) refuse("a counter cell past its table");
                (*p)[b[i << 1]] = b[(i << 1) + 1];
            }
        }
        free(b);
    }
}

void counters_io(Io *io, Counters *c) {
    size_t K = c->kinds;
    io_word(io, "counter2"), io_size(io, &K);
    if (K != c->kinds) refuse("counters of other kinds");
    if (atomic_load(&c->beside)) refuse("counters written while they hear beside");
    io_size(io, &c->heard), io_size(io, &c->bound);
    io_sparse_sz(io, &c->count, K), io_sparse_sz(io, &c->ahead, K * K), io_sparse_sz(io, &c->level, K * K);
    if (io->out) {
        size_t live = 0;
        for (size_t j = 0; j < K * K; j++)
            live += c->pair[j].counted || c->pair[j].kept_at || c->pair[j].table != NULL;
        io_size(io, &live);
        for (size_t j = 0; j < K * K; j++) {
            Counter *p = &c->pair[j];
            if (!p->counted && !p->kept_at && !p->table) continue;
            bool tried = p->table != NULL;
            io_size(io, &j), io_size(io, &p->counted), io_size(io, &p->kept_at), io_bool(io, &tried);
            if (tried) io_sparse_sz(io, &p->table, (c->bound + c->bound + 1) * K);
        }
    } else {
        for (size_t j = 0; j < K * K; j++) free(c->pair[j].table), c->pair[j] = (Counter){0};
        size_t live = 0;
        io_size(io, &live);
        for (size_t i = 0; i < live; i++) {
            size_t j = 0;
            bool tried = false;
            io_size(io, &j);
            if (j >= K * K) refuse("a counter pair past its table");
            Counter *p = &c->pair[j];
            io_size(io, &p->counted), io_size(io, &p->kept_at), io_bool(io, &tried);
            if (tried) io_sparse_sz(io, &p->table, (c->bound + c->bound + 1) * K);
        }
    }
    io_run(io, &c->tried, &c->n_tried, &c->tried_cap, sizeof *c->tried);
    io_run(io, &c->letter, &c->n_letters, &c->letters_cap, sizeof *c->letter); /* a letter is words alone */
    size_t *opens = c->opens;
    ring_io_words(io, &opens, K + K, NULL), c->opens = opens, c->shuts = opens + K;
    size_t places = c->n_place;
    io_size(io, &places);
    if (!io->out) { /* the places' words let go, and as many made as were written */
        for (size_t k = 0; k < c->n_place; k++) {
            Word *w = &c->place[k];
            for (size_t j = 0; j < w->n_grave; j++) free(w->grave[j].at);
            free(w->at), free(w->word), free(w->grave);
        }
        free(c->place), c->place = nought(places + 1, sizeof *c->place), c->n_place = places;
    }
    for (size_t k = 0; k < places; k++) {
        Word *w = &c->place[k];
        bool made = w->at != NULL;
        io_bool(io, &made);
        if (made) ring_io_words(io, &w->at, K, NULL);
        io_run(io, &w->word, &w->n_word, &w->word_cap, sizeof *w->word);
        io_size(io, &w->n_grave), io_size(io, &w->clock);
        if (!io->out) w->grave = nought(w->n_grave + 1, sizeof *w->grave);
        for (size_t j = 0; j < w->n_grave; j++) io_run(io, &w->grave[j].at, &w->grave[j].n, &w->grave[j].cap, sizeof *w->grave[j].at);
    }
    io_size(io, &c->here), io_size(io, &c->longest);
    bool rows = c->rows != NULL;
    io_bool(io, &rows);
    if (!io->out) free(c->rows), c->rows = NULL;
    if (rows) ring_io_words(io, &c->rows, (c->n_letters + 1) * K, NULL);
    io_size(io, &c->let_go), io_size(io, &c->taken_back), io_size(io, &c->seen_through), io_size(io, &c->alone);
    if (!io->out) free(c->tilts), free(c->tilted), c->tilts = NULL, c->tilted = NULL, c->tilts_heard = 0; /* found again as asked */
    for (size_t k = 0; k < K + K; k++) ring_io_atomic(io, &c->opened_at[k]);
    ring_io_atomic(io, &c->weighed);
}

