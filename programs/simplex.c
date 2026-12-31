/* simplex.c: the medium's lines (reference/SIMPLEX.txt, derived by reference/simplex.py), and `simplex books FILE N`: the medium hears
 * the first N symbols of FILE, each judged before it is learned, then writes 200 symbols after five prompts, each write's longest
 * piece found anywhere in what she heard. */
#include "hold/hold.h"
#include "simplex/simplex.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static size_t now_ms(void) {
    struct timespec ts = {0};
    return clock_gettime(CLOCK_MONOTONIC, &ts), (size_t)ts.tv_sec * 1000u + (size_t)(ts.tv_nsec / 1000000L);
}

/* 1. Contextual XOR ("th","sa"->e; "sh","ta"->o) via anisotropic 2-simplex birth. */
static void run_xor_2hop(Card *card) {
    Simplex s;
    simplex_init(&s, card);
    const char *pats[4] = {"the", "sae", "sho", "tao"};
    for (size_t lap = 0; lap < 12; lap++) {
        for (size_t k = 0; k < 4; k++) {
            simplex_reset_wave(&s);
            for (size_t i = 0; i < 3; i++) (void)simplex_step(&s, (unsigned char)pats[k][i]);
        }
    }
    size_t hits = 0;
    for (size_t k = 0; k < 4; k++) {
        simplex_reset_wave(&s);
        (void)simplex_step(&s, (unsigned char)pats[k][0]);
        (void)simplex_step(&s, (unsigned char)pats[k][1]);
        if (simplex_step(&s, NONE) == (unsigned char)pats[k][2]) hits++;
    }
    printf("xor_2hop hits=%zu/4 faces=%zu births=%zu\n", hits, s.n_faces, s.births);
    simplex_free(&s);
}

/* 2. 3-symbol parity requiring compound 2-simplices built directly on first-level 2-simplex dual vertices. */
static void run_compound_3hop(Card *card) {
    Simplex s;
    simplex_init(&s, card);
    const char *pats[4] = {"abcx", "abdy", "bbcy", "bbdx"};
    for (size_t lap = 0; lap < 16; lap++) {
        for (size_t k = 0; k < 4; k++) {
            simplex_reset_wave(&s);
            for (size_t i = 0; i < 4; i++) (void)simplex_step(&s, (unsigned char)pats[k][i]);
        }
    }
    size_t hits = 0;
    for (size_t k = 0; k < 4; k++) {
        simplex_reset_wave(&s);
        for (size_t i = 0; i < 3; i++) (void)simplex_step(&s, (unsigned char)pats[k][i]);
        if (simplex_step(&s, NONE) == (unsigned char)pats[k][3]) hits++;
    }
    size_t compound = 0;
    const Face *face = simplex_faces(&s);
    for (size_t f = 0; f < s.n_faces; f++)
        if (simplex_kind(&s, face[f].u0) == V_FACE || simplex_kind(&s, face[f].u1) == V_FACE) compound++;
    printf("compound_3hop hits=%zu/4 faces=%zu compound_faces=%zu\n", hits, s.n_faces, compound);
    simplex_free(&s);
}

/* 4. Unified boundary-clamped / boundary-free string copy through multi-hop simplicial transport. */
static void run_copy_stream(Card *card) {
    Simplex s;
    simplex_init(&s, card);
    const char *text = "copy this string whole, please.";
    size_t len = strlen(text);
    for (size_t lap = 0; lap < 12; lap++) {
        simplex_reset_wave(&s);
        for (size_t i = 0; i < len; i++) (void)simplex_step(&s, (unsigned char)text[i]);
    }
    simplex_reset_wave(&s);
    (void)simplex_step(&s, (unsigned char)text[0]);
    char wrote[64] = {0};
    wrote[0] = text[0];
    for (size_t i = 1; i < len; i++) wrote[i] = (char)simplex_step(&s, NONE);
    printf("copy_stream exact=%d wrote='%s' faces=%zu\n", strcmp(wrote, text) == 0, wrote, s.n_faces);
    simplex_free(&s);
}

/* Check every grouping containing the selected port against the
 * flat decision. The parent interval supplies the inner radix.
 * Draw back a saved digit only after both cuts have been read. */
static bool nested_pick(Simplex *s, const size_t *drive, size_t *edge, size_t expected) {
    size_t n = s->n_ports, W = s->wave, x = s->remainder, places = s->n_places;
    edge[0] = 0;
    for (size_t i = 0; i < n; i++) edge[i+1] = edge[i] + drive[i];
    size_t total = edge[n], down = 0;
    if (!total || expected >= n) return false;
    while ((total >> down) > W) down++;
    for (size_t i = 1; i <= n; i++)
        edge[i] = (size_t)((unsigned __int128)W * (edge[i] >> down) / (total >> down));
    size_t y = simplex_pick(s,drive), residue = x % W;
    if (y != expected || residue < edge[y] || residue >= edge[y+1]) return false;
    for (size_t a = 0; a <= y; a++)
        for (size_t b = y+1; b <= n; b++) {
            size_t width = edge[b]-edge[a], z = width*(x/W) + (residue-edge[a]);
            size_t inner = z % width, before = edge[y]-edge[a];
            if (inner < before || inner >= edge[y+1]-edge[a]) return false;
            size_t r = (edge[y+1]-edge[y])*(z/width) + (inner-before), left = places;
            while (r < W && left) r = r*W + s->places[--left];
            if (r != s->remainder || left != s->n_places) return false;
        }
    return true;
}

/* 6. The mouth: symbols pushed in under drives that change each moment come back under the same drives, last first, and the
 * remainder ends where it began. Then the edge of a half span, where a place could be drawn back one symbol too soon. */
static void run_mouth(Card *card) {
    enum { PORTS = 5, HEARD = 4096 };
    Simplex s;
    simplex_init(&s, card);
    for (size_t p = 0; p < PORTS; p++) (void)simplex_ensure_port(&s, p);
    if (s.n_ports != PORTS || !s.wave) refuse("a changed partition");
    size_t drive[PORTS], interval[PORTS+1], *heard = calloc(HEARD, sizeof *heard), began = s.remainder, exact = 1;
    for (size_t pass = 0; pass < 2; pass++)
        for (size_t i = 0; i < HEARD; i++) {
            size_t t = pass ? HEARD - 1 - i : i, k = (1 + t % 7) * (t % 4 == 3 ? s.wave >> 3 : 1);
            for (size_t p = 0; p < PORTS; p++) {
                size_t b = 1 + (t * (2 * p + 3) + 5 * p) % 61;
                drive[p] = (t + 2 * p) % 7 ? b * b * k : 0;
            }
            size_t y = (t * 7 + 3) % PORTS;
            while (!drive[y]) y = (y + 1) % PORTS;
            if (!pass) heard[t] = y, simplex_take(&s, drive, y);
            else exact &= nested_pick(&s,drive,interval,heard[t]);
            if (!pass && i == HEARD - 1) printf("mouth heard=%d places=%zu ", HEARD, s.n_places);
        }
    exact &= s.remainder == began && !s.n_places;
    size_t edge = 10 * (s.wave - 1), at_edge[PORTS] = {10, s.wave - 10};
    s.remainder = edge;
    simplex_take(&s, at_edge, 0), simplex_take(&s, at_edge, 1);
    size_t first = simplex_pick(&s, at_edge), second = simplex_pick(&s, at_edge);
    printf("exact=%zu edge=%d\n", exact, first == 1 && second == 0 && s.remainder == edge && !s.n_places);
    free(heard);
    simplex_free(&s);
}

/* 5. The tubes: a sentence heard six times, and what the world's returning flow has credited the junctions' classes with. */
static void run_tubes(Card *card) {
    Simplex s;
    simplex_init(&s, card);
    const char *text = "the cat sat on the mat, the rat sat on the hat. ";
    /* After restoring a short prefix, the first new depth is already
     * allocated. Its uninitialised room must not count as evidence. */
    Simplex resumed;
    size_t saved_depth = 0;
    for (size_t lap = 0; lap < 6; lap++) {
        simplex_reset_wave(&s);
        if (!card && lap) simplex_reset_wave(&resumed);
        for (const char *p = text; *p; p++) {
            size_t y = simplex_step(&s,(unsigned char)*p);
            if (card) continue;
            if (!saved_depth) {
                FILE *file = tmpfile();
                if (!file) refuse("a persistence test file");
                simplex_init(&resumed,NULL);
                simplex_save(&s,file), rewind(file), simplex_load(&resumed,file), fclose(file);
                saved_depth = resumed.tally_len;
                if (saved_depth < resumed.tally_cap) resumed.tally[saved_depth] = (Tally){127,391};
            } else if (simplex_step(&resumed,(unsigned char)*p) != y || resumed.heard_flow != s.heard_flow ||
                       resumed.tally_len != s.tally_len || memcmp(resumed.tally,s.tally,s.tally_len*sizeof(Tally)))
                refuse("a new depth inherited a count on resume");
        }
    }
    if (!card) {
        if (resumed.tally_len <= saved_depth) refuse("no new depth after resume");
        simplex_free(&resumed);
    }
    size_t classes = 0, carried = 0, missed = 0;
    for (size_t w = 0; w < s.tube_len; w++)
        for (size_t t = 0; t < s.tube[w].len; t++) {
            const Tube *tb = &s.tube[w].at[t];
            if (tb->carried || tb->missed) classes++, carried += tb->carried, missed += tb->missed;
        }
    printf("tubes heard=%zu hits=%zu captured=%zu+%zu/W classes=%zu carried=%zu missed=%zu\n", s.heard, s.hits, s.captured_hi,
           s.captured_lo, classes, carried, missed);
    simplex_free(&s);
}

/* 7. Places: three places of one world heard at once through one medium, a moment each letter, then one of them written from. */
static void run_places(Card *card) {
    char texts[3][256] = {{0}};
    const char *parts[] = {"the cat sat on the mat. ", "the rat sat on the hat. ", "a cat ran to the rat. "};
    size_t laps[] = {6, 6, 7}, len[3], most = 0;
    for (size_t k = 0; k < 3; k++) {
        for (size_t l = 0; l < laps[k]; l++) strcat(texts[k], parts[k]);
        len[k] = strlen(texts[k]), most = len[k] > most ? len[k] : most;
    }
    for (size_t shared = 0; shared < 1 + 1; shared++) { /* then the same places, each lent a share each moment: a sixteenth of
                                                          * the wave claimed for what the next place hears then */
        Simplex s;
        simplex_init(&s, card);
        if (card) simplex_lay(&s, card); /* with a card, the moments are heard there */
        for (size_t t = 0; t < most; t++) {
            size_t place[3], sym[3], n = 0, mass = (size_t)1 << 12;
            Heard out[3];
            for (size_t k = 0; k < 3; k++) {
                size_t o = (unsigned char)texts[(k + 1) % 3][t], p = o < s.port_of_len ? s.port_of[o] : NONE;
                if (shared && t < len[k] && t < len[(k + 1) % 3] && p != NONE) simplex_enter(&s, k), simplex_lend_share(&s, 0, &p, &mass, 1);
                if (t < len[k]) place[n] = k, sym[n++] = (unsigned char)texts[k][t];
            }
            simplex_moment(&s, n, place, sym, out);
        }
        simplex_lay(&s, NULL);
        size_t carried = 0, missed = 0;
        for (size_t c = 0; c <= SPAN_PLACES && s.n_lent_tubes; c++) carried += s.lent_tubes[0][c].carried, missed += s.lent_tubes[0][c].missed;
        if (shared)
            printf("places shared heard=%zu hits=%zu captured=%zu+%zu/W carried=%zu missed=%zu\n", s.heard, s.hits, s.captured_hi,
                   s.captured_lo, carried, missed);
        else {
            char wrote[32] = {0};
            simplex_enter(&s, 1), simplex_reset_wave(&s);
            for (const char *p = "the "; *p; p++) (void)simplex_step(&s, (unsigned char)*p);
            for (size_t i = 0; i < 20; i++) wrote[i] = (char)simplex_step(&s, NONE);
            printf("places heard=%zu hits=%zu captured=%zu+%zu/W faces=%zu births=%zu wrote='%s'\n", s.heard, s.hits, s.captured_hi,
                   s.captured_lo, s.n_faces, s.births, wrote);
        }
        simplex_free(&s);
    }
}

/* Full-corpus exact longest substring match (scans ALL `clen` heard bytes — zero prefix shortcut!). */
static size_t longest_verbatim_full(const unsigned char *corpus, size_t clen, const char *said, size_t n) {
    size_t best = 0;
    for (size_t i = 0; i < n; i++) {
        size_t k = best + 1;
        while (i + k <= n) {
            bool found = false;
            for (size_t j = 0; j + k <= clen; j++) {
                if (corpus[j] == (unsigned char)said[i] && memcmp(corpus + j, said + i, k) == 0) {
                    found = true;
                    break;
                }
            }
            if (!found) break;
            best = k, k++;
        }
    }
    return best;
}

static void run_books(const char *path, size_t n, Card *card) {
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "simplex: cannot open %s\n", path), exit(1);
    unsigned char *buf = malloc(n);
    if (!buf || fread(buf, 1, n, f) != n) fprintf(stderr, "simplex: short read of %s\n", path), exit(1);
    fclose(f);

    Simplex s;
    simplex_init(&s, card);
    size_t t0 = now_ms(), tenth = n >= 10 ? n / 10 : n;
    size_t prev_heard = 0, prev_hits = 0, prev_cap = 0, cap = 0, code = 0, prev_code = 0, wl = hold_lg(1);
    for (size_t w = 1; w < (size_t)1 << 32; w <<= 1) wl += (size_t)1 << 16;
    printf("simplex books file=%s bytes=%zu card=%s\n", path, n, card ? card_name(card) : "none");

    for (size_t i = 0; i < n; i++) {
        size_t heard0 = s.heard;
        (void)simplex_step(&s, buf[i]);
        if (s.heard > heard0) {
            size_t fy = s.heard_flow;
            code += fy ? wl - hold_lg(fy) : wl + ((size_t)8 << 16);
        }
        if ((i + 1) % tenth == 0 || i + 1 == n) {
            cap = s.captured_hi * 1000u + (s.captured_lo * 1000u) / s.wave;
            size_t dh = s.heard - prev_heard, dhit = s.hits - prev_hits, dcap = cap - prev_cap;
            size_t pct = dh ? (dhit * 100u) / dh : 0;
            size_t cap_pm = dh ? dcap / dh : 0, mbits = dh ? ((code - prev_code) * 1000u / dh) >> 16 : 0;
            size_t max_d = s.max_depth;
            printf("  heard %zu/%zu: hit=%zu%% capture=%zu/1000 millibits=%zu ports=%zu faces=%zu edges=%zu max_depth=%zu (%zu ms)\n",
                   i + 1, n, pct, cap_pm, mbits, s.n_ports, s.n_faces, s.n_edges, max_d, now_ms() - t0);
            fflush(stdout);
            prev_heard = s.heard, prev_hits = s.hits, prev_cap = cap, prev_code = code;
        }
    }

    const char *prompts[5] = {" said ", "I was ", " the ", "He ", "It was a "};
    bool lower = false; /* a world heard in capitals is prompted in capitals */
    for (size_t i = 0; i < n && !lower; i++) lower = buf[i] >= 'a' && buf[i] <= 'z';
    char writes[5][201];
    for (size_t k = 0; k < 5; k++) {
        simplex_reset_wave(&s);
        for (const char *p = prompts[k]; *p; p++)
            (void)simplex_step(&s, (unsigned char)(!lower && *p >= 'a' && *p <= 'z' ? *p - 'a' + 'A' : *p));
        memset(writes[k], 0, sizeof writes[k]);
        for (size_t t = 0; t < 200; t++) {
            size_t sym = simplex_step(&s, NONE);
            writes[k][t] = (sym >= 32 && sym < 127) ? (char)sym : (sym == '\n' ? '/' : ' ');
        }
        size_t verb = longest_verbatim_full(buf, n, writes[k], 200);
        printf("  prompt '%s' (longest_verbatim_full=%zu):\n    %s\n", prompts[k], verb, writes[k]);
    }
    size_t diff_pos = 0, tot_pos = 0;
    for (size_t a = 0; a < 5; a++)
        for (size_t b = a + 1; b < 5; b++)
            for (size_t t = 0; t < 200; t++) {
                tot_pos++;
                if (writes[a][t] != writes[b][t]) diff_pos++;
            }
    printf("  prompt_divergence=%zu%% (%zu/%zu positions differ across 10 pairs)\n",
           tot_pos ? (diff_pos * 100u) / tot_pos : 0, diff_pos, tot_pos);

    simplex_free(&s);
    free(buf);
}

/* Unified calibrated beta = 1 wave law (BoundaryDuality.lean):
 * clamped == free (drive == flow), IIA invariance on the exact (4,2,2) -> (4,2,1,1) witness,
 * stage trace parity (FLOW == DURATIONS == RELEASE), bridge hook, and PinStack guard_closed. */
typedef struct { size_t calls, got[SIMPLEX_STAGES][6], np; } StageCap;

static void cap_stage(void *self, const Simplex *s, size_t stage, const size_t *drive) {
    StageCap *c = self;
    if (stage >= SIMPLEX_STAGES || s->n_ports > 6) refuse("stage trace out of bounds");
    c->np = s->n_ports;
    c->calls++;
    memcpy(c->got[stage], drive, s->n_ports * sizeof *drive);
}

static void test_bridge(void *self, const Simplex *s, size_t *drive) {
    size_t *hits = self;
    (*hits)++;
    if (s->n_ports >= 2 && drive[0] > 1) drive[0]--, drive[1]++;
}

static void check_unified(void) {
    size_t sym3[] = {2, 0, 1}, f3[] = {4, 2, 2}, d3[3];
    StageCap cap = {0};
    Simplex s = {.resolved = true, .wave = 8, .n_ports = 3, .port_sym = sym3, .flow = f3,
                 .stage_traced = cap_stage, .stage_trace_self = &cap};
    simplex_drives(&s, d3);
    if (memcmp(d3, f3, sizeof d3)) refuse("resolved drive diverged from flow");
    size_t expected_stages = (SIMPLEX_STAGE_SPELLING - SIMPLEX_STAGE_FLOW + 1) +
                             (SIMPLEX_STAGE_BORN - SIMPLEX_STAGE_BRIDGE_OUT + 1);
    if (cap.calls != expected_stages) refuse("missing stage trace hooks");
    if (memcmp(cap.got[SIMPLEX_STAGE_FLOW], cap.got[SIMPLEX_STAGE_DURATIONS], sizeof d3) ||
        memcmp(cap.got[SIMPLEX_STAGE_DURATIONS], cap.got[SIMPLEX_STAGE_RELEASE], sizeof d3))
        refuse("stage trace violated unified FLOW==DURATIONS==RELEASE");
    if (memcmp(cap.got[SIMPLEX_STAGE_GUARD], cap.got[SIMPLEX_STAGE_BORN], sizeof d3))
        refuse("born readout altered resolved drive");

    size_t sym4[] = {3, 1, 0, 2}, f4[] = {4, 2, 1, 1}, d4[4];
    Simplex s4 = {.resolved = true, .wave = 8, .n_ports = 4, .port_sym = sym4, .flow = f4};
    simplex_drives(&s4, d4);
    if (memcmp(d4, f4, sizeof d4)) refuse("resolved split violated IIA");
    if (d3[0] * d4[1] != d3[1] * d4[0]) refuse("untouched relative odds shifted");

    size_t symg[] = {0, 1, 2}, fg[] = {10, 5, 1}, dg[3], bridge_hits = 0;
    size_t one = (size_t)1 << (SPAN_PLACES >> 2);
    size_t forbid[] = {one, 0, one};
    Simplex sg = {.resolved = true, .wave = 16, .n_ports = 3, .port_sym = symg, .flow = fg,
                  .bridge = test_bridge, .bridge_self = &bridge_hits,
                  .forbid = forbid, .n_forbid = 3};
    simplex_drives(&sg, dg);
    if (bridge_hits != 1 || dg[1] != 1 || dg[0] + dg[1] + dg[2] != 16 || !dg[0] || !dg[2])
        refuse("bridge or guard_closed broke support or wave conservation");
}

/* Compare with direct multiplication at small sizes, including
 * strict equality, and with known results one below a full span. */
static void check_departures(void) {
    for (size_t n = 0; n <= 9; n++) for (size_t v = 0; v <= n; v++)
        for (size_t z = 0; z <= v; z++) {
            Departures a = {n,v,z*z+(v-z)*(v-z)};
            for (size_t t = 1; t <= 11; t++) for (size_t f = 0; f <= t; f++) {
                size_t gap = t*v > f*n ? t*v-f*n : 0, r = 0;
                while ((r+1)*(t-f)*(t-f)*a.diagonal < gap*gap) r++;
                if (simplex_exit_radius(&a,f,t) != r) refuse("a changed withdrawal radius");
            }
        }
    Departures full = {NONE,NONE,NONE};
    if (simplex_exit_radius(&full,0,NONE) != NONE-1 ||
        simplex_exit_radius(&full,NONE-1,NONE) != NONE-1) refuse("a truncated radius");
    full.diagonal = (unsigned __int128)NONE*NONE;
    if (simplex_exit_radius(&full,0,NONE)) refuse("an equality admitted as strict");

    /* An exclusive reading can erase every alternative before the
     * last division. Withdraw only a repetition with two witnesses. */
    Simplex s;
    simplex_init(&s,NULL);
    simplex_step(&s,0), simplex_step(&s,1);
    size_t tilt[] = {0,s.wave};
    Departures a = {3,2,2};
    s.repeated = 1, s.waiting = &a;
    simplex_tell_whole(&s,0,tilt,2);
    if (s.n_told) refuse("an unsupported monopoly");
    a.diagonal = 4;
    simplex_tell_whole(&s,0,tilt,2);
    if (s.n_told != 1) refuse("a release without witnesses");
    simplex_free(&s);
}

static void check_invitation(void) {
    Simplex s;
    simplex_init(&s,NULL);
    s.banded=2, s.band_first=4;
    if (simplex_mixed_entry(&s,1)) refuse("a cue before its arrival");
    size_t course[] = {1,4,1,5,3,2,3,2,1};
    for (size_t i=0; i<sizeof course/sizeof *course; i++) simplex_learn(&s,course[i]);
    if (simplex_mixed_entry(&s,1) || simplex_mixed_entry(&s,3))
        refuse("an unobserved exit after the last mark");
    simplex_follow(&s,6);
    if (simplex_mixed_entry(&s,1)) refuse("a writer teaching its own return");
    simplex_learn(&s,1), simplex_learn(&s,6);
    if (!simplex_mixed_entry(&s,1)) refuse("a missing measured alternative");
    simplex_free(&s);
}

static void same_medium(const Simplex *a, const Simplex *b) {
    FILE *x = tmpfile(), *y = tmpfile();
    if (!x || !y) refuse("the medium's scratch files");
    simplex_save(a,x), simplex_save(b,y);
    rewind(x), rewind(y);
    int c;
    do {
        c = fgetc(x);
        if (c != fgetc(y)) refuse("a changed byte in the medium");
    } while (c != EOF);
    if (ferror(x) || ferror(y)) refuse("an incomplete comparison");
    fclose(x), fclose(y);
}

/* A ledger can put a graph at any byte offset. Revisit the same
 * three tables, close the descriptor, change a private field, and
 * finally grow both copies through their original extent. */
static void check_tables(size_t lead) {
    Simplex a, b, other;
    simplex_init(&a,NULL), simplex_init(&b,NULL), simplex_init(&other,NULL);
    a.deep_most = 8;
    for (size_t j = 0; j < 1536; j++) simplex_learn(&a,(j+j/11+j/17+j/23)%93);
    FILE *state = tmpfile();
    if (!state) refuse("a scratch medium");
    for (size_t k = 0; k < lead; k++) fputc(0,state);
    simplex_save(&a,state);
    b.read_tables = other.read_tables = true;
    Simplex *visit[] = {&a,&b,&other,&b};
    for (size_t j = 0; j < sizeof visit/sizeof *visit; j++) {
        if (fseek(state,(long)lead,SEEK_SET)) refuse("the start of the graph");
        simplex_load(visit[j],state);
        if (fgetc(state) != EOF || ferror(state)) refuse("the end of the graph");
    }
    fclose(state);
    if (a.vx.mapping || !b.vx.mapping || !b.ex.r.mapping || !other.vx.mapping ||
        b.vx.origin%sizeof(span) != lead || b.ex.r.origin%sizeof(span) != lead)
        refuse("an untested record origin");
    same_medium(&a,&b);
    size_t old = field_of(&b.vx,1,V_DEPTH), next = !old;
    field_set(&b.vx,1,V_DEPTH,next);
    if (field_of(&other.vx,1,V_DEPTH) != old || field_of(&b.vx,1,V_DEPTH) != next)
        refuse("a shared private field");
    field_set(&b.vx,1,V_DEPTH,old);
    same_medium(&b,&other);
    for (size_t j = 0; j < 127; j++) {
        size_t x = (j*7+j/9)%93;
        if (simplex_heed(&a,x) != simplex_heed(&b,x) || a.heard_flow != b.heard_flow)
            refuse("a changed price under a private view");
    }
    for (size_t j = 0; j < 257; j++) {
        size_t x = (j*11+j/17)%123;
        simplex_learn(&a,x), simplex_learn(&b,x);
    }
    if (b.vx.mapping) refuse("an untested growth past the file");
    same_medium(&a,&b);
    simplex_free(&a), simplex_free(&b), simplex_free(&other);
}

static void same_graph(const Simplex *a, const Simplex *b) {
    size_t gl = field_of(&a->vx, a->ground, V_EDGE_LEN);
    if (a->n_v != b->n_v || a->n_edges != b->n_edges || a->n_faces != b->n_faces || a->max_depth != b->max_depth ||
        a->births != b->births || a->heard != b->heard || a->hits != b->hits || a->captured_hi != b->captured_hi ||
        a->captured_lo != b->captured_lo || a->n_ports != b->n_ports || a->ground != b->ground ||
        a->act_len != b->act_len || a->prev_len != b->prev_len || a->tally_len != b->tally_len || a->tube_len != b->tube_len ||
        memcmp(a->port_sym, b->port_sym, a->n_ports * sizeof *a->port_sym) ||
        memcmp(a->port_v, b->port_v, a->n_ports * sizeof *a->port_v) ||
        memcmp(a->port_held, b->port_held, a->n_ports * sizeof *a->port_held) ||
        memcmp(a->act_list, b->act_list, a->act_len * sizeof *a->act_list) ||
        memcmp(a->prev_list, b->prev_list, a->prev_len * sizeof *a->prev_list) ||
        memcmp(a->tally, b->tally, a->tally_len * sizeof *a->tally) ||
        (gl && memcmp(a->ground_sums, b->ground_sums, gl * sizeof *a->ground_sums))) refuse("CPU/GPU state mismatch");
    for (size_t w = 0; w < a->tube_len; w++) {
        size_t len = a->tube[w].len < b->tube[w].len ? a->tube[w].len : b->tube[w].len;
        if (len && memcmp(a->tube[w].at, b->tube[w].at, len * sizeof *a->tube[w].at)) refuse("CPU/GPU tube mismatch");
        for (size_t t = len; t < a->tube[w].len; t++) if (a->tube[w].at[t].carried || a->tube[w].at[t].missed) refuse("CPU/GPU tube tail");
        for (size_t t = len; t < b->tube[w].len; t++) if (b->tube[w].at[t].carried || b->tube[w].at[t].missed) refuse("CPU/GPU tube tail");
    }
    for (size_t v = 0; v < a->n_v; v++) {
        for (size_t f = 0; f < V_FIELDS; f++)
            if (f != V_EDGES && f != V_FACES && field_of(&a->vx, v, f) != field_of(&b->vx, v, f)) refuse("CPU/GPU vertex");
        for (size_t i = 0, el = field_of(&a->vx, v, V_EDGE_LEN), eo = field_of(&a->vx, v, V_EDGES), bo = field_of(&b->vx, v, V_EDGES); i < el; i++)
            if (field_of(&a->ex.r, eo + i, E_PORT) != field_of(&b->ex.r, bo + i, E_PORT) ||
                field_of(&a->ex.r, eo + i, E_COUNT) != field_of(&b->ex.r, bo + i, E_COUNT)) refuse("CPU/GPU edge");
        for (size_t i = 0, fl = field_of(&a->vx, v, V_FACE_LEN), fo = field_of(&a->vx, v, V_FACES), bfo = field_of(&b->vx, v, V_FACES); i < fl; i++)
            if (field_of(&a->fx.r, fo + i, F_CHILD) != field_of(&b->fx.r, bfo + i, F_CHILD) ||
                field_of(&a->fx.r, fo + i, F_PORT) != field_of(&b->fx.r, bfo + i, F_PORT)) refuse("CPU/GPU face");
    }
}

static void check_surprise_divide_and_condense(Card *card) {
    Card *use = card ? card : card_here();
    const char *rep = "abc";
    size_t rlen = strlen(rep);
    Simplex off_c, on_c, on_g, l_off, l_on, u_off, u_on, c_cpu, c_gpu, c_min;
    simplex_init(&off_c, NULL), simplex_init(&on_c, NULL), simplex_init(&on_g, use);
    simplex_init(&l_off, NULL), simplex_init(&l_on, NULL), simplex_init(&u_off, NULL), simplex_init(&u_on, NULL);
    on_c.unified = on_g.unified = l_on.unified = u_on.unified = true, simplex_lay(&on_g, use);
    (void)simplex_ensure_port(&u_off, 'a'), (void)simplex_ensure_port(&u_off, 'b'), (void)simplex_step(&u_off, 'b');
    (void)simplex_ensure_port(&u_on, 'a'), (void)simplex_ensure_port(&u_on, 'b'), (void)simplex_step(&u_on, 'b');
    for (size_t t = 0; t < 40 * rlen; t++) {
        size_t pl[] = {0, 1}, sy[] = {(unsigned char)rep[t % rlen], (unsigned char)rep[(t + 1) % rlen]};
        Heard ho[2], hn[2], hg[2];
        simplex_moment(&off_c, 2, pl, sy, ho), simplex_moment(&on_c, 2, pl, sy, hn), simplex_moment(&on_g, 2, pl, sy, hg);
        simplex_learn(&l_off, sy[0]), simplex_learn(&l_on, sy[0]), (void)simplex_step(&u_off, sy[0]), (void)simplex_step(&u_on, sy[0]);
        for (size_t k = 0; k < 2; k++)
            if (hn[k].said != hg[k].said || hn[k].flow != hg[k].flow || hn[k].most != hg[k].most) refuse("surprise CPU/GPU mismatch");
        if (on_g.max_depth != on_c.max_depth) refuse("laid GPU max_depth out of sync");
    }
    if (on_c.n_v >= off_c.n_v || l_on.n_v >= l_off.n_v || u_on.n_v >= u_off.n_v) refuse("unified=true failed to skip laminar divisions");
    simplex_lay(&on_g, NULL), same_graph(&on_c, &on_g);
    simplex_free(&off_c), simplex_free(&on_c), simplex_free(&on_g), simplex_free(&l_off), simplex_free(&l_on), simplex_free(&u_off), simplex_free(&u_on);

    /* deep_most=2 caps births; condense dissolves V_N<=1 & zero-recoil (cb: q=4/4 vs b KN 11/13) while keeping ab (z=4/4). */
    char st[128];
    size_t slen = 0;
    for (size_t i = 0; i < 4; i++) st[slen++] = 'a', st[slen++] = 'b', st[slen++] = 'z';
    for (size_t i = 0; i < 4; i++) st[slen++] = 'c', st[slen++] = 'b', st[slen++] = 'q';
    for (char p = 'e'; p <= 'n'; p++) st[slen++] = p, st[slen++] = 'b', st[slen++] = 'q';
    st[slen++] = 'd', st[slen++] = 'b', st[slen++] = 'w', st[slen++] = 'r', st[slen++] = 'r';
    simplex_init(&c_cpu, NULL), simplex_init(&c_gpu, use), simplex_init(&c_min, NULL);
    c_cpu.deep_most = c_gpu.deep_most = c_min.deep_most = 2, simplex_lay(&c_gpu, use);
    for (size_t t = 0; t < slen; t++) {
        size_t pl = 0, sy = (unsigned char)st[t];
        Heard hc, hg;
        simplex_moment(&c_cpu, 1, &pl, &sy, &hc), simplex_moment(&c_gpu, 1, &pl, &sy, &hg), simplex_moment(&c_min, 1, &pl, &sy, &hc);
        if (hc.said != hg.said || hc.flow != hg.flow || hc.most != hg.most) refuse("deep_most CPU/GPU mismatch");
        if (c_cpu.max_depth > 2 || c_gpu.max_depth > 2) refuse("birthed vertex past deep_most");
    }
    if (simplex_condense(&c_min, c_min.n_v) != 0) refuse("condense ignored min_keep == n_v");
    size_t min_target = c_min.n_v - 1, dis_c = simplex_condense(&c_cpu, 0), dis_g = simplex_condense(&c_gpu, 0);
    (void)simplex_condense(&c_min, min_target);
    if (c_min.n_v < min_target || !dis_c || dis_c != dis_g) refuse("condense min_keep or CPU/GPU mismatch");
    size_t pd_c[32] = {0}, pd_g[32] = {0};
    size_t np_c = simplex_probe_drive(&c_cpu, pd_c, 32), np_g = simplex_laid_probe_drive(&c_gpu, c_gpu.here, pd_g, 32);
    if (!np_c || np_c > 32 || np_c != np_g || memcmp(pd_c, pd_g, np_c * sizeof *pd_c)) refuse("laid probe drive CPU/GPU mismatch");
    simplex_lay(&c_gpu, NULL), same_graph(&c_cpu, &c_gpu);
    size_t ab[2] = {'a', 'b'}, cb[2] = {'c', 'b'}, db[2] = {'d', 'b'};
    if (simplex_context(&c_cpu, ab, 2) == NONE || simplex_context(&c_cpu, cb, 2) != NONE || simplex_context(&c_cpu, db, 2) != NONE)
        refuse("condense kept/dropped wrong leaf class");
    if (simplex_condense(&c_cpu, 0) != 0) refuse("condense not idempotent");
    for (size_t p = 0; p < c_cpu.n_ports; p++)
        if (c_cpu.port_held[p] != simplex_port_holders(&c_cpu, c_cpu.port_sym[p])) refuse("condense port_held drift");
    simplex_free(&c_cpu), simplex_free(&c_gpu), simplex_free(&c_min);
    if (!card) card_close(use);
}

int main(int argc, char **argv) {
    for (size_t i = 0; i < sizeof(span); i++) check_tables(i);
    check_invitation();
    check_unified();
    check_departures();
    Card *card = NULL;
    bool books_mode = false;
    const char *books_path = NULL;
    size_t books_n = 0;

    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "books") && i + 2 < argc) {
            books_mode = true;
            books_path = argv[++i];
            books_n = strtoull(argv[++i], NULL, 10);
        } else if (!strcmp(argv[i], "card=here")) {
            card = card_here();
        } else if (!strcmp(argv[i], "card")) {
            const char *why = "";
            card = card_open(&why);
            if (!card) fprintf(stderr, "simplex: no card: %s\n", why), exit(1);
        }
    }

    if (books_mode) {
        run_books(books_path, books_n, card);
    } else {
        check_surprise_divide_and_condense(card);
        run_xor_2hop(card);
        run_compound_3hop(card);
        run_copy_stream(card);
        run_tubes(card);
        run_places(card);
        run_mouth(card);
    }

    if (card) card_close(card);
    return 0;
}
