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

/* Port order differs from symbol order. Even a port with a single
 * interval can receive a return, while a silent port is still silent.
 * The reference here counts distinct ordered pairs individually. */
static void check_returns(void) {
    size_t symbol[] = {2,0,1}, flow[] = {1,15,0}, drive[3];
    Agreement votes[3];
    Simplex s = {.resolved=true,.wave=16,.flow=flow,.n_ports=3,.port_sym=symbol,.future=votes};
    for (size_t x = 0; x <= 5; x++)
        for (size_t y = 0; y <= 5; y++)
            for (size_t z = 0; z <= 5; z++) {
                votes[0] = (Agreement){x,x}, votes[1] = (Agreement){y,y}, votes[2] = (Agreement){z,z};
                size_t n = x+y+z, both = 0, first = 0;
                for (size_t i = 0; i < n; i++) for (size_t j = 0; j < n; j++) {
                    if (i == j) continue;
                    if (i < x && j < x) both++;
                    if (i >= x+y && j >= x+y) both++, first++;
                }
                simplex_drives(&s,drive);
                if (!drive[0] || !drive[1] || drive[2] || drive[0]+drive[1] != s.wave) refuse("a changed exit");
                if (both && drive[0] != 1 + 14*first/(n*n)) refuse("a changed agreement");
            }
    votes[0] = votes[1] = (Agreement){0};
    votes[2] = (Agreement){10,100};
    simplex_drives(&s,drive);
    if (drive[0] != 1) refuse("a single witness corroborated itself");
    votes[2] = (Agreement){10,7*7+3*3};
    simplex_drives(&s,drive);
    if (drive[0] != 1 + 14*(7*3+3*7)/100) refuse("a weighted agreement");
    /* Three local witnesses reach the first port. Four suffix
     * witnesses reach the second. They release only the unspent
     * quarter to the first division. The last port remains silent. */
    Agreement local[3] = {[2]={3,3}};
    votes[0] = (Agreement){4,4}, votes[2] = (Agreement){0};
    s.local = local;
    simplex_drives(&s,drive);
    size_t first = 14*6/9;
    if (drive[0] != 1+first/4 || drive[2] || drive[0]+drive[1] != s.wave)
        refuse("a repeated grant between scales");
}

/* A spelling can divide what remains after an entrance. It cannot
 * spend a figure twice by citing thousands of earlier turns. Check
 * both kinds separately and the carried division at every outside
 * prefix, including a silent port interspersed among the others. */
static void check_boundary(void) {
    size_t symbol[] = {2,0,4,5,1,3}, flow[] = {17,3,0,4,1,39};
    size_t original[6], drive[6], control[6];
    Agreement votes[6] = {0};
    Simplex s = {.resolved=true,.wave=64,.flow=flow,.n_ports=6,.port_sym=symbol,.banded=2};
    simplex_drives(&s,original);
    s.future = votes;
    votes[0] = (Agreement){10000,10000};
    simplex_drives(&s,drive);
    if (memcmp(drive,original,sizeof drive)) refuse("a self-supplied entrance");
    votes[2] = votes[5] = (Agreement){3,3};
    simplex_drives(&s,drive);
    votes[0] = (Agreement){0};
    simplex_drives(&s,control);
    if (memcmp(drive,control,sizeof drive) || drive[1] != original[1] || drive[4] != original[4] || drive[2])
        refuse("a changed entrance");
    size_t spare = 64-original[1]-original[4]-3;
    if (drive[0] != 1+(spare*6+24*(original[0]-1))/36 ||
        drive[0]+drive[3] != 2+(spare*12+24*(original[0]+original[3]-2))/36 ||
        drive[0]+drive[3]+drive[5] != 3+spare) refuse("an unbalanced spelling");

    /* The spelling has one chance to disagree on the free text
     * budget. Neither the band nor a dead port can be recruited. */
    s.future = NULL;
    for (size_t p = 0; p <= s.n_ports; p++) for (size_t ticks = 2; ticks <= s.wave+1; ticks++) {
        s.spell_port = p, s.spell_time = ticks;
        simplex_drives(&s,control);
        if (p >= s.n_ports || !original[p] || symbol[p] < s.banded) {
            if (memcmp(control,original,sizeof control)) refuse("an unavailable spelling");
            continue;
        }
        size_t outside = spare-(original[p]-1), kept = outside/ticks;
        size_t before = 0, after = 0;
        for (size_t j = 0; j < s.n_ports; j++) {
            if (j == p) continue;
            if (!original[j] || symbol[j] < s.banded) {
                if (control[j] != original[j]) refuse("a spelling changed its boundaries");
                continue;
            }
            if (!control[j]) refuse("a spelling lost support");
            before += original[j]-1, after += control[j]-1;
            if (outside && after != before*kept/outside) refuse("a misplaced spelling remainder");
        }
        if (after != kept || control[p] != 1+spare-kept) refuse("a spelling charged twice");
    }
    s.spell_port = s.spell_time = 0, s.future = votes;

    s.wave = (size_t)1 << (SPAN_PLACES >> 1);
    flow[5] += s.wave-64;
    votes[5] = (Agreement){0}, votes[2] = (Agreement){s.wave-1,s.wave-1};
    simplex_drives(&s,drive);
    if (drive[0]+drive[1]+drive[3]+drive[4]+drive[5] != s.wave || drive[0] < (s.wave >> 1) || drive[2])
        refuse("lost places at a full-width crossing");
}

/* Count the phases one by one without using a sort or a formula for
 * the common interval. Vary all four ports, including ties, dormant
 * ports, and the case where the only possible choice has no peer. */
static void check_phases(void) {
    size_t f[4], d[4], x[] = {3,2,0,1};
    Simplex s = {.resolved=true,.wave=24,.n_ports=4,.port_sym=x,.flow=f};
    for (f[0] = 0; f[0] <= s.wave; f[0]++)
        for (f[1] = 0; f[0]+f[1] <= s.wave; f[1]++)
            for (f[2] = 0; f[0]+f[1]+f[2] <= s.wave; f[2]++) {
                f[3] = s.wave-f[0]-f[1]-f[2];
                size_t offer[4] = {0}, all = 0, live = 0;
                for (size_t i = 0; i < 4; i++) if (f[i]) {
                    live++;
                    for (size_t j = 0; j < 4; j++) if (j != i && f[j])
                        for (size_t t = 0; t < s.wave; t++)
                            if (t < f[i] || t < f[j]) offer[i] += f[i];
                    all += offer[i];
                }
                simplex_drives(&s,d);
                size_t used = 0, run = 0, reserved = 0;
                for (size_t i = 0; i < 4; i++) {
                    used += d[i], run += offer[i], reserved += f[i] != 0;
                    if ((d[i] != 0) != (f[i] != 0) || used != (all ?
                        reserved+(s.wave-live)*run/all : reserved*s.wave)) refuse("a misplaced phase");
                }
            }
}

/* Compare with direct multiplication at small sizes, including
 * strict equality, and with known results one below a full span.
 * Check the actual ports after release with the band in the middle. */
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

    size_t symbol[] = {2,0,4,5,1,3}, of[] = {1,4,0,5,2,3}, flow[] = {17,3,0,4,1,39};
    size_t base[6], d[6];
    Simplex s = {.resolved=true,.wave=64,.flow=flow,.n_ports=6,.port_sym=symbol,.banded=2,
                 .port_of=of,.port_of_len=6,.repeated=3};
    simplex_drives(&s,base);
    size_t f = base[0]+base[3]-2, t = f+base[5]-1, moved = 0;
    for (size_t n = 1; n <= 12; n++) for (size_t v = 0; v <= n; v++) {
        Departures a = {n,v,v};
        size_t r = simplex_exit_radius(&a,f,t);
        size_t give = r ? r*(t*v-f*n)/((r+1)*n) : 0;
        moved += give;
        s.waiting = &a;
        simplex_drives(&s,d);
        if (d[1] != base[1] || d[4] != base[4] || d[2] || !d[5] || d[5]+give != base[5] ||
            d[0] != base[0]+give*base[0]/(f+2) || d[0]+d[3] != f+2+give)
            refuse("a misplaced departure");
    }
    if (!moved) refuse("no departure tested");

    /* An exclusive reading can erase every alternative before the
     * last division. Withdraw only a repetition with two witnesses. */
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

/* Independently evaluate the cumulative boundaries instead of
 * following a physical remainder from one port to the next. The
 * paid share first goes back from the durations to the flow. The
 * evidence then multiplies the odds of every pair of text exits:
 * at each boundary the cells passed are those the exact shares
 * w_i r_i / sum_j w_j r_j give, w_i the cells above the one kept. */
static void region_case(size_t wave, size_t *flow, size_t *rate, size_t accepted) {
    typedef unsigned __int128 Wide;
    typedef unsigned _BitInt(256) Joint;
    size_t symbol[] = {3,0,2,1}, prior[4], loose[4], d[4], neutral[] = {1,1,1,1}, flat[4];
    Simplex s = {.resolved=true,.wave=wave,.flow=flow,.n_ports=4,.port_sym=symbol,.banded=1};
    simplex_drives(&s,prior);
    s.accept=accepted;
    simplex_drives(&s,loose);
    s.region=rate;
    simplex_drives(&s,d);
    s.region=neutral;
    simplex_drives(&s,flat);
    Wide B=0, T=0, U=0, claim=0, old=0, raw=0;
    size_t now=0, released=0;
    for (size_t i=0; i<4; i++) if (flow[i] && symbol[i])
        B+=prior[i]-1, U+=flow[i]-1, T+=(Wide)(loose[i]-1)*rate[symbol[i]];
    for (size_t i=0; i<4; i++) {
        if ((flow[i]!=0)!=(d[i]!=0)) refuse("a change in support");
        if (flat[i]!=loose[i]) refuse("equal rates moved a choice");
        if (!symbol[i] || !flow[i] || !B) {
            if (d[i]!=prior[i]) refuse("a change outside the available cells");
            continue;
        }
        old+=prior[i]-1, raw+=flow[i]-1, released+=loose[i]-1;
        if (U && released!=(size_t)(((Joint)(wave-accepted)*U*old+(Joint)accepted*B*raw)/((Joint)wave*U)))
            refuse("a lost release remainder");
        claim+=(Wide)(loose[i]-1)*rate[symbol[i]], now+=d[i]-1;
        if (T && now!=(size_t)((Joint)B*claim/T)) refuse("a lost prefix remainder");
    }
    if (d[0]+d[1]+d[2]+d[3]!=wave) refuse("an unbalanced text payment");
}

static void check_regions(void) {
    for (size_t w=1; w<=13; w++) for (size_t x=0; x<=w; x++)
        for (size_t y=0; y<=w-x; y++) for (size_t z=0; z<=w-x-y; z++) {
            size_t f[]={x,y,z,w-x-y-z}, even[]={1,1,1,1}, split[]={1,w,1,w}, apart[]={w,1,w*w,2};
            for (size_t k=0; k<=w; k++) region_case(w,f,even,k), region_case(w,f,split,k), region_case(w,f,apart,k);
        }
    size_t w=(size_t)1<<(SPAN_PLACES/2);
    size_t large[]={w-1,0,0,1}, near[]={w-5,1,2,2}, rates[]={w,1,w,w}, veto[]={1,1,w,1};
    region_case(w,large,rates,w), region_case(w,near,rates,w-1), region_case(w,near,rates,1), region_case(w,near,veto,0);
}

/* A self-authored request and an external cue have distinct
 * authority. Only the former has a clock ceiling. Compare the
 * actual carried allocation to cumulative divisions on each side. */
static void entrance_case(size_t w, size_t *f, size_t limit) {
    typedef unsigned __int128 Wide;
    size_t sym[] = {1,0,3,2}, start[4], end[4];
    Simplex s = {.resolved=true,.n_ports=4,.flow=f,.port_sym=sym,.banded=2,.band_first=1,.wave=w};
    simplex_drives(&s,start);
    s.entry_limit=true, s.entry_room=limit;
    simplex_drives(&s,end);
    size_t inside=start[0]+start[3], spare=(start[0]!=0)+(size_t)(start[3]!=0);
    size_t keep = limit<spare ? spare : limit;
    if (keep>inside || inside==w) keep=inside;
    size_t before=0, after=0, old=0, given=0;
    for (size_t i=0; i<4; i++) {
        if ((end[i]!=0)!=(start[i]!=0)) refuse("a lost invitation");
        if (sym[i]==1 || sym[i]==2) {
            if (end[i]>start[i]) refuse("an increased invitation");
            before += start[i]-(start[i]!=0);
            after += end[i]-(end[i]!=0);
            if (inside>spare && after!=(Wide)before*(keep-spare)/(inside-spare))
                refuse("a wrong internal entrance share");
        } else {
            if (end[i]<start[i]) refuse("a reversed return");
            old+=start[i], given+=end[i]-start[i];
            if (w>inside && given!=(Wide)old*(inside-keep)/(w-inside))
                refuse("a wrong external return");
        }
    }
    if (end[0]+end[3]!=keep || end[1]+end[2]!=w-keep) refuse("an unbalanced invitation");
}

static void check_entrances(void) {
    for (size_t w=1; w<=13; w++)
        for (size_t a=0; a<=w; a++) for (size_t b=0; b<=w-a; b++) for (size_t c=0; c<=w-a-b; c++) {
            size_t f[]={a,b,c,w-a-b-c};
            for (size_t t=0; t<=w; t++) entrance_case(w,f,t);
        }
    size_t w=(size_t)1<<(SPAN_PLACES/2);
    size_t high[]={w-6,1,2,3}, pure[]={w-1,0,0,1};
    entrance_case(w,high,0), entrance_case(w,high,w-7), entrance_case(w,high,w/3);
    entrance_case(w,pure,0);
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

int main(int argc, char **argv) {
    for (size_t i = 0; i < sizeof(span); i++) check_tables(i);
    check_invitation();
    check_entrances();
    check_returns(), check_boundary(), check_phases(), check_departures(), check_regions();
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
