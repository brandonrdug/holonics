/* panel.c: a panel's questions asked of Athena after she has heard (src/athena), by `holarchy panel` and `athena ask` alike: the
 * instrument that measures her, not a part of her. Moved from `holarchy panel` as it stood on December 17 (main fd678b3d5),
 * every row and count it printed the same.
 *
 * Questions over forked processes, alone on the cores and off the card, each question beginning where the hearing left her, so the
 * answers (`size` octets each, shared) are the same from one process as from many. A row of text carries on only her carried
 * remainders. A raster carries the lines and phases of the rings as well. A resident instance can restore these few
 * observations in a worker. A laboratory tier or a group of related drawings still has a process of its own. */
#include "panel.h"

#include <sched.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static size_t now_ms(void) {
    struct timespec ts = {0};
    return clock_gettime(CLOCK_MONOTONIC, &ts), (size_t)ts.tv_sec * 1000u + (size_t)(ts.tv_nsec / 1000000L);
}

typedef struct { Simplex *m; size_t remainder, n; word *places; } Kept; /* a medium's remainders as the hearing left them */
static Kept *kept;
static size_t n_kept, kept_cap;
static size_t *cursor, cursor_cap;

/* The rings' whole turns, named for the questions' processes where the card is (rings_named): a room shared with them, a slot to a
 * process, where a question puts its turn and waits, and her own process, holding the card, names it and says so. */
typedef struct { size_t n, F, slot; unsigned char *room; } Apart;
static Apart apart;
static size_t ask_slot; /* the slot of the process asking, set as it is forked */

static void keep(Simplex *m) {
    kept = room_for(kept, &kept_cap, n_kept + 1, sizeof *kept);
    kept[n_kept] = (Kept){m, m->remainder, m->n_places, malloc(m->n_places * sizeof *m->places + 1)};
    if (m->n_places) memcpy(kept[n_kept].places, m->places, m->n_places * sizeof *m->places);
    n_kept++;
}

/* A question need not copy the tables to reset a measured passage.
 * Keep each ring's phase and the symbols that contribute to a next
 * context. rings_rest deals the weights again at these phases. */
static void phases(Athena *a, bool save) {
    Rings *r = &a->rings;
    if (a->hearing != &a->comparisons || r->names || r->follows) return;
    size_t n = r->n_ring + r->n_above + 1 + 1;
    for (size_t k = 0; k < r->n_ring; k++) n = hold_sum(n,r->ring[k].period,"a ring's phase");
    if (save) cursor = room_for(cursor,&cursor_cap,n,sizeof *cursor);
    if (n > cursor_cap) refuse("a changed ring in a question");
    size_t j = 0;
    if (save) cursor[j++] = r->last, cursor[j++] = r->upleft;
    else r->last = cursor[j++], r->upleft = cursor[j++];
    for (size_t k = 0; k < r->n_ring+r->n_above; k++) {
        Ring *g = k < r->n_ring ? r->ring+k : r->above+(k-r->n_ring);
        if (save) cursor[j++] = g->at;
        else g->at = cursor[j++];
        if (k >= r->n_ring) continue;
        size_t bytes = g->period*sizeof *g->line;
        if (save) memcpy(cursor+j,g->line,bytes);
        else memcpy(g->line,cursor+j,bytes);
        j += g->period;
    }
}

void panel_keep(Athena *a) {
    for (size_t i = 0; i < n_kept; i++) free(kept[i].places);
    n_kept = 0;
    for (size_t k = 0; k < a->h.n; k++) keep(&a->h.lv[k].m);
    keep(&a->mouth);
    phases(a,true);
}

void panel_rewind(Athena *a) {
    phases(a,false);
    for (size_t i = 0; i < n_kept; i++) {
        Simplex *m = kept[i].m;
        m->places = room_for(m->places, &m->places_cap, kept[i].n + 1, sizeof *m->places);
        memcpy(m->places, kept[i].places, kept[i].n * sizeof *m->places), m->n_places = kept[i].n, m->remainder = kept[i].remainder;
    }
}

void panel_afresh(Athena *a) { /* no crew came with the process */
    Holarchy *h = &a->h;
    panel_rewind(a);
    h->hold.crew = NULL;
    for (size_t k = 0; k < h->n; k++) h->lv[k].m.crew = NULL;
    a->rings.crew = NULL;
}

static size_t *apart_state(size_t slot) { return (size_t *)(apart.room + slot * apart.slot); }

static void named_apart(void *ctx, const Met *as_heard, const Met *moved, const size_t *w, size_t *fin) { /* a question's side */
    (void)ctx;
    size_t *state = apart_state(ask_slot), L = (apart.F + 1) << 1;
    Met *m = (Met *)(state + 1);
    size_t *ws = (size_t *)(m + (apart.n << 1)), *fs = ws + L;
    memcpy(m, as_heard, apart.n * sizeof *m), memcpy(m + apart.n, moved, apart.n * sizeof *m), memcpy(ws, w, L * sizeof *ws);
    __atomic_store_n(state, 1, __ATOMIC_RELEASE);
    while (__atomic_load_n(state, __ATOMIC_ACQUIRE) != 1 + 1) sched_yield();
    memcpy(fin, fs, L * sizeof *fin), __atomic_store_n(state, 0, __ATOMIC_RELEASE);
}

static bool named_served(Athena *a, size_t slots) { /* her side: each turn put, named; whether any was */
    bool any = false;
    for (size_t k = 0; k < slots; k++) {
        size_t *state = apart_state(k), L = (apart.F + 1) << 1;
        if (__atomic_load_n(state, __ATOMIC_ACQUIRE) != 1) continue;
        Met *m = (Met *)(state + 1);
        size_t *ws = (size_t *)(m + (apart.n << 1)), *fs = ws + L;
        rings_named(&a->rings, m, m + apart.n, ws, fs), __atomic_store_n(state, 1 + 1, __ATOMIC_RELEASE), any = true;
    }
    return any;
}

typedef void Ask(void *ctx, size_t i, unsigned char *out);
/* With a single zoned instance, the workers can use their host
 * mirror for the interior. Every whole-turn score goes through
 * named_apart to the parent. No child enters a card context, and
 * the parent need not stage another copy of all the figures. */
static bool resident(const Athena *a) {
    const Rings *r = &a->rings;
    return a->card && card_processors(a->card)>1 && r->zoned && r->knows && r->n_ring && r->n_figure &&
        !r->names && !r->follows && r->peer.self == &a->comparisons;
}

/* Questions 0 to n: those from `alone` on a process each, forked as the hearing left her from whichever process is free, and then
 * those under `alone` in the process each is dealt to, in turn (a raster asked after a row read what the row left in its process,
 * and its answer hung on which process asked it). */
static unsigned char *asked_apart(Athena *a, size_t forks, size_t n, size_t alone, size_t groups, size_t stride, size_t size, Ask *ask, void *ctx) {
    /* The first ask of a name writes its whole row of answers. Dispatch
     * that job once, without forking the empty slots that follow it. */
    size_t grouped = hold_product(groups,stride,"a panel's grouped asks");
    if (alone > n || grouped > n - alone || (groups && !stride)) refuse("a panel's answer slots");
    size_t tasks = n - grouped + groups;
    size_t bytes = hold_sum(hold_product(n,size,"a panel's slots"),1,"a panel's slots");
    unsigned char *all = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
    size_t ways = forks ? forks : (size_t)sysconf(_SC_NPROCESSORS_ONLN);
    if (ways > tasks) ways = tasks;
    if (all == MAP_FAILED) refuse("a room shared with the questions");
    fflush(stdout), fflush(stderr);
    Rings *rings = &a->rings;
    bool served = a->card && card_processors(a->card) > 1 && rings->zoned && rings->n_ring && rings->n_figure;
    bool reuse = resident(a) && groups; /* one process per reference passage, which can introduce new ports */
    if (served) { /* the whole turns named on the card, for every process */
        apart = (Apart){rings_places(rings), rings->n_figure, 0, NULL};
        apart.slot = sizeof(size_t) + (apart.n << 1) * sizeof(Met) + (((apart.F + 1) << 1) << 1) * sizeof(size_t);
        apart.room = mmap(NULL, ways * apart.slot + 1, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
        if (apart.room == MAP_FAILED) refuse("a room shared with the questions");
        rings->apart = named_apart, rings->apart_ctx = NULL;
    }
    size_t *next = mmap(NULL, sizeof *next, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0); /* the next question past the
                                                         * rows, taken by whichever process is free: a name's drawings are one
                                                         * question of seconds, and dealt in turn the 20 of them fell to 3 of 24 */
    if (next == MAP_FAILED) refuse("a room shared with the questions");
    *next = alone;
    pid_t *worker = calloc(ways + 1, sizeof *worker);
    for (size_t w = 0; w < ways && w < n; w++) {
        worker[w] = fork();
        if (worker[w] < 0) refuse("a panel worker");
        if (!worker[w]) {
            crew_loose(a->crew); /* not on core 0 with the rest */
            ask_slot = w;
            for (size_t job; (job = __atomic_fetch_add(next, 1, __ATOMIC_RELAXED)) < tasks;) {
                size_t i = job - alone < groups ? alone + (job-alone)*stride : job - groups + grouped;
                /* One independent child for the remaining shown
                 * turns. Temporary units named while reading the
                 * rasters must never reach this worker's text rows. */
                bool series = reuse && job-alone >= groups;
                pid_t c = fork();
                if (!c) {
                    ask(ctx,i,all+i*size);
                    while (series && (job = __atomic_fetch_add(next,1,__ATOMIC_RELAXED)) < tasks) {
                        i = job-groups+grouped;
                        ask(ctx,i,all+i*size);
                    }
                    _exit(0);
                }
                int child = 0;
                if (c < 0 || waitpid(c, &child, 0) != c || !WIFEXITED(child) || WEXITSTATUS(child)) _exit(1);
                if (series) break;
            }
            for (size_t i = w; i < alone && i < n; i += ways) ask(ctx, i, all + i * size); /* a row's process goes on to its next row */
            fflush(stderr), _exit(0);
        }
    }
    if (served) {
        rings->apart = NULL;
        if (!resident(a)) rings_surface(rings,a->card);
    }
    for (size_t w = 0, status = 0, left = ways < n ? ways : n; left;) { /* its own workers only: the caller may have children of its own */
        bool any = served && named_served(a, ways < n ? ways : n);
        for (w = 0; w < ways && w < n; w++) {
            int got = 0;
            pid_t r = worker[w] ? waitpid(worker[w], &got, served ? WNOHANG : 0) : 0;
            if (!r) continue;
            if (r != worker[w] || !WIFEXITED(got) || WEXITSTATUS(got)) status++;
            if (status) refuse("a question's process");
            worker[w] = 0, left--, any = true;
        }
        if (!any) sched_yield();
    }
    if (served) {
        if (!resident(a)) rings_surface(rings,NULL);
        munmap(apart.room, ways * apart.slot + 1), apart.room = NULL;
    }
    munmap(next, sizeof *next);
    free(worker);
    return all;
}

typedef struct { Athena *a; const Panel *p; char (*line)[4096]; } Rows;

static size_t letter_cost(const Holarchy *h) { /* what the letter she has just heard cost her, to 2^-HOLD_FRACTION of a bit */
    size_t W = hold_lg((size_t)1 << (SPAN_PLACES >> 1)), f = h->lv[0].m.heard_flow;
    return f ? W - hold_lg(f) : W + ((size_t)1 << HOLD_FRACTION);
}

/* The gauge's commitment: a write heard back by her as its hearer, from where the prompt left her, and what its letters cost her
 * (the bits a letter, beside what the world's own going-on after the same prompt costs her). The questions teach nothing. */
static size_t heard_back(Athena *a, const char *prompt, const size_t *sym, size_t n, size_t *zero, size_t *flows) {
    Holarchy *h = &a->h;
    size_t spent = 0;
    panel_afresh(a), holarchy_reset(h);
    for (const char *c = prompt; *c; c++) holarchy_hear(h, (unsigned char)*c);
    for (size_t i = 0; i < n; i++) {
        holarchy_hear(h,sym[i]);
        spent += letter_cost(h), *zero += !h->lv[0].m.heard_flow;
        if (flows) flows[i] = h->lv[0].m.heard_flow;
    }
    return spent;
}

static size_t unescaped_syms(const char *c, size_t *out, size_t cap) { /* a field of a row, as she says or hears it, to its end */
    size_t n = 0;
    for (; *c && *c != '\t' && *c != '\n' && n < cap; c++)
        if (c[0] == '\\' && (c[1] == 'n' || c[1] == 't')) out[n++] = c[1] == 'n' ? '\n' : '\t', c++;
        else if (c[0] == '\\' && (c[1] == '0' || c[1] == '1')) out[n++] = (size_t)(c[1] - '0'), c++; /* a pixel she said */
        else out[n++] = (unsigned char)*c;
    return n;
}

typedef struct { Athena *a; const Panel *p; char (*line)[4096]; const unsigned char *answers; size_t each; const size_t *row; } Gauged;

/* Write the gauge from the original octets. The two-level display escapes cannot
 * distinguish 0 and 2, 1 and 3, or a backslash before n from a line end. */
enum { ROW_BYTES = 4096, WRITE_BYTES = ROW_BYTES * 2 };
typedef struct {
    char text[ROW_BYTES + WRITE_BYTES * 2 + 1];
    unsigned char raw[WRITE_BYTES];
    size_t length, named;
} Answer;
enum { GAUGE_HER, GAUGE_HER_N, GAUGE_WORLD, GAUGE_WORLD_N, GAUGE_HER_ZERO, GAUGE_WORLD_ZERO, GAUGE_PIXELS, GAUGE_WORDS };

/* Give each passage a fresh process. Even a passage which teaches
 * nothing can introduce a port for a formerly unseen symbol. A
 * successor may not be present until after its price is read. */
enum { BACK, HEARD, SAID };
static size_t carto_phase_of(const Holarchy *h, size_t prev_sym, bool at_start) {
    if (at_start) return CARTO_PHASE_REST;
    const Registers *r = h->binder;
    if (r && prev_sym < r->kinds && r->rest && r->rest[prev_sym]) return CARTO_PHASE_REST;
    if (prev_sym < h->n_cut0) {
        size_t c = h->cut0[prev_sym];
        if (c == CUT_SEP) return CARTO_PHASE_SEP;
        if (c == CUT_WORD) return CARTO_PHASE_WORD;
    }
    return CARTO_PHASE_OTHER;
}

static void ask_gauged(void *ctx, size_t i, unsigned char *out) {
    const Gauged *g = ctx;
    size_t ways = g->p->choices ? 3 : 2, way = i % ways;
    i /= ways;
    const char *line = g->line[g->row[i]], *tab1 = strchr(line, '\t'), *tab2 = strchr(tab1 + 1, '\t');
    const Answer *mine = (const Answer *)(g->answers + g->row[i] * g->each);
    char prompt[4096];
    size_t w = 0, sym[WRITE_BYTES], n, got[GAUGE_WORDS] = {0};
    for (const char *c = tab1 + 1; c < tab2; c++) /* the prompt as she hears it: \n a line end, \t a tab */
        if (c[0] == '\\' && (c[1] == 'n' || c[1] == 't')) prompt[w++] = c[1] == 'n' ? '\n' : '\t', c++;
        else prompt[w++] = *c;
    prompt[w] = 0;
    if (way == BACK) {
        n = mine->length;
        for (size_t j = 0; j < n; j++) {
            sym[j] = mine->raw[j];
            if (g->a->made.sight && sym[j] - g->a->made.first < g->a->made.kinds) got[GAUGE_PIXELS]++;
        }
        got[GAUGE_HER] = heard_back(g->a, prompt, sym, n, &got[GAUGE_HER_ZERO], NULL), got[GAUGE_HER_N] = n;
        memcpy(out, got, sizeof got);
        return;
    }
    bool dots = true;
    for (const char *c = tab2 + 1; *c && dots; c++) dots = *c == '.';
    if (!dots) {
        n = unescaped_syms(tab2+1,sym,ROW_BYTES);
        size_t *record = (size_t *)out + GAUGE_WORDS;
        got[GAUGE_WORLD_N] = n;
        if (way == HEARD)
            got[GAUGE_WORLD] = heard_back(g->a,prompt,sym,n,&got[GAUGE_WORLD_ZERO],g->p->prices ? record : NULL);
        else {
            /* The ordinary receipt prices a passage on hearing. The
             * other question is what would fit on the writer's circle
             * after exactly this prefix, including the spent counts.
             * Follow a symbol only after measuring both quantities. */
            Holarchy *h = &g->a->h;
            panel_afresh(g->a), holarchy_reset(h);
            Carto carto;
            bool do_carto = g->p->carto != NULL;
            if (do_carto) carto_init(&carto);
            size_t prev_sym = 0;
            bool at_start = true;
            for (const char *c = prompt; *c; c++) {
                prev_sym = (unsigned char)*c, at_start = false;
                holarchy_hear(h, prev_sym);
            }
            if (do_carto) carto_attach(&carto, h), carto_begin_passage(&carto, h);
            for (size_t j = 0; j < n; j++) {
                size_t ph = do_carto ? carto_phase_of(h, prev_sym, at_start) : 0;
                Choice choice = {.symbol=sym[j]};
                holarchy_clamp(h,&choice);
                if (do_carto) carto_step_truth(&carto, h, sym[j], ph);
                prev_sym = sym[j], at_start = false;
                *record++ = choice.flow, *record++ = choice.arc;
            }
            if (do_carto) {
                carto_detach(&carto, h);
                carto_flush_runs(&carto.sum.mob);
                memcpy((size_t *)out + GAUGE_WORDS + ROW_BYTES * 2, &carto.sum, sizeof carto.sum);
                carto_free(&carto);
            }
        }
    }
    memcpy(out, got, sizeof got);
}

static void ask_row(void *ctx, size_t i, unsigned char *answer) { /* a panel's row: its prompt heard, what she says, the line */
    const Rows *r = ctx;
    Holarchy *h = &r->a->h;
    const Panel *p = r->p;
    Answer *receipt = (Answer *)answer;
    char *line = r->line[i], prompt[4096], out[WRITE_BYTES], *tab1 = strchr(line, '\t'), *tab2 = strchr(tab1 + 1, '\t');
    panel_afresh(r->a), *tab1 = *tab2 = 0;
    size_t w = 0, ref = 0, at = 0, cap = sizeof receipt->text, named = h->asked_names; /* the line, then the units the question named */
    for (const char *c = tab1 + 1; *c; c++) /* the prompt as she hears it: \n a line end, \t a tab */
        if (c[0] == '\\' && (c[1] == 'n' || c[1] == 't')) prompt[w++] = c[1] == 'n' ? '\n' : '\t', c++;
        else prompt[w++] = *c;
    prompt[w] = 0;
    for (const char *c = tab2 + 1; *c; c++) ref += !(c[0] == '\\' && (c[1] == 'n' || c[1] == 't'));
    size_t most = ref + ref / 2 + 8;
    h->prompt_at = h->hold.n_seq;
    holarchy_reset(h);
    size_t said_syms[WRITE_BYTES], want_syms[4096], n_ws = 0;
    for (const char *c = tab2 + 1; *c && n_ws < sizeof want_syms / sizeof *want_syms; c++) /* the world's going-on as symbols */
        if (c[0] == '\\' && (c[1] == 'n' || c[1] == 't')) want_syms[n_ws++] = c[1] == 'n' ? '\n' : '\t', c++;
        else if (c[0] == '\\' && (c[1] == '0' || c[1] == '1')) want_syms[n_ws++] = r->a->made.first + (size_t)(c[1] - '0'), c++;
        else want_syms[n_ws++] = (unsigned char)*c;
    bool dots = true;
    for (size_t k = 0; k < n_ws && dots; k++) dots = want_syms[k] == '.';
    bool trace = p->trace_begin && p->trace_begin(p->trace_ctx, h, line, prompt, tab2 + 1, want_syms, dots ? 0 : n_ws);
    if (!trace)
        for (const char *c = prompt; *c; c++) athena_hear(r->a, (unsigned char)*c);
    for (w = 0; w < most; w++) {
        size_t sym = athena_say(r->a);
        if (sym == NONE) break;
        receipt->raw[w] = (unsigned char)sym;
        out[w] = sym < 2 ? (char)(sym + 1 + 1) : (char)sym, said_syms[w] = sym; /* a pixel she says among letters: kept as octets 2 and 3 */
    }
    out[w] = 0;
    if (trace) p->trace_end(p->trace_ctx, h, line, said_syms, w);
    at += (size_t)snprintf((char *)answer, cap, "%s\t%s\t", line, tab1 + 1);
    for (const char *c = out; *c && at + 4 < cap; c++)
        if (*c == '\n') answer[at++] = '\\', answer[at++] = 'n';
        else if (*c == '\t') answer[at++] = '\\', answer[at++] = 't';
        else if (*c == 2 || *c == 3) answer[at++] = '\\', answer[at++] = (unsigned char)('0' + *c - 2); /* written \0 and \1 */
        else answer[at++] = (unsigned char)*c;
    snprintf((char *)answer + at, cap - at, "\t%s\n", tab2 + 1);
    receipt->length = w, receipt->named = h->asked_names - named;
}

typedef struct { Athena *a; const size_t *names; const unsigned char *shown; size_t asks, turn, line_n, each; Hearing *hearing; } Sight;

/* A name's asks are one process: the first begins where the hearing left her, and each after it where the one before left her
 * remainders, so its drawings differ as hers do. Begun alike, the 16 asks of a name were one drawing 16 times (December 14: "112
 * of 160 drawn as asked" was 7 names of 10). The question of the name's first ask asks them all, into its own slot and the next. */
static void ask_drawn(void *ctx, size_t i, unsigned char *out) { /* a name asked for: the raster she draws after it, each pixel's
                                                                 * grey, then whether she names it, then its lit pixels */
    const Sight *g = ctx;
    Holarchy *h = &g->a->h;
    size_t first = g->a->made.first, kinds = g->a->made.kinds;
    if (i % g->asks) return; /* asked with the name's first */
    for (size_t a = 0; a < g->asks; a++, out += g->each) {
        size_t name = g->names[i / g->asks], lit = 0, named;
        if (!a) panel_afresh(g->a);
        holarchy_reset(h), athena_hear(g->a, '\n'), athena_hear(g->a, name), athena_hear(g->a, first);
        for (size_t k = 1; k < g->turn; k++) {
            size_t y = athena_say(g->a);
            out[k] = (unsigned char)(y - first < kinds ? (y - first) * 255 / (kinds - 1) : 128);
            lit += y != first && y - first < kinds;
        }
        named = athena_say(g->a) == name, memcpy(out + g->turn, &named, sizeof named), memcpy(out + g->turn + sizeof named, &lit, sizeof lit);
    }
}

static void ask_shown(void *ctx, size_t q, unsigned char *out) { /* a raster she never heard, with no name before it: the name she says */
    const Sight *g = ctx;
    Holarchy *h = &g->a->h;
    if (g->hearing) g->hearing->vote = (TurnVote){NONE,NONE,NONE,0,0};
    panel_afresh(g->a), holarchy_reset(h), athena_hear(g->a, '\n');
    for (size_t k = 0; k < g->turn; k++) athena_hear(g->a, g->shown[q * g->line_n + 1 + k]);
    size_t said = athena_say(g->a);
    memcpy(out, &said, sizeof said);
    if (g->hearing) memcpy(out + sizeof said, &g->hearing->vote, sizeof(TurnVote));
}

static void ask_began(void *ctx, size_t i, unsigned char *out) { /* a name alone, its asks in one process: what she says after it */
    const Sight *g = ctx;
    Holarchy *h = &g->a->h;
    if (i % g->asks) return;
    for (size_t a = 0; a < g->asks; a++, out += sizeof(size_t)) {
        if (!a) panel_afresh(g->a);
        holarchy_reset(h), athena_hear(g->a, '\n'), athena_hear(g->a, g->names[i / g->asks]);
        size_t said = athena_say(g->a);
        memcpy(out, &said, sizeof said);
    }
}

typedef struct { Rows *rows; Sight *sight; size_t n_rows, n_drawn; } Questions;

static void ask_any(void *ctx, size_t i, unsigned char *out) { /* a row, a name asked for, or a raster shown */
    const Questions *q = ctx;
    if (i < q->n_rows) ask_row(q->rows, i, out);
    else if (i < q->n_rows + q->n_drawn) ask_drawn(q->sight, i - q->n_rows, out);
    else ask_shown(q->sight, i - q->n_rows - q->n_drawn, out);
}

/* The judge of her drawings outside her: named rasters (a name, its pixels, a line end, as the world lays them), the one of them
 * nearest a drawing, each moved to its own centre of ink, by the pixels that differ (Fable's rule, December 15: a drawing is judged
 * by a judge outside the table that drew it; on the 60,000 heard it names 1,867 of the first 2,000 test digits). */
static void centred_bits(const unsigned char *px, size_t side, uint64_t *bits, size_t words) { /* a raster of side x side pixels
                                                         * (nought: no ink), moved so its whole-number centre of ink is the middle */
    size_t sy = 0, sx = 0, ink = 0, cy = side >> 1, cx = side >> 1;
    for (size_t y = 0; y < side; y++)
        for (size_t x = 0; x < side; x++)
            if (px[y * side + x]) sy += y, sx += x, ink++;
    if (ink) cy = sy / ink, cx = sx / ink;
    memset(bits, 0, words * sizeof *bits);
    for (size_t y = 0; y < side; y++)
        for (size_t x = 0; x < side; x++) {
            size_t ty = y + (side >> 1), tx = x + (side >> 1); /* moved by (middle - centre), kept unsigned */
            if (!px[y * side + x] || ty < cy || tx < cx || ty - cy >= side || tx - cx >= side) continue;
            size_t at = (ty - cy) * side + (tx - cx);
            bits[at >> 6] |= (uint64_t)1 << (at & 63);
        }
}

typedef struct { uint64_t *bits; unsigned char *name; size_t n, words; } Judge;

static Judge judge_of(const char *path, size_t side, size_t first, size_t kinds) { /* the named rasters, each centred */
    Judge j = {0};
    FILE *f = fopen(path, "rb");
    if (!f) refuse("the judge's rasters");
    size_t line = side * side + 1 + 1 + 1, cap = 0;
    unsigned char *buf = malloc(line), *px = malloc(side * side);
    j.words = (side * side + 63) >> 6;
    while (fread(buf, 1, line, f) == line) {
        j.bits = room_for(j.bits, &cap, (j.n + 1) * j.words, sizeof *j.bits);
        j.name = resized(j.name, j.n + 1, 1), j.name[j.n] = buf[0];
        for (size_t k = 0; k < side * side; k++) px[k] = buf[1 + k] - first < kinds && (buf[1 + k] - first) << 1 >= kinds; /* inked */
        centred_bits(px, side, j.bits + j.n * j.words, j.words), j.n++;
    }
    fclose(f), free(buf), free(px);
    return j;
}

static unsigned char judged(const Judge *j, const unsigned char *grey, size_t side) { /* the name of the nearest */
    unsigned char *px = malloc(side * side), best_name = 0;
    uint64_t *b = malloc(j->words * sizeof *b);
    for (size_t k = 0; k < side * side; k++) px[k] = grey[k] >= 128;
    centred_bits(px, side, b, j->words);
    size_t best = NONE;
    for (size_t i = 0; i < j->n; i++) {
        size_t d = 0;
        for (size_t w = 0; w < j->words; w++) d += (size_t)__builtin_popcountll(j->bits[i * j->words + w] ^ b[w]);
        if (d < best) best = d, best_name = j->name[i];
    }
    free(px), free(b);
    return best_name;
}

/* The gauge: each row of its kinds heard back, a process each, her write and the world's own going-on beside it. */
static void gauge(Athena *a, const Panel *p, char (*line)[4096], size_t n_rows, const unsigned char *answers, size_t each, FILE *log) {
    size_t *row = malloc((n_rows + 1) * sizeof *row), n_g = 0, kinds_cap = n_rows + 1, n_kinds = 0;
    for (size_t i = 0; i < n_rows; i++) {
        size_t len = strcspn(line[i], ":\t");
        for (const char *k = p->gauged; k && *k && (!n_g || row[n_g - 1] != i); k = strchr(k, ',') ? strchr(k, ',') + 1 : "")
            if (strcspn(k, ",") == len && !strncmp(line[i], k, len)) row[n_g++] = i;
    }
    Gauged gd = {a, p, line, answers, each, row};
    if (p->prices) {
        static const char hex[] = "0123456789abcdef";
        char encoded[2 * WRITE_BYTES + 1];
        for (size_t i = 0; i < n_g; i++) {
            const Answer *mine = (const Answer *)(answers + row[i] * each);
            for (size_t j = 0; j < mine->length; j++) encoded[2 * j] = hex[mine->raw[j] >> 4], encoded[2 * j + 1] = hex[mine->raw[j] & 15];
            encoded[2 * mine->length] = 0, fprintf(log, "gauge octets=%.*s %s\n", (int)strcspn(line[row[i]], "\t"), line[row[i]], encoded);
        }
        fflush(log);
    }
    size_t ways = p->choices ? 3 : 2;
    size_t carto_words = p->carto ? (sizeof(CartoSummary) + sizeof(size_t) - 1) / sizeof(size_t) : 0;
    size_t fields = GAUGE_WORDS + (p->choices ? ROW_BYTES*2 : p->prices ? ROW_BYTES : 0) + carto_words;
    size_t tasks = hold_product(n_g,ways,"a gauge's passages");
    size_t *got = n_g ? (size_t *)asked_apart(a, p->forks, tasks, 0, 0, 1, fields * sizeof(size_t), ask_gauged, &gd) : NULL;
    size_t (*by_kind)[GAUGE_WORDS + 1] = calloc(kinds_cap, sizeof *by_kind), *first = calloc(kinds_cap, sizeof *first);
    CartoSummary *kind_carto = p->carto ? calloc(kinds_cap, sizeof *kind_carto) : NULL;
    CartoSummary all_carto = {0};
    for (size_t i = 0; i < n_g; i++) {
        size_t *x = got + (i*ways+HEARD)*fields, len = strcspn(line[row[i]], ":\t");
        for (size_t j = 0; j < GAUGE_WORDS; j++) x[j] += got[(i*ways+BACK)*fields+j];
        size_t k = 0;
        fprintf(log, "gauge row=%.*s her write millibits a letter=%zu of %zu", (int)strcspn(line[row[i]], "\t"), line[row[i]],
                x[GAUGE_HER_N] ? (x[GAUGE_HER] * 1000 / x[GAUGE_HER_N]) >> HOLD_FRACTION : 0, x[GAUGE_HER_N]);
        if (x[GAUGE_WORLD_N]) fprintf(log, ", the world's going-on=%zu of %zu", (x[GAUGE_WORLD] * 1000 / x[GAUGE_WORLD_N]) >> HOLD_FRACTION, x[GAUGE_WORLD_N]);
        fprintf(log, ", zero-flow=%zu world-zero=%zu raster-octets=%zu world-price=%zu",
                x[GAUGE_HER_ZERO], x[GAUGE_WORLD_ZERO], x[GAUGE_PIXELS], x[GAUGE_WORLD]);
        if (x[GAUGE_PIXELS]) {
            const Answer *mine = (const Answer *)(answers + row[i]*each);
            size_t start = 0;
            while (start < mine->length && (size_t)mine->raw[start] - a->made.first >= a->made.kinds) start++;
            fprintf(log, " first-raster=%zu",start);
        }
        fputc('\n',log);
        if (p->prices && x[GAUGE_WORLD_N]) {
            fprintf(log,"gauge flows=%.*s",(int)strcspn(line[row[i]],"\t"),line[row[i]]);
            for (size_t j = 0; j < x[GAUGE_WORLD_N]; j++) fprintf(log," %zu",x[GAUGE_WORDS+j]);
            fputc('\n',log);
        }
        if (p->choices && x[GAUGE_WORLD_N]) {
            const size_t *r = got + (i*ways+SAID)*fields;
            if (r[GAUGE_WORLD_N] != x[GAUGE_WORLD_N]) refuse("a changed writing passage");
            r += GAUGE_WORDS;
            fprintf(log,"gauge choices=%.*s",(int)strcspn(line[row[i]],"\t"),line[row[i]]);
            for (size_t j = 0; j < x[GAUGE_WORLD_N]; j++, r += 2) fprintf(log," %zu/%zu",r[0],r[1]);
            fputc('\n',log);
        }
        while (k < n_kinds && (strcspn(line[first[k]], ":\t") != len || strncmp(line[first[k]], line[row[i]], len))) k++;
        if (k == n_kinds) first[n_kinds++] = row[i];
        for (size_t q = 0; q < GAUGE_WORDS; q++) by_kind[k][q] += x[q];
        by_kind[k][GAUGE_WORDS]++;
        if (p->carto && p->choices && x[GAUGE_WORLD_N]) {
            CartoSummary row_sum;
            memcpy(&row_sum, got + (i*ways+SAID)*fields + GAUGE_WORDS + ROW_BYTES * 2, sizeof row_sum);
            carto_merge(&kind_carto[k], &row_sum);
            carto_merge(&all_carto, &row_sum);
        }
    }
    for (size_t k = 0; k < n_kinds; k++) {
        const size_t *b = by_kind[k];
        fprintf(log, "gauge kind=%.*s rows=%zu her writes heard back millibits a letter=%zu of %zu", (int)strcspn(line[first[k]], ":\t"),
                line[first[k]], b[GAUGE_WORDS], b[GAUGE_HER_N] ? (b[GAUGE_HER] / b[GAUGE_HER_N] * 1000) >> HOLD_FRACTION : 0, b[GAUGE_HER_N]);
        if (b[GAUGE_WORLD_N]) fprintf(log, ", the world's own going-on=%zu of %zu", (b[GAUGE_WORLD] / b[GAUGE_WORLD_N] * 1000) >> HOLD_FRACTION, b[GAUGE_WORLD_N]);
        fprintf(log, ", zero-flow=%zu world-zero=%zu raster-octets=%zu\n", b[GAUGE_HER_ZERO], b[GAUGE_WORLD_ZERO], b[GAUGE_PIXELS]);
    }
    if (p->carto) {
        FILE *cf = fopen(p->carto, "w");
        if (!cf) refuse("a cartography report file");
        for (size_t k = 0; k < n_kinds; k++) {
            size_t len = strcspn(line[first[k]], ":\t");
            char kname[256];
            if (len >= sizeof kname) len = sizeof kname - 1;
            memcpy(kname, line[first[k]], len), kname[len] = 0;
            carto_write_tsv(&kind_carto[k], cf, kname);
        }
        carto_write_tsv(&all_carto, cf, "ALL");
        fclose(cf);
        free(kind_carto);
    }
    if (got) munmap(got, tasks * fields * sizeof(size_t) + 1);
    free(row), free(by_kind), free(first);
}

void panel_ask(Athena *a, const Panel *p, FILE *out, FILE *log) {
    Holarchy *h = &a->h;
    Rings *rings = &a->rings;
    Card *card = a->card;
    size_t pixel_first = a->made.first, pixel_kinds = a->made.kinds, asks = p->asks;
    FILE *pf = fopen(p->rows, "r");
    if (!pf) refuse("a panel to ask");
    holarchy_ask(h, true); /* the questions teach nothing */
    if (a->hearing) hearing_detach(a->hearing); /* no card pointers in a question's child */
    if (card) {
        holarchy_surfaces(h,a->crew,NULL);
        /* A fork can already read a processor stand-in. Moving its
         * tables into a newly owned stand-in would stage a second
         * complete image even when the addresses are all local. */
        if (!resident(a) && !card_stands_in(card)) rings_surface(rings,NULL);
    }
    size_t asked_from = now_ms();
    char (*line)[4096] = NULL;
    size_t n_rows = 0, rows_cap = 0, turn = rings_places(rings), side = 1, names[256], n_names = 0, n_shown = 0, line_n = turn + 3;
    for (char one[4096]; fgets(one, sizeof one, pf);) { /* the rows, each a label, a prompt and the world's own going on */
        char *tab1 = strchr(one, '\t'), *end = strchr(one, '\n');
        if (!tab1 || !strchr(tab1 + 1, '\t')) continue;
        if (end) *end = 0;
        line = room_for(line, &rows_cap, n_rows + 1, sizeof *line), memcpy(line[n_rows++], one, sizeof one);
    }
    fclose(pf);
    while (side * side < turn) side++;
    bool drawing = a->made.sight && asks && side * side == turn; /* each name a raster began after, asked for: the line begun with
                                                         * the name and the dark corner every raster has, the turn she says and the
                                                         * symbol after it. A name may begin other lines too (a digit begins a
                                                         * sum), so last of all what she says after the name alone, a pixel or
                                                         * not: last, for a lone pixel and then a new line is a turn cut short,
                                                         * and she counts those */
    for (size_t x = 0; drawing && x < 256 && x < rings->o_cap; x++)
        if (rings->o_began[x]) names[n_names++] = x;
    FILE *sf = drawing && p->shown[0] ? fopen(p->shown[0], "rb") : NULL, *sf2 = drawing && p->shown[1] ? fopen(p->shown[1], "rb") : NULL;
    unsigned char *shown = sf ? malloc((p->shown_n[0] + p->shown_n[1]) * line_n + 1) : NULL;
    size_t n_shown1 = 0;
    if (sf) n_shown = n_shown1 = fread(shown, 1, p->shown_n[0] * line_n, sf) == p->shown_n[0] * line_n ? p->shown_n[0] : 0, fclose(sf);
    if (sf2) {
        if (shown && fread(shown + n_shown1 * line_n, 1, p->shown_n[1] * line_n, sf2) == p->shown_n[1] * line_n) n_shown += p->shown_n[1];
        fclose(sf2);
    }
    panel_keep(a);
    Rows rows = {a, p, line};
    size_t each = sizeof(Answer);
    if (drawing && (turn > each - 2 * sizeof(size_t))) refuse("a drawing beyond the panel slot");
    Sight g = {a, names, shown, asks, turn, line_n, each, a->hearing};
    Questions qs = {&rows, &g, n_rows, n_names * asks}; /* the rows, the names asked for and the rasters shown, at once */
    size_t named, lit_one, as_asked = 0, lit = 0, began = 0, right = 0, a_name = 0;
    unsigned char *answers = asked_apart(a, p->forks, n_rows + n_names * asks + n_shown, n_rows, n_names, asks, each, ask_any, &qs);
    for (size_t i = 0; i < n_rows; i++)
        fputs((const char *)answers + i * each, out), h->asked_names += ((const Answer *)answers)[i].named;
    fflush(out);
    gauge(a, p, line, n_rows, answers, each, log);
    free(line);
    fprintf(log, "asked: nothing taught, units the questions named=%zu, the panel and the rasters asked in %zu ms\n", h->asked_names,
            now_ms() - asked_from);
    if (p->times) p->times[0] = now_ms() - asked_from;
    size_t sight_from = now_ms();
    if (drawing) {
        unsigned char *drawn = answers + n_rows * each;
        for (size_t i = 0; i < n_names * asks; i++)
            memcpy(&named, drawn + i * each + turn, sizeof named), memcpy(&lit_one, drawn + i * each + turn + sizeof named, sizeof lit_one),
                as_asked += named, lit += lit_one, drawn[i * each] = 0;
        FILE *o = p->drawn ? fopen(p->drawn, "wb") : NULL;
        if (o) {
            fprintf(o, "P5\n%zu %zu\n255\n", asks * side, n_names * side);
            for (size_t y = 0; y < n_names * side; y++)
                for (size_t x = 0; x < asks * side; x++) fputc(drawn[(y / side * asks + x / side) * each + y % side * side + x % side], o);
            fclose(o);
        }
        fprintf(log, "names=%zu asked=%zu of each: named as asked=%zu/%zu lit_permille=%zu\n", n_names, asks, as_asked, n_names * asks,
                n_names ? lit * 1000 / (n_names * asks * turn) : 0);
        if (p->judge) { /* and by the judge outside her */
            Judge jd = judge_of(p->judge, side, pixel_first, pixel_kinds);
            if (!jd.n) refuse("no judging examples");
            bool eligible[256] = {false};
            for (size_t i = 0; i < jd.n; i++) eligible[jd.name[i]] = true;
            size_t right_j = 0, tested = 0, empty = 0;
            for (size_t i = 0; i < n_names * asks; i++) {
                if (!eligible[names[i / asks]]) continue;
                tested++;
                memcpy(&lit_one, drawn + i*each + turn + sizeof named, sizeof lit_one);
                empty += !lit_one;
                right_j += judged(&jd, drawn + i * each, side) == names[i / asks];
            }
            fprintf(log, "names=%zu asked=%zu of each: judged as asked=%zu/%zu by the nearest of %zu named rasters\n", n_names, asks, right_j,
                    tested, jd.n);
            fprintf(log,"drawings in the judge's alphabet=%zu empty=%zu outside=%zu\n",tested,empty,n_names*asks-tested);
            free(jd.bits), free(jd.name);
        }
        for (size_t way = 0; way < (p->taught ? 1 + 1 : 1) && n_shown; way++) { /* asked, each apart (above); then taught, in turn, as she was
                                                              * before questions taught nothing */
            holarchy_ask(h, !way), right = a_name = 0;
            size_t right1 = 0, a_name1 = 0, figures_were = rings->n_figure;
            rings->unnamed = way; /* taught in turn, a shown raster has no name before it: it teaches the figure that scored it best
                                   * (where it founded a figure of the line end its own, 198 of them took 61 of 304 names) */
            if (way && card && !resident(a)) rings_surface(rings, card);
            size_t fig = 0, pair = 0, pot = 0, active = 0, total = 0, outside = 0;
            size_t gained = 0, lost = 0, common = 0;
            for (size_t q = 0, said; q < n_shown; q++) { /* a raster she never heard, with no name before it */
                if (!way) memcpy(&said, answers + (n_rows + n_names * asks + q) * each, sizeof said);
                else {
                    if (a->hearing) a->hearing->vote = (TurnVote){NONE,NONE,NONE,0,0};
                    holarchy_reset(h), athena_hear(a, '\n');
                    for (size_t i = 0; i < turn; i++) athena_hear(a, shown[q * line_n + 1 + i]);
                    said = athena_say(a);
                }
                if (a->hearing) {
                    TurnVote v = a->hearing->vote;
                    if (!way) memcpy(&v, answers + (n_rows + n_names * asks + q)*each + sizeof said, sizeof v);
                    size_t world = shown[q * line_n];
                    fig += v.figure == world, pair += v.pair == world, pot += v.potential == world;
                    gained += v.figure != world && v.pair == world;
                    lost += v.figure == world && v.pair != world;
                    common += v.figure == v.pair;
                    active += v.granted != 0, outside += v.unsupported > COMPARISON_UNIT/2, total++;
                    if (q + 1 == n_shown1 || q + 1 == n_shown) {
                        fprintf(log, "votes %s n=%zu figure=%zu pair=%zu potential=%zu granted=%zu outside=%zu agree=%zu pair-only=%zu figure-only=%zu\n",
                                way ? "taught" : "asked", total, fig, pair, pot, active, outside, common,gained,lost);
                        fig = pair = pot = active = total = outside = 0;
                        gained = lost = common = 0;
                    }
                }
                right += said == shown[q * line_n], a_name += said - pixel_first >= pixel_kinds;
                if (q + 1 == n_shown1) right1 = right, a_name1 = a_name;
            }
            if (n_shown > n_shown1) /* the second file's apart */
                fprintf(log, "names shown %s=%zu right=%zu said a name=%zu (%s)\nnames shown2 %s=%zu right=%zu said a name=%zu (%s)\n", way ? "taught" : "asked",
                        n_shown1, right1, a_name1, p->shown[0], way ? "taught" : "asked", n_shown - n_shown1, right - right1, a_name - a_name1, p->shown[1]);
            else fprintf(log, "names shown %s=%zu right=%zu said a name=%zu\n", way ? "taught" : "asked", n_shown, right, a_name);
            if (way) { /* the figures the taught pass founded: what each named (the symbol its turns began after most) */
                fprintf(log, "names shown taught: figures %zu before, %zu after; the new ones began after", figures_were, rings->n_figure);
                for (size_t f = figures_were; f < rings->n_figure && f < figures_were + 12; f++) {
                    const Named *b = &rings->figure[f].before;
                    size_t best = 0;
                    for (size_t i = 1; i < b->len; i++) best = b->n[i] > b->n[best] ? i : best;
                    fprintf(log, " %s%zu (%zu turns)", b->len && b->sym[best] == '\n' ? "line end " : "", b->len ? b->sym[best] : 0, rings->figure[f].held);
                }
                fputc('\n', log);
            }
        }
        holarchy_ask(h, true), rings->unnamed = false;
        if (card && !resident(a) && !card_stands_in(card)) rings_surface(rings, NULL);
        panel_keep(a); /* what the teaching left her with */
        unsigned char *after = asked_apart(a, p->forks, n_names * asks, 0, n_names, asks, sizeof(size_t), ask_began, &g);
        for (size_t i = 0, said; i < n_names * asks; i++) memcpy(&said, after + i * sizeof said, sizeof said), began += said - pixel_first < pixel_kinds;
        munmap(after,n_names*asks*sizeof(size_t)+1);
        fprintf(log, "names began a raster on the name alone=%zu/%zu\n", began, n_names * asks);
    }
    munmap(answers,(n_rows+n_names*asks+n_shown)*each+1);
    free(shown);
    if (p->times) p->times[1] = now_ms() - sight_from;
}
