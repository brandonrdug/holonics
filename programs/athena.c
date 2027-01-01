/* athena: an instance of Athena (src/athena) that persists in a directory, made once, taught from files in as many sittings as it
 * takes, asked and spoken with between them, stopped and resumed at will. She has no options: what she is made of is hers.
 *
 *   athena new    DIR                  she is made, having heard nothing (DIR/state)
 *   athena hear   DIR FILE ...         she hears each FILE in turn as her places on the card and learns, a segment at a time, her
 *                                      state written whole as each segment ends; heard again, a file goes on from the segment after
 *                                      its last
 *   athena next   DIR FILE ...         the one segment that comes next among the files, none once each is heard to its end (exit
 *                                      status 2): a chain of runs, each a segment
 *   athena ask    DIR PANEL [Q ...]    a panel's rows, each in a process forked from her, as `holarchy panel` prints them; nothing is
 *                                      learned (Q: shown=FILE:M, twice at most, judge=FILE, asks=N, gauge=KINDS, forks=K,
 *                                      drawn=FILE: her drawings as one picture, a name a row)
 *   athena say    DIR [PROMPT [N]]     she writes N symbols after the prompt (sixty-four); nothing is learned (the prompt and her
 *                                      write as she writes it: \k a pixel of kind k, \n a line's end). Omit the prompt to ask
 *                                      one independent question per line without loading her state again.
 *   athena talk   DIR                  a line in, heard at her place and learned; a line out; until the input ends
 *   athena status DIR                  what she has heard and her sizes
 *   athena check                       the persistence line: a small world heard in two halves by one Athena, and by another that
 *                                      read the first's state after the first half, gives the same state, octet for octet
 *
 * A segment is half as many octets as her places squared, extended to a nearby line end: the same segments
 * whether she is stopped or not, so a hearing stopped and resumed ends where one never stopped ends. Told to stop (SIGINT, SIGTERM)
 * she ends the segment she is in where it is near its end, and otherwise lets it go; her state is the last one written whole.
 *
 * Her ledger (DIR/heard.tsv, kept in her state and written beside it): a line a segment heard, the file's name, octets and SHA-256
 * (a name, kept whole), the segment and its octets and the moments; the seconds each took and when, beside it (DIR/times.tsv). A
 * panel is screened against it. A file whose last segment she has heard is heard again whole when she is given it again; one she
 * stopped in goes on where she stopped. */
#define _DEFAULT_SOURCE /* posix_fadvise and madvise: what she has read and written let go from the cache */
#include "panel.h"
#include "athena/geom_audit.h"

#include <stdatomic.h>

#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static Crew *crew;
static Card *card;
static atomic_bool stopping; /* told to stop */

static void stop(int sig) { (void)sig, atomic_store(&stopping, true); }

/* Dynamic hardware-derived Athena instance profile (zero hand-set places/VRAM/host-RAM dials). */
static Made hw_made(RuntimeCap *rc_out) {
    RuntimeCap rc = athena_runtime_cap(card, crew);
    if (rc_out) *rc_out = rc;
    return (Made){.levels = 2, .places = rc.places_opt, .kinds = 8, .first = 0, .sight = true, .bound = true};
}

static size_t now_ms(void) {
    struct timespec ts = {0};
    return clock_gettime(CLOCK_MONOTONIC, &ts), (size_t)ts.tv_sec * 1000u + (size_t)(ts.tv_nsec / 1000000L);
}

static char *path_in(const char *dir, const char *name) {
    size_t n = strlen(dir) + strlen(name) + 2;
    char *p = malloc(n);
    return snprintf(p, n, "%s/%s", dir, name), p;
}

/* She is made: on the card where one answers, else with the processor standing in for it. */
/* Her way along a hearing: the moment, her vertices, the card's free room and the cores' memory she holds now (K3: both flat once
 * her bound is reached). */
static size_t held_most_mb(void) { /* the most the cores have held */
    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    return (size_t)ru.ru_maxrss >> 10;
}

static size_t resident_mb(void) {
    size_t pages = 0, resident = 0;
    FILE *f = fopen("/proc/self/statm", "r");
    if (f && fscanf(f, "%zu %zu", &pages, &resident) != 2) resident = 0;
    if (f) fclose(f);
    return resident * (size_t)sysconf(_SC_PAGESIZE) >> 20;
}

static void along(const Athena *a, size_t moment, size_t most) {
    fprintf(stderr, "athena: moment %zu of %zu, vertices %zu and %zu, the card's room free %zu MB, the cores' memory %zu MB; laid MB:", moment, most,
            a->h.lv[0].m.n_v, a->h.n > 1 ? a->h.lv[1].m.n_v : 0, card_spare(card) >> 20, resident_mb());
    for (size_t k = 0; k < a->h.n; k++) { /* what each level holds on the card, by its growing arrays, and its places' room */
        const Laid *L = &a->h.lv[k].m.laid;
        fprintf(stderr, " level %zu", k);
        for (size_t i = 0; i < S_SPANS; i++) fprintf(stderr, " %zu", L->held[i] >> 20);
        fprintf(stderr, " places %zu lanes %zu widest %zu depth %zu", L->places, L->lanes, L->o.cap, a->h.lv[k].m.max_depth);
    }
    fputc('\n', stderr);
}

/* Her state's octets by organ, as it is written: the bound is read off them (K3). */
static void organ(const Athena *a, FILE *f, const char *name) {
    static size_t at;
    static const char *was;
    size_t here = (size_t)ftell(f);
    if (was) fprintf(stderr, " %s %zu MB (held %zu MB)", was, (here - at) >> 20, resident_mb());
    else fprintf(stderr, "athena: her state by organ (and the cores' memory held as each is written), from %zu MB:", resident_mb()), (void)a;
    if (!name) fputc('\n', stderr);
    at = here, was = name;
}

static void made(Athena *a, Made m) {
    athena_init(a, crew, card, m), athena_know(a, NULL, NULL);
    a->clock = now_ms, a->held_most = held_most_mb, a->stop = &stopping, a->stop_within = 60000, a->progress = along, a->organ = organ, a->log = stderr; /* a segment more than a minute from its end is let go */
}

static void read_state(Athena *a, const char *dir) {
    char *state = path_in(dir, "state");
    if (a->st.reading && card_stands_in(a->card)) a->rings.card_only = true;
    athena_load(a, state), free(state);
}

static void loaded(Athena *a, const char *dir) { made(a, hw_made(NULL)), read_state(a, dir); }

/* Her ledger written beside her state (the state holds it: it is the truth, the file a copy). */
static void ledger_out(const Athena *a, const char *dir) {
    char *p = path_in(dir,"heard.tsv"), *beside = path_in(dir,"heard.tsv.part");
    FILE *f = fopen(beside, "w");
    if (!f) refuse("the ledger's file");
    if (fputs("file\toctets\tsha256\tsegment\tfrom\tto\tmoments\n", f) == EOF ||
        (a->ledger_n && fwrite(a->ledger,1,a->ledger_n,f) != a->ledger_n) ||
        fflush(f) || fsync(fileno(f)) || fclose(f) || rename(beside,p))
        refuse("a ledger written whole");
    free(beside), free(p);
}

/* The seconds a segment took and when it ended, beside her ledger (DIR/times.tsv): the machine's, not hers, so not in her state. */
static void timed(const char *dir, const char *path, size_t segment, size_t ms) {
    char *p = path_in(dir, "times.tsv"), date[32];
    time_t now = time(NULL);
    struct tm tm;
    gmtime_r(&now, &tm), strftime(date, sizeof date, "%Y-%m-%dT%H:%M:%SZ", &tm);
    FILE *f = fopen(p, "a");
    if (f) fprintf(f, "%s\t%zu\t%zu\t%s\n", path, segment, ms / 1000, date), fclose(f);
    free(p);
}

static void saved(Athena *a, const char *dir) {
    char *state = path_in(dir, "state");
    athena_save(a, state), ledger_out(a, dir), free(state);
}

/* A file's SHA-256, by the system's own sha256sum (its name, kept whole: never read as a number or an order). */
static void sha256_of(int input, char out[65]) {
    int fd[2];
    if (pipe(fd)) refuse("a pipe");
    pid_t c = fork();
    if (c < 0) refuse("a checksum process");
    if (!c) {
        if (dup2(input,0) < 0 || dup2(fd[1],1) < 0) _exit(127);
        close(fd[0]), close(fd[1]);
        execlp("sha256sum", "sha256sum", (char *)NULL);
        _exit(127);
    }
    close(fd[1]);
    ssize_t got = read(fd[0], out, 64);
    close(fd[0]);
    int status = 0;
    waitpid(c, &status, 0);
    if (got != 64 || !WIFEXITED(status) || WEXITSTATUS(status)) refuse("a file's SHA-256");
    out[64] = 0;
}

/* Where her hearing of this file stands by her ledger: the octet its last segment ended at (into *from, nought: none heard), and
 * the next segment's number. */
static size_t heard_through(const Athena *a, const char *sha, size_t *from) {
    size_t next = 0;
    *from = 0;
    for (const char *l = a->ledger; l && l < a->ledger + a->ledger_n; l = strchr(l, '\n') + 1) {
        const char *t[6] = {strchr(l, '\t')};
        for (size_t i = 1; i < 6 && t[i - 1]; i++) t[i] = strchr(t[i - 1] + 1, '\t');
        if (t[5] && !strncmp(t[1] + 1, sha, 64)) next = strtoull(t[2] + 1, NULL, 10) + 1, *from = strtoull(t[4] + 1, NULL, 10);
        if (!strchr(l, '\n')) break;
    }
    return next;
}

static void run_new(const char *dir) {
    if (mkdir(dir, 0700) && errno != EEXIST) refuse("her directory");
    char *state = path_in(dir, "state");
    if (!access(state, F_OK)) fprintf(stderr, "athena: %s holds an Athena already\n", dir), exit(1);
    free(state);
    RuntimeCap rc = {0};
    Made m = hw_made(&rc);
    RuntimeCap whole = athena_whole_cap(card, crew); /* bound to the machine's whole size and not to what is free now */
    Athena a;
    made(&a, m), athena_bound(&a, whole.vertex_budget, whole.deep_most), saved(&a, dir);
    printf("athena: made in %s, having heard nothing (%s), elastic places %zu (%zu SMs x %zu), bound to %zu vertices, contexts %zu deep\n",
           dir, ATHENA_FORMAT, m.places, rc.sm_count, rc.warp_size, whole.vertex_budget, whole.deep_most);
    athena_free(&a);
}

/* Where a segment that would end at `at` ends: at the line's end after it where one comes within a place's share, else at `at`.
 * The books of f4 are 780 MB of one line, and a segment that waited for its end held a gigabyte: 64,019 moments, past a run's 30
 * minutes. */
static size_t segment_end(const Athena *a, const unsigned char *buf, size_t n, size_t at, size_t share) {
    if (!a || !at || at >= n) return at;
    bool use_learned = a->reg.settled || a->reg.any || a->line != 0;
    if (!use_learned) return at;
    size_t to = at;
    while (to < n && to - at < share) {
        size_t sym = (size_t)buf[to - 1];
        if ((a->line && sym == a->line) || athena_is_learned_rest(a, sym)) return to;
        to++;
    }
    size_t sym = to < n ? (size_t)buf[to - 1] : 0;
    return (to < n && !((a->line && sym == a->line) || athena_is_learned_rest(a, sym))) ? at : to;
}

/* FILE heard from where her ledger left it (a file heard whole, from its first again; one: none such, and only the next
 * segment), at most `most` segments; how many she heard. */
static size_t hear_file(Athena *a, const char *dir, const char *path, size_t most, bool again, size_t *since_save, bool save_end) {
    if (strpbrk(path,"\t\r\n")) refuse("a separator in a ledger path");
    FILE *f = fopen(path, "rb");
    if (!f) fprintf(stderr, "athena: cannot open %s\n", path), exit(1);
    struct stat file;
    if (fstat(fileno(f),&file) || !S_ISREG(file.st_mode) || file.st_size < 0) refuse("a file to hear");
    size_t n = (size_t)file.st_size;
    unsigned char *buf = n ? mmap(NULL, n, PROT_READ, MAP_PRIVATE, fileno(f), 0) : NULL;
    if (buf == MAP_FAILED) refuse("a file to hear");
    char sha[65];
    sha256_of(fileno(f), sha);
    (void)posix_fadvise(fileno(f), (off_t)0, (off_t)0, POSIX_FADV_DONTNEED); /* what the hash read let go from the cores' cache: a run's memory
                                                               * counts it, and in f4 a run passed its 20 GB holding 13 */
    RuntimeCap rc = athena_runtime_cap(card, crew);
    size_t P = a->made.places, each = rc.segment_bytes, from, k = heard_through(a, sha, &from);
    if (from >= n && !again) return (buf ? munmap(buf, n) : 0), fclose(f), 0;
    if (from >= n) from = 0, k = 0; /* a file heard whole is heard again from its first */
    size_t heard = 0;
    signal(SIGINT, stop), signal(SIGTERM, stop);
    for (; from < n && !atomic_load(&stopping) && heard < most; k++) {
        size_t to = n - from > each ? from + each : n;
        to = segment_end(a, buf, n, to, P);
        size_t seg_len = to - from;
        size_t next_acc = since_save ? *since_save + seg_len : each;
        bool will_save = (most == 1) || (next_acc >= each) || (to >= n && save_end);
        a->stay_laid = !will_save;
        size_t t0 = now_ms();
        size_t htod0 = 0, dtoh0 = 0, e_htod0 = 0, e_dtoh0 = 0;
        size_t bh0[CARD_IO_TAGS] = {0}, bd0[CARD_IO_TAGS] = {0};
        card_io_bytes(card, &htod0, &dtoh0);
        card_io_breakdown(card, bh0, bd0);
        card_io_bytes(a->eye, &e_htod0, &e_dtoh0);
        fprintf(stderr, "athena: before the segment the cores hold %zu MB\n", resident_mb());
        FiberPoolStats fstats = {0};
        athena_hear_stream(a, buf + from, seg_len, &fstats);
        fprintf(stderr, "athena: after it, her levels %s, %zu MB\n", a->stay_laid ? "kept on card" : "back from the card", resident_mb());
        if (a->dropped) fprintf(stderr, "athena: told to stop more than a minute from the segment's end: segment %zu let go\n", k), exit(0);
        if (will_save && !a->made.bare) athena_weigh(a); /* a sitting's end: what she has tried is weighed */
        size_t ms = now_ms() - t0;
        size_t room = strlen(path) + 256;
        a->ledger = resized(a->ledger,hold_sum(a->ledger_n,room,"a ledger"),1);
        int len = snprintf(a->ledger+a->ledger_n,room,"%s\t%zu\t%s\t%zu\t%zu\t%zu\t%zu\n",path,n,sha,k,from,to,a->moments);
        if (len < 0 || (size_t)len >= room) refuse("a ledger row");
        a->ledger_n += (size_t)len;
        size_t writing = now_ms();
        if (will_save) {
            saved(a, dir), timed(dir, path, k, ms);
            if (since_save) *since_save = 0;
        } else {
            timed(dir, path, k, ms);
            if (since_save) *since_save = next_acc;
        }
        heard++;
        fprintf(stderr,"athena: overlapping work in ms, places %zu (gpu %zu host %zu lay %zu, episodes %zu retires %zu peak_lanes %zu, skips %zu abs %zu adapt_pm %zu), figures %zu, waiting for counters %zu, then save %zu\n",
                a->places_ms, fstats.gpu_ms, fstats.host_ms, fstats.lay_ms, fstats.episodes, fstats.retired_lanes, fstats.peak_active,
                fstats.contour_skips, fstats.absence_breaks, fstats.adaptive_save_pm,
                a->rings_ms, a->counters_ms, will_save ? now_ms()-writing : 0);
        size_t page = (size_t)sysconf(_SC_PAGESIZE), lo = from - from % page; /* the segment's pages let go as heard */
        (void)madvise(buf + lo, to - lo, MADV_DONTNEED), (void)posix_fadvise(fileno(f), (off_t)lo, (off_t)(to - lo), POSIX_FADV_DONTNEED);
        struct rusage ru;
        getrusage(RUSAGE_SELF, &ru);
        size_t htod1 = 0, dtoh1 = 0, e_htod1 = 0, e_dtoh1 = 0;
        size_t bh1[CARD_IO_TAGS] = {0}, bd1[CARD_IO_TAGS] = {0};
        card_io_bytes(card, &htod1, &dtoh1);
        card_io_breakdown(card, bh1, bd1);
        card_io_bytes(a->eye, &e_htod1, &e_dtoh1);
        size_t seg_htod = (htod1 - htod0) + (e_htod1 - e_htod0);
        size_t seg_dtoh = (dtoh1 - dtoh0) + (e_dtoh1 - e_dtoh0);
        size_t b_tot[CARD_IO_TAGS];
        for (size_t bi = 0; bi < CARD_IO_TAGS; bi++) b_tot[bi] = (bh1[bi] - bh0[bi]) + (bd1[bi] - bd0[bi]);
        size_t eye_tot = (e_htod1 - e_htod0) + (e_dtoh1 - e_dtoh0);
        const CartoMobility *hm = &a->hear_mob;
        size_t hm_tot = hm->steps[0] + hm->steps[1] + hm->steps[2];
        fprintf(stderr, "athena: heard %s segment %zu (octets %zu to %zu of %zu) in %zu ms, %zu moments; state written; the card's room "
                        "free %zu MB, the cores' memory at most %zu MB; level 0 %zu vertices; cosets %zu (anchors %zu); steps %zu kept; "
                        "reg_laminar %zu/%zu; pcie htod=%zu MB dtoh=%zu MB (lay=%zu back=%zu lent=%zu tell=%zu step=%zu cmp=%zu oth=%zu eye=%zu); "
                        "mobility lam=%zu/%zu str=%zu/%zu fork=%zu/%zu\n", path, k, from, to, n, ms, a->moments,
                card_spare(card) >> 20, (size_t)ru.ru_maxrss >> 10, a->h.lv[0].m.n_v,
                a->h.cosets.n_cosets, a->h.cosets.n_anchors, a->st.n_kept,
                a->reg.laminar_fast, a->reg.laminar_total,
                seg_htod >> 20, seg_dtoh >> 20,
                b_tot[CARD_IO_LAY] >> 20, b_tot[CARD_IO_TAKE_BACK] >> 20, b_tot[CARD_IO_LENT] >> 20,
                b_tot[CARD_IO_TELL] >> 20, b_tot[CARD_IO_STEP] >> 20, b_tot[CARD_IO_COMPACT] >> 20,
                b_tot[CARD_IO_OTHER] >> 20, eye_tot >> 20,
                hm->steps[CARTO_LAMINAR], hm_tot, hm->steps[CARTO_STRUCTURAL], hm_tot, hm->steps[CARTO_COMMIT_FORK], hm_tot);
        from = to;
    }
    if (atomic_load(&stopping)) fprintf(stderr, "athena: told to stop; her state is the last written whole\n");
    if (buf) munmap(buf, n);
    fclose(f);
    return heard;
}

/* hear: every file to its end; next: the one segment that comes next among the files, none once all are heard (exit status 2),
 * so a chain of runs each hears one and none waits on another. */
static int run_hear(const char *dir, char **paths, int n, bool one) {
    static Athena a; /* hers, and the asides' */
    RuntimeCap rc = {0};
    made(&a, hw_made(&rc));
    a.rings.card_only = a.eye && a.rings.entry;
    read_state(&a,dir);
    /* Adapt budget/depth dynamically to live hardware if the checkpoint was trained on smaller or different hardware. */
    if (!a.budget || a.deep_most < rc.deep_most) athena_bound(&a, rc.vertex_budget, rc.deep_most);
    a.log = stderr;
    size_t heard = 0, since_save = 0;
    for (int i = 0; i < n && !atomic_load(&stopping) && (!one || !heard); i++)
        heard += hear_file(&a, dir, paths[i], one ? 1 : NONE, !one, &since_save, i + 1 == n);
    if (since_save && !a.dropped) {
        if (!a.made.bare) athena_weigh(&a);
        saved(&a, dir);
    }
    athena_free(&a);
    if (one && !heard) fprintf(stderr, "athena: every segment of the files heard\n");
    return one && !heard ? 1 + 1 : 0;
}

static void run_ask(const char *dir, const char *panel, int argc, char **argv) {
    static Athena a;
    Panel p = {.rows = panel, .gauged = "prose,world,fresh,dialogue,code,theory,science,logic,math,transcript,harness,acts,wiki,books",
               .asks = 16, .prices = true, .choices = true};
    bool no_lv2 = false, no_lv3 = false, no_basin = false, no_shape = false;
    bool no_phase = false, no_turn_damp = false, no_smith_j = false, unauthored = false;
    for (int i = 0; i < argc; i++)
        if (!strncmp(argv[i], "shown=", 6) && strrchr(argv[i], ':') && p.shown[0] && !p.shown[1])
            p.shown[1] = argv[i] + 6, p.shown_n[1] = strtoull(strrchr(argv[i], ':') + 1, NULL, 10), *strrchr(argv[i], ':') = 0;
        else if (!strncmp(argv[i], "shown=", 6) && strrchr(argv[i], ':') && !p.shown[0])
            p.shown[0] = argv[i] + 6, p.shown_n[0] = strtoull(strrchr(argv[i], ':') + 1, NULL, 10), *strrchr(argv[i], ':') = 0;
        else if (!strncmp(argv[i], "judge=", 6)) p.judge = argv[i] + 6;
        else if (!strncmp(argv[i], "asks=", 5)) p.asks = strtoull(argv[i] + 5, NULL, 10);
        else if (!strncmp(argv[i], "gauge=", 6)) p.gauged = argv[i] + 6;
        else if (!strncmp(argv[i], "forks=", 6)) p.forks = strtoull(argv[i] + 6, NULL, 10);
        else if (!strncmp(argv[i], "drawn=", 6)) p.drawn = argv[i] + 6;
        else if (!strncmp(argv[i], "carto=", 6)) p.carto = argv[i] + 6;
        else if (!strcmp(argv[i], "no-lv2")) no_lv2 = true;
        else if (!strcmp(argv[i], "no-lv3")) no_lv3 = true;
        else if (!strcmp(argv[i], "no-basin")) no_basin = true;
        else if (!strcmp(argv[i], "no-scope")) a.h.res.ablate_scope = true;
        else if (!strcmp(argv[i], "no-coset")) a.h.res.ablate_coset = true;
        else if (!strcmp(argv[i], "no-slots")) a.h.res.ablate_slots = true;
        else if (!strcmp(argv[i], "no-shape") || !strcmp(argv[i], "--ablate-shape")) no_shape = true;
        else if (!strcmp(argv[i], "no-phase")) no_phase = true;
        else if (!strcmp(argv[i], "no-turn-damp")) no_turn_damp = true;
        else if (!strcmp(argv[i], "no-smith-j")) no_smith_j = true;
        else if (!strcmp(argv[i], "unauthored")) unauthored = no_shape = true;
        else fprintf(stderr, "athena: a question not known: %s\n", argv[i]), exit(1);
    p.taught = p.shown[0] && !p.shown[1] && !p.judge;
    RuntimeCap rc = {0};
    made(&a, hw_made(&rc)), a.st.reading = !p.taught, read_state(&a, dir);
    a.h.res.ablate_lv2 = no_lv2, a.h.res.ablate_lv3 = no_lv3, a.h.res.ablate_basin = no_basin;
    a.h.res.ablate_phase = no_phase, a.h.res.ablate_turn_damp = no_turn_damp, a.h.res.ablate_smith_j = no_smith_j;
    a.shape.ablate_shape = no_shape, a.unauthored = unauthored;
    size_t held = resident_mb(), whole = rc.host_budget_mb;
    size_t child = held/8 > 1024 ? held/8 : 1024;
    size_t fit = held < whole ? (whole-held)/child : 0;
    if (!fit) fit = 1;
    if (!p.forks) p.forks = (size_t)sysconf(_SC_NPROCESSORS_ONLN);
    if (p.forks > fit) p.forks = fit;
    fprintf(stderr,"panel workers=%zu resident-mib=%zu active-readings=%zu\n",p.forks,held,a.st.n_kept);
    panel_ask(&a, &p, stdout, stderr);
    athena_free(&a);
}

static void said_beam(Athena *a, const char *prompt, size_t n, size_t k_beam, FILE *out) {
    holarchy_ask(&a->h, true), holarchy_reset(&a->h);
    for (const char *c = prompt; *c; c++) {
        size_t sy = (*c == '\\' && c[1] >= '0' && (size_t)(c[1] - '0') < a->made.kinds) ? (a->made.first + (size_t)(*++c - '0'))
                  : (*c == '\\' && c[1] == 'n') ? (c++, (size_t)'\n') : (unsigned char)*c;
        athena_hear(a, sy);
    }
    if (k_beam > 1) {
        unsigned char *buf = nought(n + 1, 1);
        AthenaReplyStats rs = {0};
        size_t got = athena_reply_beam(a, buf, n, k_beam, &rs);
        for (size_t i = 0; i < got; i++) {
            size_t y = buf[i];
            if (y - a->made.first < a->made.kinds) fprintf(out, "\\%zu", y - a->made.first);
            else if (y == '\n') fputs("\\n", out);
            else fputc((int)y, out);
        }
        free(buf);
    } else {
        for (size_t i = 0; i < n; i++) {
            size_t y = athena_say(a);
            if (y == NONE) break;
            if (y - a->made.first < a->made.kinds) fprintf(out, "\\%zu", y - a->made.first);
            else if (y == '\n') fputs("\\n", out);
            else fputc((int)y, out);
        }
    }
    holarchy_ask(&a->h, false);
}

static void said(Athena *a, const char *prompt, size_t n, FILE *out) { said_beam(a, prompt, n, 0, out); }

static void run_say(const char *dir, const char *prompt, size_t n, size_t k_beam,
                    bool no_lv2, bool no_lv3, bool no_basin, bool no_shape,
                    bool no_scope, bool no_coset, bool no_slots,
                    bool no_phase, bool no_turn_damp, bool no_smith_j, bool unauthored) {
    static Athena a;
    made(&a, hw_made(NULL)), a.st.reading = true, read_state(&a, dir);
    a.unauthored = unauthored;
    a.h.res.ablate_lv2 = no_lv2, a.h.res.ablate_lv3 = no_lv3, a.h.res.ablate_basin = no_basin;
    a.h.res.ablate_scope = no_scope, a.h.res.ablate_coset = no_coset, a.h.res.ablate_slots = no_slots;
    a.h.res.ablate_phase = no_phase, a.h.res.ablate_turn_damp = no_turn_damp, a.h.res.ablate_smith_j = no_smith_j;
    a.shape.ablate_shape = no_shape;
    if (prompt) said_beam(&a, prompt, n, k_beam, stdout), putchar('\n');
    else {
        char *line = NULL;
        size_t cap = 0;
        panel_keep(&a);
        while (getline(&line,&cap,stdin) >= 0) {
            line[strcspn(line,"\r\n")] = 0;
            panel_rewind(&a), said_beam(&a, line, n, k_beam, stdout), putchar('\n'), fflush(stdout);
        }
        if (ferror(stdin)) refuse("a prompt");
        free(line);
    }
    athena_free(&a);
}

typedef struct { const unsigned char *const *wants; const size_t *wlens; const unsigned char *const *prompts; const size_t *plens; size_t n; } PlayTsvJudge;

static bool play_tsv_world(const void *ctx, const unsigned char *pr, size_t pl,
                           const unsigned char *draft, size_t dl,
                           unsigned char *world_out, size_t world_cap,
                           size_t *world_len, bool *closed_out) {
    const PlayTsvJudge *j = ctx;
    if (world_len) *world_len = 0;
    if (closed_out) *closed_out = false;
    for (size_t i = 0; i < j->n; i++) {
        if (pl == j->plens[i] && !memcmp(pr, j->prompts[i], pl)) {
            if (dl >= j->wlens[i] && !memcmp(draft, j->wants[i], j->wlens[i])) {
                if (closed_out) *closed_out = true;
                return true;
            }
            size_t copy_n = j->wlens[i] < world_cap ? j->wlens[i] : world_cap;
            if (world_out && copy_n) memcpy(world_out, j->wants[i], copy_n);
            if (world_len) *world_len = copy_n;
            return false;
        }
    }
    return false;
}

static unsigned char *unescape_tsv(const char *s, size_t *out_len) {
    unsigned char *out = malloc(strlen(s) + 1);
    size_t n = 0;
    for (const char *c = s; *c; c++)
        out[n++] = (*c == '\\' && c[1] == 'n') ? (c++, '\n') : (*c == '\\' && c[1] == 't') ? (c++, '\t') : (*c == '\\' && c[1] == '\\') ? (c++, '\\') : (unsigned char)*c;
    return out[n] = 0, *out_len = n, out;
}

/* Deterministic exact-integer expression execution world (v7.4: zero RNG, zero lookup table).
 * Evaluates infix `a + b =`, `a - b =`, `a * b =`, `(a op b) % m =`, or functional `add/sub/mul/mod(a,b)` prompts. */
static bool eval_parse_uint(const char *s, size_t n, size_t *pos, size_t *val) {
    while (*pos < n && (s[*pos] == ' ' || s[*pos] == '\t')) (*pos)++;
    if (*pos >= n || s[*pos] < '0' || s[*pos] > '9') return false;
    size_t v = 0;
    while (*pos < n && s[*pos] >= '0' && s[*pos] <= '9') v = v * 10 + (size_t)(s[(*pos)++] - '0');
    *val = v;
    return true;
}
static bool eval_exec_prompt(const unsigned char *pr, size_t pl, size_t *res_out) {
    const char *s = (const char *)pr;
    size_t p = 0, a = 0, b = 0, m = 0;
    while (p < pl && (s[p] == ' ' || s[p] == '\t')) p++;
    if (p < pl && s[p] == '(') {
        p++;
        if (!eval_parse_uint(s, pl, &p, &a)) return false;
        while (p < pl && s[p] == ' ') p++;
        if (p >= pl) return false;
        char op = s[p++];
        if (!eval_parse_uint(s, pl, &p, &b)) return false;
        while (p < pl && (s[p] == ' ' || s[p] == ')')) p++;
        size_t r = op == '+' ? a + b : op == '-' ? (a >= b ? a - b : 0) : op == '*' ? a * b : 0;
        if (op != '+' && op != '-' && op != '*') return false;
        if (p < pl && s[p] == '%') {
            p++;
            if (!eval_parse_uint(s, pl, &p, &m) || !m) return false;
            r %= m;
        }
        *res_out = r;
        return true;
    }
    if (p < pl && s[p] >= '0' && s[p] <= '9') {
        if (!eval_parse_uint(s, pl, &p, &a)) return false;
        while (p < pl && s[p] == ' ') p++;
        if (p >= pl) return false;
        char op = s[p++];
        if (!eval_parse_uint(s, pl, &p, &b)) return false;
        if (op == '+') *res_out = a + b;
        else if (op == '-') *res_out = a >= b ? a - b : 0;
        else if (op == '*') *res_out = a * b;
        else if (op == '%' && b) *res_out = a % b;
        else return false;
        return true;
    }
    /* Functional form: add*(a,b) / sub*(a,b) / mul*(a,b) / mod*(a,b) */
    const char *lp = memchr(s + p, '(', pl - p);
    if (!lp) return false;
    size_t fn_len = (size_t)(lp - (s + p));
    char kind = 0;
    if (fn_len >= 3 && !memcmp(s + p, "add", 3)) kind = '+';
    else if (fn_len >= 3 && !memcmp(s + p, "sub", 3)) kind = '-';
    else if (fn_len >= 3 && !memcmp(s + p, "mul", 3)) kind = '*';
    else if (fn_len >= 3 && !memcmp(s + p, "mod", 3)) kind = '%';
    if (!kind) return false;
    p = (size_t)(lp - s) + 1;
    if (!eval_parse_uint(s, pl, &p, &a)) return false;
    while (p < pl && (s[p] == ' ' || s[p] == ',')) p++;
    if (!eval_parse_uint(s, pl, &p, &b)) return false;
    if (kind == '+') *res_out = a + b;
    else if (kind == '-') *res_out = a >= b ? a - b : 0;
    else if (kind == '*') *res_out = a * b;
    else if (kind == '%' && b) *res_out = a % b;
    else return false;
    return true;
}
static bool play_eval_world(const void *ctx, const unsigned char *pr, size_t pl,
                            const unsigned char *draft, size_t dl,
                            unsigned char *world_out, size_t world_cap,
                            size_t *world_len, bool *closed_out) {
    (void)ctx;
    if (world_len) *world_len = 0;
    if (closed_out) *closed_out = false;
    size_t res = 0;
    if (!eval_exec_prompt(pr, pl, &res)) return false;
    char exp[64];
    int n = snprintf(exp, sizeof exp, "%zu", res);
    if (n <= 0) return false;
    size_t el = (size_t)n;
    if (dl >= el && !memcmp(draft, exp, el) && (dl == el || draft[el] == '\n' || draft[el] == ' ' || draft[el] == '\r')) {
        if (closed_out) *closed_out = true;
        return true;
    }
    size_t copy_n = el < world_cap ? el : world_cap;
    if (world_out && copy_n) memcpy(world_out, exp, copy_n);
    if (world_len) *world_len = copy_n;
    return false;
}

static void run_play(const char *dir, const char *tsv_path, size_t k_cand, size_t max_reply, bool answered, bool eval_mode) {
    static Athena a;
    loaded(&a, dir);
    FILE *f = fopen(tsv_path, "rb");
    if (!f) fprintf(stderr, "athena: cannot open %s\n", tsv_path), exit(1);
    unsigned char **prs = NULL, **wts = NULL;
    size_t *pls = NULL, *wls = NULL, np = 0, cap = 0;
    char *line = NULL;
    size_t lcap = 0;
    while (getline(&line, &lcap, f) >= 0) {
        line[strcspn(line, "\r\n")] = 0;
        if (!line[0]) continue;
        char *tab = strchr(line, '\t');
        if (!eval_mode && (!tab || tab == line || !tab[1])) continue;
        if (tab) *tab = 0;
        if (np >= cap) {
            cap = cap ? cap * 2 : 16;
            prs = resized(prs, cap, sizeof *prs), wts = resized(wts, cap, sizeof *wts);
            pls = resized(pls, cap, sizeof *pls), wls = resized(wls, cap, sizeof *wls);
        }
        prs[np] = unescape_tsv(line, &pls[np]);
        wts[np] = (!eval_mode && tab) ? unescape_tsv(tab + 1, &wls[np]) : NULL;
        if (!wts[np]) wls[np] = 0;
        np++;
    }
    fclose(f), free(line);
    PlayTsvJudge j = {(const unsigned char *const *)wts, wls, (const unsigned char *const *)prs, pls, np};
    (void)answered;
    AthenaAnsweredStats as = {0};
    athena_play_answered(&a, (const unsigned char *const *)prs, pls, np, k_cand, max_reply, true,
                         eval_mode ? play_eval_world : play_tsv_world, eval_mode ? NULL : (const void *)&j, &as);
    printf("athena play %s: prompts=%zu drafts=%zu closed=%zu updated=%zu committed=%zu gamma0=%zu delta_lnz_q16=%zu verified=%zu\n",
           eval_mode ? "eval" : "answered",
           as.prompts, as.drafts, as.closed_exact, as.answered_updates, as.committed_syms, as.gamma_zero_halts, as.delta_lnz_q16, a.n_verified);
    if (as.committed_syms || as.answered_updates || as.closed_exact) saved(&a, dir);
    for (size_t i = 0; i < np; i++) free(prs[i]), free(wts[i]);
    free(prs), free(wts), free(pls), free(wls), athena_free(&a);
}

static unsigned char *file_of(const char *path, size_t *n);
static void run_nll(const char *dir, const char *path, bool no_shape) {
    static Athena a;
    made(&a, hw_made(NULL)), a.st.reading = true, read_state(&a, dir);
    a.shape.ablate_shape = no_shape;
    size_t len = 0;
    unsigned char *buf = file_of(path, &len);
    holarchy_ask(&a.h, true), holarchy_reset(&a.h);
    size_t w_lg = hold_lg(a.h.lv[0].m.wave), one = (size_t)1 << HOLD_FRACTION;
    unsigned __int128 bits = 0;
    size_t unseen = 0;
    for (size_t i = 0; i < len; i++) {
        Choice c = {.symbol = (size_t)buf[i]};
        holarchy_clamp(&a.h, &c);
        if (c.arc) bits += w_lg > hold_lg(c.arc) ? (unsigned __int128)(w_lg - hold_lg(c.arc)) : 0;
        else bits += (unsigned __int128)(w_lg + one), unseen++;
    }
    holarchy_ask(&a.h, false);
    size_t bpb_q16 = len ? (size_t)(bits / len) : 0;
    printf("athena nll: bytes=%zu bpb=%.4f bpb_q16=%zu unseen=%zu no_shape=%d\n",
           len, (double)bpb_q16 / (double)one, bpb_q16, unseen, no_shape ? 1 : 0);
    free(buf), athena_free(&a);
}

/* Persistent multi-turn talk (v7.4): keeps PinStack, ScopeTable, RelFrame, and Resonance live across turns
 * under open-working inference (asking=true -> zero unverified weight mutation; blank line resets episode),
 * committing durably only when explicitly requested via `commit` mode or `:commit`. */
static void run_talk(const char *dir, bool durable_commit) {
    static Athena a;
    loaded(&a, dir);
    signal(SIGINT, stop), signal(SIGTERM, stop);
    size_t lines = 0, committed_turns = 0;
    char *line = NULL;
    size_t cap = 0;
    holarchy_ask(&a.h, true);
    holarchy_reset(&a.h);
    while (!atomic_load(&stopping) && getline(&line, &cap, stdin) >= 0) {
        line[strcspn(line, "\r\n")] = 0;
        if (!line[0]) {
            holarchy_reset(&a.h);
            continue;
        }
        bool commit_this = durable_commit;
        const char *text = line;
        if (!strncmp(line, ":commit ", 8)) commit_this = true, text = line + 8;
        lines++;
        if (commit_this) {
            holarchy_ask(&a.h, false);
            for (const char *c = text; *c; c++) athena_hear(&a, (unsigned char)*c);
            if (a.line) athena_hear(&a, a.line);
            holarchy_close(&a.h);
            committed_turns++;
            holarchy_ask(&a.h, true);
        } else {
            for (const char *c = text; *c; c++) athena_hear(&a, (unsigned char)*c);
        }
        size_t deep = hold_places(a.h.lv[0].m.steps + 1);
        size_t lim = hold_product(deep, deep, "talk limit");
        if (lim < (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1)) lim = (size_t)1 << (1 + 1 + 1 + 1 + 1 + 1);
        unsigned char *reply = nought(lim + 1, sizeof *reply);
        AthenaReplyStats rs = {0};
        size_t got = athena_reply_beam(&a, reply, lim, 4, &rs);
        for (size_t i = 0; i < got; i++) putchar((int)reply[i]);
        if (!got || reply[got - 1] != '\n') {
            putchar('\n');
            if (a.line) athena_hear(&a, a.line);
        }
        fflush(stdout);
        free(reply);
    }
    holarchy_ask(&a.h, false);
    free(line);
    if (!lines || !committed_turns) { athena_free(&a); return; }
    char entry[256];
    int len = snprintf(entry, sizeof entry, "talk\t%zu\t-\t-\t-\t-\t-\n", committed_turns);
    a.ledger = resized(a.ledger, a.ledger_n + (size_t)len + 1, 1), memcpy(a.ledger + a.ledger_n, entry, (size_t)len + 1), a.ledger_n += (size_t)len;
    saved(&a, dir);
    athena_free(&a);
}

static void symbol_out(size_t x) { /* a symbol as she writes it: a line's end \n, a space, a control or high octet #k */
    if (x == '\n') printf("\\n");
    else if (x == ' ') printf("space");
    else if (x < ' ' || x > '~') printf("#%zu", x);
    else printf("%c", (int)x);
}

static void run_status(const char *dir) {
    static Athena a;
    made(&a, hw_made(NULL)), a.st.reading = true, a.rings.card_only = true, read_state(&a, dir);
    size_t segments = 0, octets = 0;
    for (const char *l = a.ledger; l && *l; l = strchr(l, '\n') ? strchr(l, '\n') + 1 : "") {
        const char *f = l;
        for (size_t t = 0; t < 4 && f; t++) f = strchr(f, '\t') ? strchr(f, '\t') + 1 : NULL;
        size_t from = f ? strtoull(f, NULL, 10) : 0, to = f && strchr(f, '\t') ? strtoull(strchr(f, '\t') + 1, NULL, 10) : 0;
        if (strncmp(l, "talk\t", 5)) segments++, octets += to - from;
    }
    printf("athena %s: %s, made with %zu levels, %zu places, %zu kinds of a pixel from %zu\n", dir,
           a.loaded_format ? a.loaded_format : ATHENA_FORMAT, a.made.levels, a.made.places, a.made.kinds, a.made.first);
    printf("heard: %zu segments, %zu octets (DIR/heard.tsv)\n", segments, octets);
    for (size_t k = 0; k < a.h.n; k++) {
        size_t px_sen = 0, px_bin = 0;
        if (!k && a.made.sight) {
            bool has_sen = a.organs.codec_bytes[CODEC_SENSORY] > 0;
            bool only_bin = !has_sen && a.organs.codec_bytes[CODEC_BINARY] > 0;
            for (size_t p = 0; (has_sen || only_bin) && p < a.h.lv[0].m.n_ports; p++) {
                if (a.h.lv[0].m.port_sym[p] - a.made.first < a.made.kinds) {
                    if (only_bin) px_bin++;
                    else px_sen++;
                }
            }
        }
        printf("level %zu: %zu vertices, %zu ports, %zu units%s", k, a.h.lv[k].m.n_v, a.h.lv[k].m.n_ports, a.h.lv[k].n_units, (!k && a.made.sight) ? "" : "\n");
        if (!k && a.made.sight) {
            if (px_bin) printf(", %zu pixel_ports (%zu bin_low)\n", px_sen, px_bin);
            else printf(", %zu pixel_ports\n", px_sen);
        }
    }
    printf("rings: %zu figures (%zu MB of cells), %zu rings and %zu above, the turn %zu places\n", a.rings.n_figure, rings_figures_octets(&a.rings) >> 20,
           a.rings.n_ring, a.rings.n_above, rings_places(&a.rings));
    printf("counters: %zu letters; steps: %zu tries kept of %zu; binder: %zu units heard whole, settled %d\n", a.cs.n_letters, a.st.n_kept,
           a.st.n_tries, holarchy_registers_units(&a.reg), a.reg.settled);
    if (a.h.res.enabled) {
        resonance_ensure(&a.h);
        printf("resonance: enabled sheets=%zu eps=1/%zu quot_ports=%zu live_eps=%zu idle_unit=%zu\n",
               a.h.res.n_sheets, a.h.res.eps_den, a.h.coset_m.n_ports,
               a.h.res.live_trained_eps, a.h.res.idle_unit == NONE ? 0 : a.h.res.idle_unit);
    }
    if (a.hearing) {
        const Hearing *h = a.hearing;
        printf("turns: %zu compared, %zu names, %zu blind checks\n",h->fit.heard,h->fit.n,h->tested);
        for (size_t k = 0; k < h->groups; k++) {
            Evidence f = h->audition[k].missing, g = h->audition[k].supported;
            Evidence e = k<h->room ? h->by[k] : (Evidence){0};
            if (f.trials) printf("levels %zu: coverage %zu of %zu; comparison only %zu, figure only %zu; including support %zu against %zu\n",
                                 k,f.losses,f.trials,e.wins,e.losses,g.wins,g.losses);
        }
    }
    if (a.membrane.chart.levels)
        printf("membrane: chart %zux%zu, %zu protos, %zu words (%zu lex), %zu episodes, %zu seq vertices\n",
               a.membrane.chart.times, a.membrane.chart.channels, a.membrane.n_protos,
               a.membrane.n_words, a.membrane.lex_n, a.membrane.episodes, a.membrane.seq.n_v);
    if (a.h.cosets.n_cosets) {
        const CosetObs *co = &a.h.cosets.obs;
        printf("cosets: %zu leaves, %zu anchors, %zu strata, %zu units mapped, surplus %zu (Q16 bits) purity_pm=%zu coll=%zu metamers=%zu i3_syn=%zu repulse=%zu mknn_pm=%zu cknna_pm=%zu roles=%zu\n",
               a.h.cosets.n_cosets, a.h.cosets.n_anchors, a.h.cosets.n_strata, a.h.cosets.n_units, a.h.cosets.surplus_q16,
               (co->purity_q16 * 1000u) >> HOLD_FRACTION, co->collision_cnt, co->metamer_witnesses,
               co->synergy_i3_cnt, co->repulse_bits_cnt, (co->mknn_q16 * 1000u) >> HOLD_FRACTION,
               (co->cknna_q16 * 1000u) >> HOLD_FRACTION, co->role_buckets);
    }
    {
        const RelFrame *rf = &a.h.res.frame;
        printf("relframe: slots=%zu edges=%zu born=%zu q=%zu hits=%zu disambig=%zu asym=%zu exports=%zu\n",
               rf->n_slots, rf->n_edges, rf->obs_edges_born, rf->obs_role_queries,
               rf->obs_role_hits, rf->obs_role_disambig, rf->obs_chiral_asym, rf->obs_scope_exports);
        const ScopeTable *st = &a.h.scope_tab;
        printf("scope: portals=%zu closes=%zu promoted=%zu retired=%zu mp_viol=%zu defect_mb=%zu splits=%zu backoffs=%zu\n",
               st->n_portals, st->obs_closes, st->obs_exports_promoted, st->obs_slots_retired,
               st->obs_mp_violations, (st->obs_defect_sum_q16 * 1000u) >> HOLD_FRACTION,
               st->obs_refine_splits, st->obs_backoffs);
        const QuotStats *qs = &a.h.quot_stats;
        bool qp2 = a.h.n > 2 && a.h.lv[2].quotient_ports;
        printf("quot: l2_qports=%d vocab=%zu tokens=%zu comp_x_q16=%zu hapax_pm=%zu depth2_pm=%zu tpow12_pm=%zu ablate_hit=%zu\n",
               qp2 ? 1 : 0, qs->q_l2_vocab, qs->q_l2_tokens, qs->q_l2_comp_ratio_q16,
               qs->q_l2_hapax_pm, qs->q_l2_depth2_pm, qs->q_l1_l2_tpow_pm, qs->q_l2_ablate_hit);
        const FiberedResonance *rs = &a.h.res;
        size_t mh = 0, md = 0;
        for (size_t mi = 0; mi < MILL_PAIRS; mi++) {
            if (rs->millman[mi].heat_q16 > mh) mh = rs->millman[mi].heat_q16;
            md += rs->millman[mi].deposits;
        }
        printf("phase: pos_q16=%zu neg_q16=%zu cancel=%zu poison=%zu gamma_q16=%zu mm_heat_q16=%zu mm_dep=%zu\n",
               rs->interf_pos_q16, rs->interf_neg_q16, rs->cancel_ports, rs->poison_events,
               rs->gamma_turn_q16, mh, md);
        const SmithState *sm = pin_stack_smith(&a.live_pins);
        const SolenoidLift *lf = pin_stack_lift(&a.live_pins);
        printf("smith: steps=%zu tpow_pm=%zu halt_dist_q16=%zu skew_red=%zu face_ret=%zu lift_ret=%zu\n",
               sm ? sm->steps : 0, sm ? ((sm->cur.tpow_q16 * 1000u) >> HOLD_FRACTION) : 0,
               sm ? sm->halt_dist_q16 : 0, lf ? lf->skew_redirects : 0,
               lf ? lf->face_returns : 0, lf ? lf->lift_returns : 0);
    }
    const ShapeTelemetry *st = &a.shape.tel;
    size_t id_match_pm = (st->shape_id_match_q16 * 1000u) >> HOLD_FRACTION;
    printf("shape: codecs=%zu canon=%zu merged=%zu/%zu id_match_pm=%zu sq_def_q16=%zu smith_gcd=%zu wiggles=%zu cut_open=%zu/%zu hits=%zu/%zu\n",
           st->n_codecs_bound, st->n_canon_laws, st->n_merged_pairs, st->n_equiv_probes,
           id_match_pm, st->sq_defect_q16, st->smith_minor_gcd, st->wiggles_separated,
           st->cut_open_hit, st->cut_open_try, a.shape.hits, a.shape.tries);
    printf("entrances: %zu distinctions, peak %zu\n", a.entrances.rate.address.n_nodes, a.entrances.peak);
    printf("organs: codec sym=%zu sen=%zu bin=%zu rings_frames=%zu counters_syms=%zu binder_cuts=%zu steps=%zu shape=%zu l2=%zu l3=%zu\n",
           a.organs.codec_bytes[CODEC_SYMBOLIC], a.organs.codec_bytes[CODEC_SENSORY], a.organs.codec_bytes[CODEC_BINARY],
           a.organs.rings_frames, a.organs.counters_syms, a.organs.binder_cuts,
           a.organs.steps_seen, a.organs.shape_seen, a.organs.l2_closed, a.organs.l3_closed);
    printf("planes: cells=%zu w_star=%zu delta=%zu arch_q16=%zu padic_q16=%zu i3_q16=%zu dh_q16=%zu deg_q16=%zu otp_refused=%zu\n",
           a.planes.n_cells, a.planes.w_star, a.planes.delta_star, a.planes.arch_q16,
           a.planes.padic_q16, a.planes.i3_q16, a.planes.dh_q16, a.planes.deg_q16, a.planes.otp_refused);
    printf("binder: its separators (* a rest):");
    for (size_t x = 0; a.reg.sep && x < a.reg.kinds; x++)
        if (a.reg.sep[x]) printf(" "), symbol_out(x), printf("%s", a.reg.rest && a.reg.rest[x] ? "*" : "");
    printf("; agreed by its last two cuts, where level 0 cuts:");
    for (size_t x = 0; a.reg.agreed && x < a.reg.kinds; x++)
        if (a.reg.agreed[x]) printf(" "), symbol_out(x);
    printf("\n");
    size_t rows = 0, terms = 0, wrongs = 0, wrong_syms = 0, seen = 0, seen_syms = 0, labels = 0, passages = 0, passage_syms = 0, live = 0;
    for (size_t i = 0; i < a.st.n_tries; i++) {
        const Try *t = &a.st.tries[i];
        live += !t->dead, rows += t->n_rows, labels += t->n_labels, wrongs += t->n_wrongs, seen += t->n_seen;
        for (size_t r = 0; r < t->n_rows; r++) terms += t->row[r].n;
        for (size_t w = 0; w < t->n_wrongs; w++) wrong_syms += t->wrongs[w].n;
        for (size_t w = 0; w < t->n_seen; w++) seen_syms += t->seen[w].n;
    }
    size_t dead_pairs = 0;
    for (size_t k = 0; k < a.st.n_pair; k++) dead_pairs += a.st.pair[k].dead;
    printf("steps: %zu pairs, %zu given up; kept tries:", a.st.n_pair, dead_pairs);
    for (size_t k = 0; k < a.st.n_kept; k++) {
        const Try *t = &a.st.tries[a.st.kept[k]];
        printf(" (%zu %zu mark %zu read %zu foretold %zu)", t->rest, t->reveal, t->mark, t->read, t->foretold);
    }
    printf("\nsteps: the pairs of the line's end (rest, reveal: live or given up, passages, tries):");
    for (size_t k = 0; k < a.st.n_pair; k++)
        if (a.st.pair[k].rest == '\n' && a.st.pair[k].reveal > ' ' && a.st.pair[k].reveal < 0x7f)
            printf(" '%c' %s %zu %zu", (int)a.st.pair[k].reveal, a.st.pair[k].dead ? "up" : "live", a.st.pair[k].n_passages, a.st.pair[k].n_tries);
    printf("\n");
    for (size_t k = 0; k < a.st.n_pair; k++) {
        passages += a.st.pair[k].n_passages;
        for (size_t i = 0; i < a.st.pair[k].n_passages; i++) passage_syms += a.st.pair[k].passage[i].n;
    }
    size_t cleans = 0, sinces = 0, rings = 0, lines = 0, undos = 0, named = 0;
    for (size_t k = 0; k < a.st.n_place; k++) {
        const Course *c = &a.st.place[k];
        cleans += c->n_clean, sinces += c->n_since, rings += c->heard_cap, lines += c->n_line, undos += c->n_undo, named += c->n_named;
    }
    printf("steps: %zu tries (%zu live), rows %zu, terms %zu, labels %zu, wrong stretches %zu of %zu symbols, seen %zu of %zu; %zu pairs, "
           "%zu passages of %zu symbols; places %zu: clean runs %zu, kinds %zu, rings %zu, lines %zu, undone %zu, named %zu\n",
           a.st.n_tries, live, rows, terms, labels, wrongs, wrong_syms, seen, seen_syms, a.st.n_pair, passages, passage_syms, a.st.n_place,
           cleans, sinces, rings, lines, undos, named);
    for (size_t k = 0; k < a.h.n; k++) {
        const Level *L = &a.h.lv[k];
        printf("level %zu: edges %zu, runs %zu nodes and %zu children (%zu let go), units %zu (gone %zu, waiting %zu), places %zu\n", k,
               L->m.n_edges, L->runs.n_nodes, L->runs.n_kid, L->runs.n_gone, L->n_units, L->n_unit_gone, L->n_unit_wait, L->n_places);
    }
    size_t lendings = a.h.n_lending, lent_nodes = 0, lent_kids = 0, held_units = a.h.hold.n_seq;
    for (size_t i = 0; i < a.h.n_lending; i++) lent_nodes += a.h.lending[i].runs.n_nodes, lent_kids += a.h.lending[i].runs.n_kid;
    for (size_t p = 0; p < a.h.n_places; p++)
        for (size_t i = 0; i < a.h.places[p].n_lending; i++) lendings++, lent_nodes += a.h.places[p].lending[i].runs.n_nodes, lent_kids += a.h.places[p].lending[i].runs.n_kid;
    for (size_t p = 0; p < a.h.hold.n_place; p++) held_units += a.h.hold.place[p].n;
    printf("lendings %zu: runs %zu nodes, %zu children; hold: %zu classes, %zu units kept at %zu places, flat %zu; counted %zu\n", lendings,
           lent_nodes, lent_kids, a.h.hold.n_cls, held_units, a.h.hold.n_place, a.h.hold.n_flat, a.h.counted_cap);
    athena_free(&a);
}

/* ---- the persistence line (athena check) -------------------------------------------------------------------------------- */

enum { SIDE = 8, LINES = 480 };

static size_t ones(size_t n) {
    size_t k = 0;
    for (; n; n >>= 1) k += n & 1;
    return k;
}

/* A small world of her kinds: a sentence, a sum, a bracketed phrase and a named square a line each, over and over. A square is SIDE
 * by SIDE pixels lit or not (octets 1 and 0), one of three figures (a box, a bar, a slope) by the ones among a count's places, named
 * by a capital before it. */
static unsigned char *world(size_t lines, size_t *n) {
    const char *subject[4] = {"the cat", "the dog", "a bird", "my aunt"}, *verb[4] = {"saw", "fed", "met", "heard"};
    const char *object[4] = {"the fox", "a cow", "her son", "the king"};
    size_t cap = lines * 256;
    unsigned char *out = malloc(cap);
    *n = 0;
    for (size_t s = 0; s < lines; s++) {
        size_t j = s * 37 % 64, a = s * 7 % 50, b = s * 13 % 50;
        *n += (size_t)snprintf((char *)out + *n, cap - *n, "%s %s %s.\n%zu+%zu=%zu\n(%s (%s) %s)\n", subject[j % 4], verb[j / 4 % 4], object[j / 16 % 4],
                               a, b, a + b, verb[s % 4], object[s / 4 % 4], subject[s / 16 % 4]);
        size_t figure = ones(s) % 3, aside = ones(3 * s + 1) % 2;
        out[(*n)++] = (unsigned char)"BRS"[figure];
        for (size_t r = 0; r < SIDE; r++)
            for (size_t c = 0; c < SIDE; c++) {
                bool in = r >= 1 && r <= 6, lit;
                if (figure == 0) lit = in && c >= 1 && c <= 6 && (r == 1 || r == 6 || c == 1 || c == 6);
                else if (figure == 1) lit = in && (c == 3 + aside || c == 4 + aside);
                else lit = in && (c + 1 == r + aside || c == r + aside);
                out[(*n)++] = (unsigned char)(lit ^ ((s * 7 + r * 3 + c * 5) % 29 == 0));
            }
        out[(*n)++] = '\n';
    }
    return out;
}

static unsigned char *file_of(const char *path, size_t *n) {
    FILE *f = fopen(path, "rb");
    if (!f) refuse("a state to read back");
    fseek(f, 0, SEEK_END), *n = (size_t)ftell(f), fseek(f, 0, SEEK_SET);
    unsigned char *b = malloc(*n + 1);
    if (fread(b, 1, *n, f) != *n) refuse("a state to read back");
    fclose(f);
    return b;
}

/* Three leaf addresses from the hearing. After their input window
 * has expired, one belongs to a positive class entry, one to an
 * absent entry, and the control has no holder. Put the population
 * under pressure and check both bindings before disposal. */
static void turnover(Holarchy *h) {
    Level *l = h->lv;
    size_t key[3], node[3], n = 0;
    for (size_t u = 0; u < l->n_units && n < 3; u++) {
        size_t x = l->unit_node[u];
        if (!x || x == l->at || l->runs.node[x].kid_len ||
            (x < h->counted_cap && h->ended[x] > 1)) continue;
        bool held = false;
        for (size_t j = 0; j < l->n_places; j++) held |= x == l->places[j].at;
        if (!held) key[n] = u, node[n++] = x;
    }
    if (n != 3) refuse("a turnover without three leaves");
    Hold saved_hold = h->hold;
    Tilt t = {key[0],1,1};
    GroundCount column = {key[1],1};
    size_t order = 0;
    Class c = {.tilt=&t, .n_tilt=1, .by_sym=&order, .held=1};
    bf_set(&c.absent,0);
    h->hold = (Hold){.cls=&c,.n_cls=1,.column=&column,.n_columns=1,.span=1};
    for (size_t k = 0; k < h->n; k++) simplex_restore(&h->lv[k].m);
    holarchy_compact(h,l->m.n_v>>1);
    h->hold = saved_hold;
    bf_free(&c.absent);
    for (size_t i = 0; i < 2; i++)
        if (l->unit_node[key[i]] != node[i] || l->runs.node[node[i]].n != key[i])
            refuse("a class lost its spelling");
    if (l->unit_node[key[2]]) refuse("no turnover under pressure");
}

/* Cross a saturation boundary with the last batch still live.
 * The ordinary two-half control has no active window and its
 * first checkpoint precedes any archived population. */
static void check_retirement(Athena *one, Athena *two, Made m, const unsigned char *w,
                             size_t n, const char *first, const char *second) {
    athena_free(one), made(one,m), one->progress=NULL;
    Hold *h=&one->h.hold;
    h->window=16, h->whole=one->h.here;
    size_t step=n/3;
    athena_hear_places(one,w,step);
    athena_hear_places(one,w+step,step);
    if (!h->part_heard || h->heard<=h->part_heard+m.places*h->window || h->n_place<=m.places)
        refuse("an unexercised retirement");
    athena_save(one,first);
    athena_free(two), made(two,m), two->progress=NULL, athena_load(two,first);
    if (two->h.hold.part_heard!=h->part_heard) refuse("a forgotten retirement");
    two->h.hold.window=h->window, two->h.hold.whole=h->whole;
    athena_hear_places(one,w+step*2,n-step*2);
    athena_hear_places(two,w+step*2,n-step*2);
    athena_save(one,first), athena_save(two,second);
    size_t n1,n2;
    unsigned char *p=file_of(first,&n1), *q=file_of(second,&n2);
    if (n1!=n2 || memcmp(p,q,n1)) refuse("a different state after a bounded retirement");
    free(p), free(q);
    holarchy_surfaces(&one->h,crew,NULL), holarchy_surfaces(&two->h,crew,NULL);
    holarchy_ask(&one->h,true), holarchy_ask(&two->h,true);
    holarchy_reset(&one->h), holarchy_reset(&two->h);
    for (const char *x="the cat ";*x;x++)
        holarchy_hear(&one->h,(unsigned char)*x), holarchy_hear(&two->h,(unsigned char)*x);
    for (size_t j=0;j<96;j++)
        if (holarchy_say(&one->h)!=holarchy_say(&two->h)) refuse("a different writing after a bounded retirement");
}

static void run_geom(const char *dir, const char *label, const char *passage_file) {
    static Athena a;
    made(&a, hw_made(NULL)), a.st.reading = true, a.rings.card_only = !passage_file, read_state(&a, dir);
    if (a.h.res.enabled) resonance_ensure(&a.h);
    GeomReport rep = {0};
    geom_audit_state(&a, &rep);
    if (passage_file) {
        FILE *pf = fopen(passage_file, "r");
        if (!pf) fprintf(stderr, "athena geom: cannot open %s\n", passage_file), exit(1);
        char *line = NULL;
        size_t cap = 0;
        ssize_t got;
        while ((got = getline(&line, &cap, pf)) > 0) {
            while (got > 0 && (line[got - 1] == '\n' || line[got - 1] == '\r')) line[--got] = 0;
            char *tab = strchr(line, '\t');
            if (!tab) continue;
            *tab = 0;
            char *tab2 = strchr(tab + 1, '\t');
            if (tab2) {
                *tab2 = 0;
                geom_audit_persist(&a, (const unsigned char *)line, strlen(line), (const unsigned char *)(tab + 1),
                                   strlen(tab + 1), (const unsigned char *)(tab2 + 1), strlen(tab2 + 1), &rep.persist);
            }
            geom_audit_passage(&a, (const unsigned char *)line, strlen(line), (const unsigned char *)(tab + 1), strlen(tab + 1), &rep);
        }
        free(line), fclose(pf);
    }
    geom_audit_write_tsv(&rep, stdout, label ? label : dir);
    {
        const char *lb = label ? label : dir;
        const CosetObs *co = &a.h.cosets.obs;
        fprintf(stdout, "GEOM_COSET\t%s\tleaves=%zu\tstrata=%zu\tanchors=%zu\tpurity_pm=%zu\tcoll=%zu\tmetamers=%zu\ti3_syn=%zu\trepulse=%zu\tmknn_pm=%zu\tcknna_pm=%zu\troles=%zu\n",
                lb, a.h.cosets.n_cosets, a.h.cosets.n_strata, a.h.cosets.n_anchors,
                (co->purity_q16 * 1000u) >> HOLD_FRACTION, co->collision_cnt, co->metamer_witnesses,
                co->synergy_i3_cnt, co->repulse_bits_cnt, (co->mknn_q16 * 1000u) >> HOLD_FRACTION,
                (co->cknna_q16 * 1000u) >> HOLD_FRACTION, co->role_buckets);
        const RelFrame *rf = &a.h.res.frame;
        fprintf(stdout, "GEOM_RELFRAME\t%s\tslots=%zu\tedges=%zu\tborn=%zu\tq=%zu\thits=%zu\tdisambig=%zu\tasym=%zu\texports=%zu\n",
                lb, rf->n_slots, rf->n_edges, rf->obs_edges_born, rf->obs_role_queries,
                rf->obs_role_hits, rf->obs_role_disambig, rf->obs_chiral_asym, rf->obs_scope_exports);
        const ScopeTable *st = &a.h.scope_tab;
        fprintf(stdout, "GEOM_SCOPE\t%s\tportals=%zu\tcloses=%zu\tpromoted=%zu\tretired=%zu\tmp_viol=%zu\tdefect_mb=%zu\tsplits=%zu\tbackoffs=%zu\n",
                lb, st->n_portals, st->obs_closes, st->obs_exports_promoted, st->obs_slots_retired,
                st->obs_mp_violations, (st->obs_defect_sum_q16 * 1000u) >> HOLD_FRACTION,
                st->obs_refine_splits, st->obs_backoffs);
        const QuotStats *qs = &a.h.quot_stats;
        fprintf(stdout, "GEOM_QUOT\t%s\tl2_qports=%d\tvocab=%zu\ttokens=%zu\tcomp_q16=%zu\thapax_pm=%zu\tdepth2_pm=%zu\ttpow12_pm=%zu\tablate_hit=%zu\n",
                lb, (a.h.n > 2 && a.h.lv[2].quotient_ports) ? 1 : 0, qs->q_l2_vocab, qs->q_l2_tokens,
                qs->q_l2_comp_ratio_q16, qs->q_l2_hapax_pm, qs->q_l2_depth2_pm, qs->q_l1_l2_tpow_pm, qs->q_l2_ablate_hit);
    }
    athena_free(&a);
}

typedef struct { size_t *drive, n, cap; bool ok; } CheckDriveCap;
static void check_drive_cb(void *self, const Simplex *s, const size_t *drive) {
    CheckDriveCap *d = self;
    if (s->n_ports > d->cap) d->drive = resized(d->drive, s->n_ports, sizeof *d->drive), d->cap = s->n_ports;
    memcpy(d->drive, drive, s->n_ports * sizeof *d->drive);
    d->n = s->n_ports, d->ok = true;
}

static bool check_arch_cb(void *of, const size_t *port_sym, size_t n_ports, size_t *q_arch_out, size_t *prec_q16_out) {
    const size_t *src = of; (void)port_sym;
    if (src) memcpy(q_arch_out, src, n_ports * sizeof *q_arch_out);
    if (prec_q16_out) *prec_q16_out = (size_t)1 << HOLD_FRACTION;
    return true;
}
static size_t check_delim_cb(const void *of, size_t sym) { (void)of; return sym == 3 ? ((1 + 1) << 1) : 0; }
static bool check_sep_cb(const void *of, size_t sym) { (void)of; return sym == ' ' || sym == '\n'; }
static bool check_rest_cb(const void *of, size_t sym) { (void)of; return sym == '\n'; }

static void check_v4(void) {
    /* 1. H.0216 single-chart G=1 exact identity & G=2 opposing-route exact cancellation to 0. */
    size_t W = (size_t)1 << 32, q0[4] = {W / 2, W / 4, W / 8, W / 8};
    ResWide out_w[4] = {0};
    size_t canc = 0, pq = 0, nq = 0;
    ResPhaseChart c1 = {q0, W, {{1, false}, {0, false}}};
    (void)res_phase_superpose(&c1, 1, 4, W, out_w, &canc, &pq, &nq, false);
    for (size_t i = 0; i < 4; i++)
        if (out_w[i] != (ResWide)q0[i] * W) refuse("H.0216 G=1 identity broke");
    ResPhaseChart c2[2] = {{q0, W, {{1, false}, {0, false}}}, {q0, W, {{1, true}, {0, false}}}};
    (void)res_phase_superpose(c2, 2, 4, W, out_w, &canc, &pq, &nq, false);
    for (size_t i = 0; i < 4; i++) if (out_w[i] != 0) refuse("H.0216 G=2 cancellation nonzero");
    if (canc != 4) refuse("H.0216 cancel_ports mismatch");
    /* 2. Millman passive dwell never cools; deposit strictly cools; 180-deg flip takes exact half-step. */
    Holarchy mh;
    holarchy_init(&mh, 2);
    size_t h0 = (size_t)1 << 15;
    res_millman_observe(&mh.res, MILL_MACRO_PIN, h0);
    for (size_t t = 0; t < 16; t++) res_millman_observe(&mh.res, MILL_MACRO_PIN, h0 >> 2);
    if (mh.res.millman[MILL_MACRO_PIN].heat_q16 != h0) refuse("Millman dwell cooled heat");
    resonance_record_deposit(&mh, MILL_MACRO_PIN);
    if (mh.res.millman[MILL_MACRO_PIN].heat_q16 >= h0 || mh.res.millman[MILL_MACRO_PIN].deposits != 1)
        refuse("Millman deposit failed to cool heat");
    size_t one_q = (size_t)1 << HOLD_FRACTION;
    size_t td_half = res_turn_damp_compromise(100, 100, 1000, 0, 0, one_q, false);
    if (td_half != 333) refuse("Turn-damped 180-deg flip half-step mismatch");
    /* 3. SmithChart.lean exact Gaussian-rational passivity (z = 1 + i -> Gamma=(1+2i)/5, T_pow=4/5). */
    SmithPoint sp;
    smith_cayley_q32(1, 1, false, 1, &sp);
    if (!sp.exact_passive || sp.tpow_q16 != ((one_q * 4) / 5) || sp.gamma_sq_q16 != (one_q - sp.tpow_q16))
        refuse("smith_cayley_q32 reactive witness mismatch");
    /* 4. L44_ADELIC_DIFFUSION: neutral Archimedean face preserves gc_w; grounded face shifts odds & logs MILL_ARCH_MEMBRANE. */
    size_t ps[4] = {0, 1, 2, 3}, pb[4] = {W / 4, W / 4, W / 4, W / 4};
    Simplex ms = {.port_sym = ps, .n_ports = 4, .wave = W};
    ResWide gw[4] = {pb[0], pb[1], pb[2], pb[3]};
    mh.arch_face = check_arch_cb, mh.arch_face_of = NULL;
    if (!adelic_couple_faces(&mh, &ms, gw, pb, pb, pb, 4, W) || mh.res.millman[MILL_ARCH_MEMBRANE].heat_q16 != 0 ||
        gw[0] != gw[1] || gw[1] != gw[2] || gw[2] != gw[3]) refuse("adelic_couple_faces neutral check failed");
    for (size_t i = 0; i < 4; i++) gw[i] = pb[i];
    mh.arch_face_of = q0;
    if (!adelic_couple_faces(&mh, &ms, gw, pb, pb, pb, 4, W) || mh.res.millman[MILL_ARCH_MEMBRANE].dwell_steps != 2 ||
        mh.res.millman[MILL_ARCH_MEMBRANE].heat_q16 != (one_q >> 2) || !(gw[0] > gw[1] && gw[1] > gw[2] && gw[2] == gw[3]))
        refuse("adelic_couple_faces grounded check failed");
    /* 5. L45_REGIME_CONFINEMENT: strict zero-floor on banned ports & causal H.0216 cancellation. */
    Simplex sv_m = mh.lv[0].m;
    Run *sv_pl = mh.lv[0].places, pl0 = {0};
    size_t sv_n = mh.n;
    ScopeFrame sf = {.open_let = 0};
    size_t drv[4] = {W / 4, W / 4, W / 4, W / 4}, dsum = 0;
    mh.n = 1, mh.lv[0].m = ms, mh.lv[0].places = &pl0;
    mh.res.enabled = mh.res.built = true, mh.res.n_ports = 4, mh.res.n_sheets = mh.res.n_cosets = 1;
    mh.res.p_glob_sym = mh.res.p_glob_first = pb;
    mh.delim_role = check_delim_cb, mh.scope_tab.frames = &sf, mh.scope_tab.depth = 1;
    mh.arch_face = NULL, resonance_apply(&mh, &ms, drv);
    for (size_t i = 0; i < 4; i++) dsum += drv[i];
    if (drv[3] != 0 || dsum != W || !drv[0] || !drv[1] || !drv[2])
        refuse("L45_REGIME_CONFINEMENT strict zero-floor failed");
    size_t qa[4] = {W / 2, W / 4, W / 4, 0}, qb[4] = {0, W / 4, 0, W / 2};
    ResPhaseChart c3[2] = {{qa, W, {{1, false}, {0, false}}}, {qb, W, {{1, true}, {0, false}}}};
    (void)res_phase_superpose(c3, 2, 4, W, out_w, &canc, &pq, &nq, true);
    if (out_w[1] != 0 || !out_w[0] || !out_w[2] || out_w[3] != 0 || !canc)
        refuse("L45_REGIME_CONFINEMENT H.0216 selective cancellation failed");
    mh.scope_tab.frames = NULL, mh.scope_tab.depth = 0, mh.delim_role = NULL;
    mh.res.p_glob_sym = mh.res.p_glob_first = NULL, mh.res.built = false;
    mh.lv[0].places = sv_pl, mh.lv[0].m = sv_m, mh.n = sv_n;
    holarchy_free(&mh);
    /* 6. L46_ADAPTIVE_CARRIER_CLOSURE: keyed multi-chart Membrane bank preserves prior resolution across switches & save/load,
     *    and live PlanesTowerReport preserves Rule 110 truth table + < 256 B symbolic non-OTP refusal. */
    {
        Membrane mb = {.is_sep = check_sep_cb, .is_rest = check_rest_cb};
        size_t t8[64] = {0}, t12[144] = {0};
        for (size_t i = 0; i < 64; i++) t8[i] = (i & 7) < 4 ? 0 : 1;
        for (size_t i = 0; i < 144; i++) t12[i] = (i % 12) < 6 ? 1 : 2;
        for (size_t ep = 0; ep < 3; ep++) {
            membrane_stream_turn(&mb, t8, 64, 8, 4, true);
            membrane_couple_label(&mb, (const unsigned char *)"eight", 5, '\n');
        }
        size_t p8 = mb.n_protos, w8 = mb.n_words, e8 = mb.episodes;
        if (!p8 || !w8 || e8 != 3) refuse("L46 Membrane 8x8 chart init failed");
        for (size_t ep = 0; ep < 2; ep++) {
            membrane_stream_turn(&mb, t12, 144, 12, 4, true);
            membrane_couple_label(&mb, (const unsigned char *)"twelve", 6, '\n');
        }
        if (mb.n_bank != 1 || mb.chart.times != 12 || mb.episodes != 2) refuse("L46 Membrane bank push failed");
        /* Read-only switch back to 8x8 must restore exact preserved chart without forgetting. */
        membrane_stream_turn(&mb, t8, 64, 8, 4, false);
        if (mb.chart.times != 8 || mb.n_protos != p8 || mb.n_words != w8 || mb.episodes != e8 || mb.n_bank != 1)
            refuse("L46 Membrane chart bank forgot prior 8x8 chart");
        FILE *mf = tmpfile();
        if (!mf) refuse("L46 Membrane tmpfile");
        membrane_io(&(Io){mf, true}, &mb);
        rewind(mf);
        Membrane mb2 = {0};
        membrane_io(&(Io){mf, false}, &mb2);
        fclose(mf);
        if (mb2.chart.times != 8 || mb2.episodes != e8 || mb2.n_bank != 1) refuse("L46 Membrane bank IO lost active/banked chart");
        membrane_stream_turn(&mb2, t12, 144, 12, 4, false);
        if (mb2.chart.times != 12 || mb2.episodes != 2) refuse("L46 Membrane bank IO lost 12x12 chart");
        membrane_free(&mb), membrane_free(&mb2);
        /* Tiny < 256 B symbolic stream must NOT be flagged otp_refused. */
        const unsigned char tiny[] = "add(3,4)=7\nadd(5,2)=7\n";
        PlanesTowerReport tr = {0};
        planes_tower_scan(NULL, tiny, sizeof tiny - 1, &tr);
        if (tr.otp_refused) refuse("L46 tiny symbolic anchor misclassified as OTP");
        /* v7.4 Deterministic execution world + reafference subtraction self-check. */
        unsigned char wb[32] = {0}; size_t wl = 0; bool cl = false;
        const unsigned char ep1[] = "17+25=", ep2[] = "add_raw(12,9) -> ", ep3[] = "(14+9)%7=";
        if (!play_eval_world(NULL, ep1, sizeof ep1 - 1, (const unsigned char *)"42\n", 3, wb, sizeof wb, &wl, &cl) || !cl)
            refuse("L46 eval world rejected exact 17+25=42");
        if (play_eval_world(NULL, ep2, sizeof ep2 - 1, (const unsigned char *)"99", 2, wb, sizeof wb, &wl, &cl) || cl || wl != 2 || memcmp(wb, "21", 2))
            refuse("L46 eval world wrong correction for add_raw(12,9)");
        if (!play_eval_world(NULL, ep3, sizeof ep3 - 1, (const unsigned char *)"2", 1, wb, sizeof wb, &wl, &cl) || !cl)
            refuse("L46 eval world rejected exact (14+9)%7=2");
    }
}

static void run_check(void) {
    check_v4();
    size_t n;
    unsigned char *w = world(LINES, &n);
    size_t half = n / 2;
    while (half < n && w[half - 1] != '\n') half++;
    Made m = {.levels = 2, .places = 8, .kinds = 2, .first = 0, .sight = true, .bound = true};
    char dir[64];
    snprintf(dir, sizeof dir, "/tmp/athena-check-%ld", (long)getpid());
    if (mkdir(dir, 0700)) refuse("a directory for the check");
    char *s1 = path_in(dir, "after-a"), *s2 = path_in(dir, "one"), *s3 = path_in(dir, "two");
    static Athena one, two;
    made(&one, m), one.progress = NULL;
    athena_hear_places(&one, w, half), athena_save(&one, s1);
    athena_hear_places(&one, w + half, n - half), athena_save(&one, s2);
    made(&two, m), two.progress = NULL, athena_load(&two, s1);
    athena_hear_places(&two, w + half, n - half), athena_save(&two, s3);
    size_t n2, n3;
    unsigned char *b2 = file_of(s2, &n2), *b3 = file_of(s3, &n3);
    size_t at = 0;
    while (at < n2 && at < n3 && b2[at] == b3[at]) at++;
    printf("athena persists: a world of %zu octets heard in two halves as %zu places, by one Athena and by another that read the first's "
           "state after the first half: %s\n", n, m.places, n2 == n3 && at == n2 ? "the same state, octet for octet" : "states that differ");
    printf("what she holds: %zu and %zu vertices, rings of %zu places and %zu figures, %zu letters of the counters, %zu tries of the steps "
           "kept, %zu units the binder heard whole (settled %d)\n", two.h.lv[0].m.n_v, two.h.lv[1].m.n_v, rings_places(&two.rings), two.rings.n_figure,
           two.cs.n_letters, two.st.n_kept, holarchy_registers_units(&two.reg), two.reg.settled);
    if (n2 != n3 || at != n2) {
        fprintf(stderr, "athena check: states of %zu and %zu octets part at octet %zu\n", n2, n3, at);
        refuse("a different state after resuming");
    }
    if (card_stands_in(card)) {
        athena_free(&two), made(&two,m);
        two.rings.card_only = true;
        athena_load(&two,s3);
        if (!two.rings.deferred || two.rings.kf_place || two.rings.kf_context)
            refuse("a second image of the figures");
        athena_save(&two,s3);
        size_t restored;
        unsigned char *p = file_of(s3,&restored);
        if (restored != n3 || memcmp(p,b3,n3)) refuse("a changed image of the figures");
        free(p);
    }
    const char *prompts[] = {"the cat ", "12+3", "(fed ", "B"};
    for (size_t i = 0; i < sizeof prompts / sizeof *prompts; i++) {
        printf("after '%s' one says '", prompts[i]), said(&one, prompts[i], 24, stdout);
        printf("' and the other '"), said(&two, prompts[i], 24, stdout), printf("'\n");
    }
    /* Cross a checkpoint in the middle of a real saying. This
     * exercises the partially spent class, not just the classes
     * as they stood at the end of a training file. */
    holarchy_reset(&one.h);
    for (const char *q = prompts[0]; *q; q++) athena_hear(&one,(unsigned char)*q);
    for (size_t k = 0; k < 19; k++) (void)athena_say(&one);
    athena_save(&one,s2);
    athena_free(&two), made(&two,m), athena_load(&two,s2);
    for (size_t k = 0; k < 64; k++)
        if (athena_say(&one) != athena_say(&two)) refuse("a voice that changed across its state");
    /* Force exactly what the other instance says. The two must
     * spend the same counts after every letter. An unknown letter
     * must have no offer and no arc on its first occurrence. */
    holarchy_surfaces(&one.h,crew,NULL), holarchy_surfaces(&two.h,crew,NULL);
    holarchy_ask(&one.h,true), holarchy_ask(&two.h,true);
    Simplex *given = &one.h.lv[0].m, *tested = &two.h.lv[0].m;
    CheckDriveCap cap_say = {0};
    given->drive_traced = check_drive_cb, given->drive_trace_self = &cap_say;
    for (size_t k = 0; k < 64; k++) {
        cap_say.ok = false;
        Choice c = {.symbol=athena_say(&one)};
        holarchy_clamp(&two.h,&c);
        size_t port_say = c.symbol < given->port_of_len ? given->port_of[c.symbol] : NONE;
        size_t arc_say = (cap_say.ok && port_say != NONE && port_say < cap_say.n) ? cap_say.drive[port_say] : 0;
        if (!c.arc || c.arc > given->wave || c.flow != given->flow[given->port_of[c.symbol]] ||
            c.arc != arc_say ||
            given->n_spent != tested->n_spent ||
            (given->n_spent && memcmp(given->spent,tested->spent,given->n_spent*sizeof *given->spent)))
            refuse("a different cost for a letter actually said");
    }
    given->drive_traced = NULL, given->drive_trace_self = NULL;
    free(cap_say.drive);
    Choice unknown = {.symbol=255};
    holarchy_clamp(&two.h,&unknown);
    if (unknown.flow || unknown.arc) refuse("a letter present before its arrival");
    holarchy_ask(&one.h,false), holarchy_ask(&two.h,false);
    turnover(&one.h);
    check_retirement(&one,&two,m,w,n,s1,s2);
    unlink(s1), unlink(s2), unlink(s3), rmdir(dir);
    free(s1), free(s2), free(s3), free(b2), free(b3), free(w);
    athena_free(&one), athena_free(&two);
}

int main(int argc, char **argv) {
    const char *why = "";
    bool here = argc > 1 && !strcmp(argv[1], "check"), there = false; /* the check: the processor standing in, or `card` */
    for (int i = 1; i < argc; i++)
        if (!strcmp(argv[i], "card=here")) here = true, argv[i--] = argv[--argc];
        else if (!strcmp(argv[i], "card")) there = true, here = false, argv[i--] = argv[--argc];
    card = here ? card_here() : card_open(&why);
    if (!card && there) fprintf(stderr, "athena: no card: %s\n", why), exit(1);
    if (!card) card = card_here(); /* the processor stands in where no card answers */
    crew = crew_open(0);
    int status = 0;
    if (argc >= 2 && !strcmp(argv[1], "check")) run_check();
    else if (argc == 3 && !strcmp(argv[1], "new")) run_new(argv[2]);
    else if (argc >= 4 && !strcmp(argv[1], "hear")) run_hear(argv[2], argv + 3, argc - 3, false);
    else if (argc >= 4 && !strcmp(argv[1], "next")) status = run_hear(argv[2], argv + 3, argc - 3, true);
    else if (argc >= 4 && !strcmp(argv[1], "ask")) run_ask(argv[2], argv[3], argc - 4, argv + 4);
    else if (argc >= 3 && argc <= 16 && !strcmp(argv[1], "say")) {
        size_t k_beam = 0, n_say = 64;
        bool no_lv2 = false, no_lv3 = false, no_basin = false, no_shape = false;
        bool no_scope = false, no_coset = false, no_slots = false;
        bool no_phase = false, no_turn_damp = false, no_smith_j = false, unauthored = false;
        const char *pr = NULL;
        for (int i = 3; i < argc; i++) {
            if (!strncmp(argv[i], "beam=", 5)) k_beam = strtoull(argv[i] + 5, NULL, 10);
            else if (!strcmp(argv[i], "no-lv2")) no_lv2 = true;
            else if (!strcmp(argv[i], "no-lv3")) no_lv3 = true;
            else if (!strcmp(argv[i], "no-basin")) no_basin = true;
            else if (!strcmp(argv[i], "no-scope")) no_scope = true;
            else if (!strcmp(argv[i], "no-coset")) no_coset = true;
            else if (!strcmp(argv[i], "no-slots")) no_slots = true;
            else if (!strcmp(argv[i], "no-phase")) no_phase = true;
            else if (!strcmp(argv[i], "no-turn-damp")) no_turn_damp = true;
            else if (!strcmp(argv[i], "no-smith-j")) no_smith_j = true;
            else if (!strcmp(argv[i], "no-shape") || !strcmp(argv[i], "--ablate-shape")) no_shape = true;
            else if (!strcmp(argv[i], "unauthored")) unauthored = no_shape = true;
            else if (!pr) pr = argv[i];
            else n_say = strtoull(argv[i], NULL, 10);
        }
        run_say(argv[2], pr, n_say, k_beam, no_lv2, no_lv3, no_basin, no_shape, no_scope, no_coset, no_slots,
                no_phase, no_turn_damp, no_smith_j, unauthored);
    }
    else if (argc >= 4 && argc <= 8 && !strcmp(argv[1], "play")) {
        size_t k_c = 4, m_r = 64;
        bool answered = false, eval_mode = false;
        int arg_i = 3;
        const char *tsv = argv[arg_i++];
        if (!strcmp(tsv, "eval") && arg_i < argc) eval_mode = true, tsv = argv[arg_i++];
        else if (!strncmp(tsv, "answered=", 9)) answered = true, tsv = tsv + 9;
        for (int i = arg_i; i < argc; i++) {
            if (!strncmp(argv[i], "k=", 2)) k_c = strtoull(argv[i] + 2, NULL, 10);
            else if (!strncmp(argv[i], "max=", 4)) m_r = strtoull(argv[i] + 4, NULL, 10);
            else if (!strcmp(argv[i], "answered") || !strcmp(argv[i], "answered=1")) answered = true;
            else if (!strcmp(argv[i], "eval")) eval_mode = true;
        }
        run_play(argv[2], tsv, k_c, m_r, answered, eval_mode);
    }
    else if (argc >= 4 && argc <= 5 && !strcmp(argv[1], "nll")) {
        bool no_shape = (argc == 5 && (!strcmp(argv[4], "no-shape") || !strcmp(argv[4], "--ablate-shape") ||
                                       !strcmp(argv[4], "unauthored")));
        run_nll(argv[2], argv[3], no_shape);
    }
    else if ((argc == 3 || (argc == 4 && !strcmp(argv[3], "commit"))) && !strcmp(argv[1], "talk")) run_talk(argv[2], argc == 4);
    else if (argc == 3 && !strcmp(argv[1], "status")) run_status(argv[2]);
    else if (argc >= 3 && argc <= 5 && !strcmp(argv[1], "geom")) run_geom(argv[2], argc >= 4 ? argv[3] : NULL, argc == 5 ? argv[4] : NULL);
    else fprintf(stderr, "usage: athena new|hear|next|ask|say|play|talk|status|geom DIR ..., or athena check\n"), exit(1);
    crew_close(crew), card_close(card);
    return status;
}
