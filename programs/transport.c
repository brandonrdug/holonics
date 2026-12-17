/* The ordered-contact probe. build/transport [card|card=here] [panel < paths], stream, or bytes [write].
 * Each fold starts empty. Labels are accessed only on a return or after a prediction. */
#include "transport/voice.h"
#include "transport/comparison.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static size_t product(size_t a, size_t b) { return hold_product(a, b, "a panel"); }
static void show(Ratio x) { printf(" %s%zu", x.down ? "-" : "", x.up | x.down); }

typedef struct {
    word *raw, *centre;
    Ratio *turn;
} Contacts;

static Contacts meet(Card *card, Chart c, word *paths, size_t n, bool trace) {
    Contacts g = {NULL, NULL, nought(product(n, n), sizeof(Ratio))};
    g.raw = transport_contacts(card, c, paths, n, 0);
    g.centre = transport_contacts(card, c, paths, n, 1);
    for (size_t view = 0; view < c.levels; view++) {
        word *a = transport_contacts(card, c, paths, n, view + 2);
        for (size_t i = 0; i < n*n; i++) g.turn[i] = joint(g.turn[i], unpacked_way(a[i]));
        free(a);
    }
    if (trace) for (size_t j = 0; j < 3; j++) {
        printf("contact");
        for (size_t k = 0; k < c.levels + 2; k++) {
            word *a = transport_contacts(card, c, paths, n, k);
            show(unpacked_way(a[j]));
            free(a);
        }
        puts("");
    }
    for (size_t i = 0; i < n*n; i++) g.turn[i] = divided(g.turn[i], c.levels);
    return g;
}

static void release_contacts(Contacts g) {
    free(g.raw);
    free(g.centre);
    free(g.turn);
}

enum View { RAW, CENTRE, BOTH, AREA, JOIN, LINEAR };
static Ratio contact(Contacts g, size_t i, enum View mode) {
    Ratio u = unpacked_way(g.raw[i]), v = unpacked_way(g.centre[i]);
    if (mode == RAW) return transport_cube(u);
    if (mode == CENTRE) return transport_cube(v);
    if (mode == AREA) return transport_cube(g.turn[i]);
    Ratio x = divided(joint(u, mode == BOTH ? v : g.turn[i]), 2);
    return mode == LINEAR ? x : transport_cube(x);
}

/* The upper unit proposal queries only visited ports. Compare the dense
 * and sparse deals, even with a missing port, duplicate, loan and stretch.
 * A sparse query must leave a previously published wave readable. */
static void check_subset(void) {
    for (size_t pass = 0; pass < 2; pass++) {
        Simplex s;
        simplex_init(&s, NULL);
        size_t ports[] = {0, 6, 5, 1, 4, 2, 0, 7, 3, NONE};
        size_t out[10], full[7], mass[] = {1539, 2358};
        simplex_flow_subset(&s, ports, 10, out);
        for (size_t j = 0; j < 10; j++) if (out[j]) refuse("an empty upper flow");
        if (pass) for (size_t i = 0; i < 7; i++) simplex_ensure_port(&s, 6 - i);
        simplex_stretch(&s, 4);
        for (size_t i = 0; i < 500; i++) {
            if (s.n_ports == 7) {
                if (i & 1) simplex_lend_share(&s, 0, ports, mass, 2);
                simplex_flow(&s);
                memcpy(full, s.flow, sizeof full);
                simplex_flow_subset(&s, ports, 10, out);
                if (memcmp(full, s.flow, sizeof full)) refuse("a query damaged the published flow");
                size_t check = 0;
                for (size_t j = 0; j < 7; j++) check += full[j];
                if (check != s.wave) refuse("the full wave did not balance");
                for (size_t j = 0; j < 10; j++)
                    if (out[j] != (ports[j] < 7 ? full[ports[j]] : 0)) refuse("a queried port changed its share");
            }
            simplex_step(&s, (i + i / 13 + i / 5) % 7);
        }
        if (s.ground_unordered != (bool)pass) refuse("an untested ground order");
        simplex_free(&s);
    }
}

static void compare_check(Card *card) {
    Comparisons a,b;
    Chart c = transport_chart(16, 3);
    comparisons_init(&a, c, card);
    comparisons_init(&b, c, NULL);
    size_t x[48], cycle[] = {9,5,4,8,2};
    size_t phase = 0;
    printf("comparisons ");
    for (size_t i = 0; i < 79; i++) {
        size_t name = cycle[(i + i / 5) % 5];
        for (size_t j = 0; j < 48; j++) x[j] = i ? (i*j + j*j + i*i*j*j) % 37 : 0;
        Verdict u = comparisons_read(&a,x), v = comparisons_read(&b,x);
        if (v.winner == NONE) putchar('-'); else printf("%zu", v.winner);
        size_t edges = b.op.edges, width = b.op.width;
        if (u.winner != v.winner || u.next != v.next || u.potential != v.potential ||
            u.wins != v.wins || u.defeats != v.defeats ||
            (edges && memcmp(a.response,b.response,edges*sizeof(Ratio)))) refuse("edge response differs");
        size_t bytes = edges*width*sizeof(Ratio);
        Ratio *old = nought(bytes,1);
        if (bytes) memcpy(old,b.weight,bytes);
        comparisons_hear(&a,name);
        comparisons_hear(&b,name);
        for (size_t j = 0; j < b.n; j++) for (size_t k = 0; k < j; k++) {
            size_t e = edge_index(k,j);
            if (e < edges && b.label[j] != name && b.label[k] != name &&
                memcmp(old+e*width,b.weight+e*width,width*sizeof(Ratio))) refuse("a remote comparison changed");
        }
        free(old);
        if (i == 65) comparisons_detach(&a);
    }
    comparisons_detach(&a);
    size_t n = b.op.edges*b.op.width;
    if (memcmp(a.weight,b.weight,n*sizeof(Ratio))) refuse("edge deposits differ below the readout");
    for (size_t k = 0; k < n; k++) phase += (b.weight[k].up | b.weight[k].down) & CONTACT_ONE;
    if (!phase) refuse("the test did not exercise subthreshold change");
    printf(" phase %zu\n", phase);
    comparisons_free(&a), comparisons_free(&b);
}

static void check(Card *card) {
    check_subset();
    compare_check(card);
    size_t x[6][27] = {0};
    Chart c = transport_chart(9, 3);
    word *paths = nought(6*c.width, sizeof *paths);
    for (size_t i = 0; i < 9; i++) for (size_t j = 0; j < 3; j++) {
        size_t a = (i*i+j*3+i*j*j)%11;
        x[0][i*3+j] = x[4][i*3+j] = a;
        x[1][(8-i)*3+j] = x[5][(8-i)*3+j] = a;
        x[2][i*3+j] = a+i+4*j;
    }
    for (size_t l = 0; l < 2; l++) {
        Trail p = passage_new(3);
        for (size_t i = 0; i < 9; i++) {
            Ratio v[3] = {0};
            for (size_t j = 0; j < 3; j++) v[j].up = x[l][i*3+j];
            passage_add(&p, v);
        }
        printf("%s", l ? "reverse" : "area");
        for (size_t k = 0; k < 3; k++) show(p.area[k]);
        puts("");
        passage_free(&p);
    }
    /* A different numbering of a port changes no hearing or free return. Exercise
     * growth, a sparse alphabet, spending, and the switch back to a clamped step. */
    Relay left, right;
    relay_init(&left);
    relay_init(&right);
    for (size_t i = 0; i < 200; i++) {
        size_t y = (i*i+3*i+1) % 11;
        bool given = i < 120 || i >= 160;
        size_t a = relay_step(&left, given ? y : NONE);
        size_t b = relay_step(&right, given ? y*7+13 : NONE);
        if (given && left.medium.heard_flow != right.medium.heard_flow) refuse("a renaming changed the wave");
        if (!given && b != a*7+13) refuse("a renaming changed the mouth");
    }
    relay_free(&left);
    relay_free(&right);
    for (size_t i = 0; i < 6; i++) transport_read(c, x[i], paths+i*c.width);
    Contacts g = meet(card, c, paths, 6, true);
    Transport stream = {.chart=c, .ports=3};
    Return r[4];
    for (size_t i = 0; i < 6; i++) {
        Ratio s[3] = {0};
        for (size_t j = 0; j < 4 && j < i; j++) transport_send(s, r[j], contact(g, i*6+j, JOIN));
        Ratio direct[3];
        transport_step(&stream, x[i], i < 4 ? i%3 : NONE, direct);
        for (size_t j = 0; j < 3; j++) if (direct[j].up != s[j].up || direct[j].down != s[j].down)
            refuse("the streaming and panel responses differ");
        printf("response %zu", i);
        for (size_t j = 0; j < 3; j++) show(s[j]);
        puts("");
        if (i < 4) r[i] = transport_return(s, 3, i % 3, contact(g, i*6+i, JOIN));
    }
    if (stream.n != 3) refuse("a silent path or a question left a correction");
    /* Every vote, including the first release and the return to detail. */
    Resolution test = resolution_new(transport_chart(8,2),2);
    printf("preserved ");
    for (size_t i = 0; i < 96; i++) {
        size_t path[16] = {0};
        for (size_t j = 0; j < 8; j++) path[j*2 + ((i%2) ^ (size_t)(j >= 2 && j < 6))] = 5;
        printf("%zu", resolution_choice(&test));
        resolution_step(&test,path,i < 16 || i >= 80 ? i%2 : 0,NULL);
    }
    puts("");
    resolution_free(&test);
    transport_free(&stream);
    release_contacts(g);
    free(paths);
    size_t lengths[] = {2, 0, 1, 5, 3, 2};
    Quota q = {37, 13, 1};
    printf("quota");
    for (size_t i = 0; i < 6; i++) printf(" %zu", quota_take(&q, lengths[i]));
    printf(" phase %zu\n", q.phase);
    for (size_t d = 1; d <= 27; d++) {
        for (size_t r = 0; r < d; r++) for (size_t x = 0; x <= d; x++) {
            Quota a = {37, d, r}, b = {37, d, d-1-r};
            size_t left = quota_take(&a, x), right = quota_take(&a, d-x);
            if (a.phase != r || left+right != 37 || quota_take(&b, d-x) != right ||
                quota_take(&b, x) != left || b.phase != d-1-r) refuse("the reflected quota");
        }
    }
    Quota edge = {SIZE_MAX, SIZE_MAX, SIZE_MAX-1};
    if (quota_take(&edge, SIZE_MAX) != SIZE_MAX || edge.phase != SIZE_MAX-1) refuse("the full-width quota");
}

typedef struct { size_t sense, fold, label; } Entry;
typedef struct { size_t index; Return pulse; } Site;
typedef struct { size_t right, near, sum, count; } Score;
typedef struct { Entry *entry; size_t n, folds; } Panel;

static bool held(Entry e, size_t fold) { return e.sense ? e.fold != 0 : e.fold == fold; }

/* Reversal changes the order of learning. Responses to queries never
 * feed one another. Two controls get the exact same contacts, nearest and sum per label. */
static void trial(const Panel *p, const word *k, size_t fold, size_t senses, bool reverse, Score *result) {
    size_t n = p->n, kinds = 0;
    for (size_t i = 0; i < n; i++) {
        Entry e = p->entry[i];
        if ((senses & (1u << e.sense)) && !held(e, fold) && e.label >= kinds) kinds = e.label+1;
    }
    if (kinds < 2 || kinds > n) refuse("a fold needs two or more training labels");
    Site *sites = nought(n, sizeof *sites);
    size_t count = 0;
    Ratio *s = nought(kinds, sizeof *s), *sum = nought(kinds, sizeof *sum);
    for (size_t phase = 0; phase < 2; phase++) for (size_t j = 0; j < n; j++) {
        size_t i = reverse ? n-1-j : j;
        Entry e = p->entry[i];
        if (!(senses & (1u << e.sense)) || held(e, fold) != (phase == 1)) continue;
        memset(s, 0, kinds*sizeof *s);
        memset(sum, 0, kinds*sizeof *sum);
        size_t near = NONE;
        Ratio best = {0};
        const word *row = k + i*n;
        for (size_t a = 0; a < count; a++) {
            Site site = sites[a];
            Ratio w = unpacked_way(row[site.index]);
            transport_send(s, site.pulse, w);
            if (phase) {
                size_t label = site.pulse.world;
                sum[label] = joint(sum[label], w);
                if (near == NONE || w.up > best.up || w.down < best.down) best = w, near = label;
            }
        }
        if (phase) {
            Score *y = result + e.sense;
            y->right += transport_best(s, kinds, NONE) == e.label;
            y->near += near == e.label;
            y->sum += transport_best(sum, kinds, NONE) == e.label;
            y->count++;
        } else {
            sites[count++] = (Site){i, transport_return(s, kinds, e.label, unpacked_way(row[i]))};
        }
    }
    free(s);
    free(sum);
    free(sites);
}

static void report(Panel p, const word *k, const char *name, size_t senses, bool reverse) {
    Score total[2] = {0};
    size_t folds = senses == 2 ? 1 : p.folds;
    printf("%s %s%s", name, senses == 1 ? "sound" : senses == 2 ? "sight" : "joint", reverse ? " reverse" : "");
    for (size_t f = 1; f <= folds; f++) {
        Score r[2] = {0};
        trial(&p, k, f, senses, reverse, r);
        for (size_t a = 0; a < 2; a++) if (senses & (1u << a)) {
            printf("%c%zu", a && senses == 3 ? '/' : ' ', r[a].right);
            total[a].right += r[a].right;
            total[a].near += r[a].near;
            total[a].sum += r[a].sum;
            total[a].count += r[a].count;
        }
    }
    for (size_t a = 0; a < 2; a++) if (senses & (1u << a)) {
        Score y = total[a];
        printf(" | %zu/%zu nearest %zu sum %zu", y.right, y.count, y.near, y.sum);
    }
    puts("");
    fflush(stdout);
}

static void panel(Card *card) {
    size_t t, d;
    if (scanf("%zu%zu", &t, &d) != 2) refuse("the shape of a path");
    Chart c = transport_chart(t, d);
    Panel p = {0};
    size_t cap = 0, room = 0, *x = nought(t*d, sizeof *x);
    word *paths = NULL;
    bool sight = false;
    for (;;) {
        Entry e;
        int r = scanf("%zu%zu%zu", &e.sense, &e.fold, &e.label);
        if (r == EOF) break;
        if (r != 3 || e.sense > 1 || e.label == NONE || e.fold == NONE) refuse("a panel row");
        if (e.sense) sight = true;
        else if (e.fold > p.folds) p.folds = e.fold;
        for (size_t i = 0; i < t*d; i++) if (scanf("%zu", x+i) != 1) refuse("a short path");
        p.entry = room_for(p.entry, &cap, p.n+1, sizeof *p.entry);
        paths = room_for(paths, &room, product(p.n+1, c.width), sizeof *paths);
        transport_read(c, x, paths + p.n*c.width);
        p.entry[p.n++] = e;
    }
    if (!p.n || p.folds < 2 || p.folds > p.n) refuse("a panel without folds or labels");
    free(x);
    printf("%zu paths of %zu x %zu, %zu levels, %zu coordinates\n", p.n, t, d, c.levels, c.width);
    Contacts g = meet(card, c, paths, p.n, false);
    word *k = nought(product(p.n, p.n), sizeof *k);
    const char *names[] = {"raw", "contrast", "raw+contrast", "area", "raw+area", "linear"};
    for (enum View mode = RAW; mode <= LINEAR; mode++) {
        for (size_t i = 0; i < p.n*p.n; i++) k[i] = packed_way(contact(g, i, mode));
        report(p, k, names[mode], 1, false);
        if (sight) report(p, k, names[mode], 2, false);
        if (mode == JOIN) {
            report(p, k, names[mode], 1, true);
            if (sight) {
                report(p, k, names[mode], 3, false);
                report(p, k, names[mode], 3, true);
            }
        }
    }
    release_contacts(g);
    /* Retain the size of every area and erase only its orientation, in every view.
     * The raw arm has exactly the same access to position in both trials. */
    for (size_t i = 0; i < p.n; i++) for (size_t a = 2*t*d; a < c.width; a++) {
        word *q = paths + i*c.width + a;
        Ratio v = unpacked_way(*q);
        *q = (word)(v.up | v.down);
    }
    g = meet(card, c, paths, p.n, false);
    for (size_t i = 0; i < p.n*p.n; i++) k[i] = packed_way(contact(g, i, JOIN));
    report(p, k, "raw+absolute", 1, false);
    if (sight) report(p, k, "raw+absolute", 2, false);
    release_contacts(g);
    free(paths);
    free(k);
    free(p.entry);
}

/* In the stream protocol a positive length teaches. Zero followed by a length asks, and
 * the row ends before its answer. Compare the same contacts with directions pooled and
 * with excursions retained. IDs are printed one higher so silence can be printed as zero. */
static void stream(const char *mode) {
    Live l = {0}, pooled = {.unoriented = true};
    bool trace = !strcmp(mode, "trace"), cut = !strcmp(mode, "cut"), one = !strcmp(mode, "one");
    if (strcmp(mode, "original")) {
        if (!trace && !cut && !one && strcmp(mode, "learn")) refuse("stream [learn|original|trace|cut|one]");
        live_preserve(&l, one, cut);
        live_preserve(&pooled, one, cut);
    }
    size_t len, cap = 0, *x = NULL;
    int rc;
    while ((rc = scanf("%zu", &len)) == 1) {
        bool ask = !len;
        if (ask && (scanf("%zu", &len) != 1 || !len)) refuse("a query needs a passage");
        x = room_for(x, &cap, len, sizeof *x);
        for (size_t i = 0; i < len; i++)
            if (scanf("%zu", x+i) != 1 || x[i] == NONE) refuse("a short passage or unnamed port");
        if (ask) {
            LiveTrace t;
            Reply r = live_trace(&l, x, len, true, trace ? &t : NULL), u = live_ask(&pooled, x, len, true), v = live_ask(&l, x, len, false);
            if (trace) fprintf(stderr, "depth=%zu wins=%zu losses=%zu cut=%zu retained=%zu pairs=%zu promoted=%zu of %zu\n",
                t.depth, t.wins, t.losses, t.cut, t.retained, t.pairs, t.promoted, t.receivers);
            size_t ans[] = {r.say, u.say, v.say, r.close, v.close};
            for (size_t j = 0; j < sizeof ans/sizeof *ans; j++)
                printf("%s%zu", j ? " " : "", ans[j] == NONE ? 0 : ans[j]+1);
            puts("");
        } else {
            live_hear(&l, x, len);
            live_hear(&pooled, x, len);
        }
    }
    if (rc != EOF) refuse("expected a passage length");
    live_free(&l);
    live_free(&pooled);
    free(x);
}

/* All octets, including whitespace. Score before updating, in four fresh runs.
 * One port per possible octet is allocated before the first prediction in every arm. */
static unsigned char *passage(size_t *count) {
    size_t n = 0, cap = 0;
    unsigned char *x = NULL;
    int ch;
    while ((ch = getchar()) != EOF) {
        x = room_for(x, &cap, n+1, sizeof *x);
        x[n++] = (unsigned char)ch;
    }
    if (n < 2 || ferror(stdin)) refuse("a passage needs at least two letters");
    *count = n;
    return x;
}

static void print_byte(size_t y) {
    if (y < 32 || y > 126 || y == '\\') printf("\\x%02zx", y);
    else putchar((int)y);
}

static void bytes(bool write) {
    size_t n;
    unsigned char *x = passage(&n);
    const char *name[] = {"simplex", "recency", "pooled", "oriented"};
    for (size_t arm = 0; arm < 4; arm++) {
        Relay r;
        relay_init(&r);
        r.recency = arm == 1;
        r.live.unoriented = arm == 2;
        Simplex *s = &r.medium;
        for (size_t i = 0; i <= UCHAR_MAX; i++) simplex_ensure_port(s, i);
        size_t bits = 0, fresh = 0, cost = 0, zeros = 0;
        bool pair[UCHAR_MAX+1][UCHAR_MAX+1] = {0};
        for (size_t i = 0; i < n; i++) {
            if (arm) relay_step(&r, x[i]);
            else simplex_step(s, x[i]);
            if (i >= n/2) {
                /* One extra unit per port gives a normalised price even at a zero share. */
                size_t price = hold_lg(s->wave + s->n_ports) - hold_lg(s->heard_flow + 1);
                HELD_ADD(&bits, bits, price, "coded bits");
                zeros += !s->heard_flow;
                if (!pair[x[i-1]][x[i]]) fresh++, cost += price;
            } else if (i) pair[x[i-1]][x[i]] = true;
        }
        printf("%s %zu bytes %zu millibits, %zu pairs absent from first half %zu millibits, %zu zeros\n", name[arm],
            n-n/2, (product(bits, 1000)/(n-n/2)) >> HOLD_FRACTION, fresh, fresh ? (product(cost, 1000)/fresh) >> HOLD_FRACTION : 0, zeros);
        if (write) {
            printf("%s writes ", name[arm]);
            for (size_t i = 0; i < 160; i++) {
                size_t y = arm ? relay_step(&r, NONE) : simplex_step(s, NONE);
                print_byte(y);
            }
            puts("");
        }
        fflush(stdout);
        relay_free(&r);
    }
    free(x);
}

/* Label zero is an unclamped read. A positive label is a port plus one.
 * SIZE_MAX on a boundary discards all unchosen coefficients irreversibly. */
static void compare_stream(Card *card) {
    size_t t, d;
    if (scanf("%zu%zu", &t, &d) != 2) refuse("a comparison chart");
    Comparisons c;
    comparisons_init(&c, transport_chart(t,d), card);
    size_t *x = nought(product(t,d),sizeof *x), label;
    int rc;
    while ((rc = scanf("%zu", &label)) == 1) {
        if (label == NONE) { comparisons_detach(&c); continue; }
        for (size_t i = 0; i < t*d; i++) if (scanf("%zu", x+i) != 1) refuse("a short turn");
        Verdict v = comparisons_read(&c,x);
        printf("%zu %zu %zu %zu %zu\n",v.winner,v.next,v.potential,v.wins,v.defeats);
        if (label) comparisons_hear(&c,label-1);
    }
    if (rc != EOF) refuse("a missing label");
    fprintf(stderr,"comparisons: turns=%zu names=%zu edges=%zu width=%zu\n", c.heard,c.n,c.op.edges,c.op.width);
    free(x);
    comparisons_free(&c);
}

static void resolve_stream(bool stationary, bool immediate) {
    size_t t, d, ports;
    if (scanf("%zu%zu%zu", &t, &d, &ports) != 3) refuse("a path and output alphabet");
    Branch b = branch_new(transport_chart(t,d), ports);
    b.stationary = stationary;
    b.immediate = immediate;
    size_t live = b.parent.cells + b.left.cells + b.right.cells;
    live += b.saved.cells + (immediate ? 0 : live);
    size_t *x = nought(t*d, sizeof *x), *tr = nought(b.parent.stages, sizeof *tr);
    size_t label;
    int rc;
    while ((rc = scanf("%zu", &label)) == 1) {
        if (label == NONE) { branch_seal(&b); continue; }
        if (label > ports) refuse("a port past the alphabet");
        for (size_t i = 0; i < t*d; i++) if (scanf("%zu", x+i) != 1) refuse("a short path");
        Reading reading;
        size_t y = branch_step(&b, x, label ? label-1 : NONE, b.sealed ? NULL : &reading, b.sealed ? NULL : tr);
        printf("%zu", y);
        if (!b.sealed) {
            printf(" %zu %zu %zu %zu", reading.parent, reading.child, reading.side, reading.stage);
            for (size_t i = 0; i < b.parent.stages; i++) printf(" %zu", tr[i]);
        }
        puts("");
    }
    if (rc != EOF) refuse("a missing clamp");
    branch_seal(&b);
    size_t kept = b.parent.cells + b.left.cells + b.right.cells;
    printf("policy %zu %zu %zu %zu %zu %zu %zu %zu %zu %zu %zu\n", b.split.wins, b.split.losses,
        b.change, resolution_choice(&b.parent), resolution_choice(&b.left), resolution_choice(&b.right),
        live, kept, b.direction ? 2*t*d : 0, (size_t)branch_separate(&b,0), (size_t)branch_separate(&b,1));
    free(x);
    free(tr);
    branch_free(&b);
}

static void ages(bool write) {
    size_t n;
    unsigned char *x = passage(&n);
    const char *name[] = {"global","short","open","retained"};
    for (size_t arm = 0; arm < 4; arm++) {
        Recall r;
        recall_init(&r,UCHAR_MAX+1);
        r.global = arm == 0;
        r.recent_only = arm == 1;
        r.open = arm == 2;
        size_t bits = 0, base = 0, fresh = 0, cost = 0, prior = 0, zeros = 0;
        bool pair[UCHAR_MAX+1][UCHAR_MAX+1] = {0};
        for (size_t i = 0; i < n; i++) {
            recall_step(&r,x[i]);
            if (i >= n/2) {
                size_t a = hold_lg(r.medium.wave + r.ports) - hold_lg(r.baseline+1);
                size_t b = hold_lg(r.medium.wave + r.ports) - hold_lg(r.price+1);
                HELD_ADD(&base, base, a, "original bits");
                HELD_ADD(&bits, bits, b, "retained bits");
                zeros += !r.price;
                if (!pair[x[i-1]][x[i]]) fresh++, cost += b, prior += a;
            } else if (i) pair[x[i-1]][x[i]] = true;
        }
        printf("%s %zu bytes %zu -> %zu mb, %zu absent %zu -> %zu mb, %zu zeros, %zu moves, depth %zu age-bits %zu laws %zu cells %zu\n",
            name[arm], n-n/2, product(base,1000)/(n-n/2) >> HOLD_FRACTION, product(bits,1000)/(n-n/2) >> HOLD_FRACTION,
            fresh, fresh ? product(prior,1000)/fresh >> HOLD_FRACTION : 0, fresh ? product(cost,1000)/fresh >> HOLD_FRACTION : 0,
            zeros, r.moved, r.deepest, r.farthest, r.rules, r.cells);
        if (write) {
            printf("%s writes ", name[arm]);
            for (size_t i = 0; i < 160; i++) {
                size_t y = recall_step(&r,NONE);
                print_byte(y);
            }
            puts("");
        }
        fflush(stdout);
        recall_free(&r);
    }
    free(x);
}

int main(int argc, char **argv) {
    if (argc >= 2 && !strcmp(argv[1], "ages")) {
        if (argc > 3 || (argc == 3 && strcmp(argv[2], "write"))) refuse("usage: transport ages [write]");
        ages(argc == 3);
        return 0;
    }
    if (argc >= 2 && !strcmp(argv[1], "resolve")) {
        bool stationary = argc == 3 && !strcmp(argv[2], "stationary");
        bool immediate = argc == 3 && !strcmp(argv[2], "immediate");
        if (argc != 2 && !stationary && !immediate) refuse("usage: transport resolve [stationary|immediate]");
        resolve_stream(stationary, immediate);
        return 0;
    }
    if (argc >= 2 && !strcmp(argv[1], "bytes")) {
        if (argc > 3 || (argc == 3 && strcmp(argv[2], "write"))) refuse("usage: transport bytes [write]");
        bytes(argc == 3);
        return 0;
    }
    if ((argc == 2 || argc == 3) && !strcmp(argv[1], "stream")) { stream(argc == 3 ? argv[2] : "learn"); return 0; }
    const char *why = NULL;
    if (argc >= 2 && !strcmp(argv[1], "compare")) {
        if (argc == 2) { compare_stream(NULL); return 0; }
        if (argc != 3 || (strcmp(argv[2],"card") && strcmp(argv[2],"card=here"))) refuse("usage: transport compare [card|card=here]");
        Card *device = !strcmp(argv[2],"card") ? card_open(&why) : card_here();
        if (!device) refuse(why);
        card_load(device, "transport", transport_lanes);
        compare_stream(device);
        card_close(device);
        return 0;
    }
    bool gpu = false, run = false;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "card") == 0) gpu = true;
        else if (strcmp(argv[i], "panel") == 0) run = true;
        else if (strcmp(argv[i], "card=here")) refuse("usage: transport [card|card=here] [panel] | stream [mode] | resolve [stationary|immediate] | bytes [write] | ages [write]");
    }
    Card *card = gpu ? card_open(&why) : card_here();
    if (!card) refuse(why);
    card_load(card, "transport", transport_lanes);
    if (run) panel(card);
    else check(card);
    card_close(card);
}
