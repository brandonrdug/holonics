/* The ordered-contact probe. build/transport [card|card=here] [panel < paths], stream, or bytes [write].
 * Each fold starts empty. Labels are accessed only on a return or after a prediction. */
#include "transport/voice.h"
#include "holarchy/actions.h"
#include "transport/hearing.h"
#include "transport/cohort.h"
#include "transport/relation.h"
#include "transport/alignment.h"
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

/* An interior winner several scale changes above the other figure has
 * no exit of its own. The observed exit must keep its weight. */
static void exit_check(void) {
    /* Six simultaneous shares among nine registered readers. Counting
     * all nine for each state would put the second reader's last share
     * in slot 5, overwriting an existing upper lending. */
    Knower ks[9] = {0};
    ks[6].beside = ks[7].beside = true;
    Holarchy h = {.knower=ks, .n_knowers=9, .n_lending=6};
    size_t old = SIMPLEX_TOLD-1;
    for (size_t k = 0; k < 3; k++) for (size_t j = 6; j < 8; j++) {
        size_t slot = holarchy_share_slot(&h,j,k);
        if (slot >= old || slot < 6 || holarchy_share_owner(&h,slot) != j)
            refuse("a sharing state overlaps another column");
        old = slot;
    }
    size_t name = 2, count = 1, scale = (size_t)1 << HOLD_FRACTION;
    Figure f[2] = {{.after={.len=1, .sym=&name, .n=&count}}, {0}};
    Rings r = {.figure=f, .n_figure=2, .kinds=2}; /* a figure nothing has followed sets no scale: her rule */
    size_t state[4] = {scale*scale,3,scale*scale,0};
    size_t out[3] = {0};
    if (rings_exits(&r,state,2,out,3) != scale || out[name] != scale) refuse("a silent figure swallowed the exit");
    f[1].then = 1;
    out[name] = 0;
    if (rings_exits(&r,state,2,out,3) || out[name]) refuse("an observed continuation was ignored");
    f[0].after.len = f[1].then = 0;
    if (rings_exits(&r,state,2,out,3)) refuse("no exits observed");
    Simplex m;
    simplex_init(&m,NULL);
    for (size_t i = 0; i < 100; i++) simplex_step(&m,i%2);
    size_t p = m.port_of[0], share = scale/2, last = m.wave;
    for (size_t i = 0; i < 8; i++) {
        simplex_reset_wave(&m);
        simplex_lend_share(&m,0,&p,&share,1);
        simplex_flow(&m);
        if (!m.flow[m.port_of[1]] || !m.lent[0].held || m.lent[0].held >= last)
            refuse("a false claim kept the whole wave");
        last = m.lent[0].held;
        simplex_step(&m,1);
    }
    Tube prior[SPAN_PLACES+1];
    memcpy(prior,m.lent_tubes[0],sizeof prior);
    simplex_reset_wave(&m);
    simplex_lend_share(&m,0,&p,&share,1);
    simplex_hold_share(&m,0);
    simplex_flow(&m);
    if (m.lent[0].held != m.wave/2 || !m.flow[m.port_of[1]]) refuse("a paid fraction was repriced");
    simplex_step(&m,0);
    if (memcmp(prior,m.lent_tubes[0],sizeof prior)) refuse("the same return trained a second price");
    simplex_reset_wave(&m);
    simplex_lend_share(&m,0,&p,&share,1);
    simplex_flow(&m);
    if (m.lent[0].held >= m.wave/2) refuse("a paid fraction escaped its moment");
    simplex_free(&m);

    for (size_t wave = 1; wave <= 37; wave++) for (size_t x = 0; x <= wave; x++) {
        for (size_t p = 1; p < scale; p += 613) {
            size_t s = exposure_share(p,x,wave);
            size_t got = s*wave + (scale-s)*x;
            if (p*wave <= scale*x ? s != 0 : got > p*wave || p*wave-got >= wave-x)
                refuse("a return spent more than the missing share");
        }
    }
    if (exposure_share(scale-1,0,SIZE_MAX) != scale-1 ||
        exposure_share(scale-1,SIZE_MAX,SIZE_MAX)) refuse("a wide exposure");
}

/* The earlier 'a' is either a complete unit or the beginning of 'ab'.
 * The upper waves on (a,ab,b) are (30,10,60) and (20,5,75).
 * At 'a', P(next a) = .30*.40/.40 and Q(next a) = .20*.25/.25.
 * The unlisted b receives the exact remainder. */
static void paired_check(void) {
    Spelling nodes[] = {{.kid_len=2}, {.sym=0,.kid_off=2,.kid_len=1}, {.sym=1}, {.parent=1,.sym=1}};
    size_t kid[] = {1,2,3}, names[] = {1,3,2}, through[] = {0,2,1,1}, ended[] = {0,1,1,1};
    Level l = {.runs={.node=nodes,.n_nodes=4,.kid=kid,.n_kid=3}, .unit_node=names,.n_units=3};
    Holarchy h = {.lv=&l, .through=through, .ended=ended, .counted_cap=4, .units=3};
    size_t k = (size_t)1 << HOLD_FRACTION, scale[3];
    Saying s = {0};
    saying_clear(&s,100);
    saying_pair(&s,&h,0,30,20);
    saying_pair(&s,&h,1,10,5);
    if (!saying_change(&s,&h,0,scale,3) || scale[0] != k*25/40 || scale[1] != k*75/60 || scale[2] != k)
        refuse("the whole upper wave at its first letter");
    if (!saying_change(&s,&h,1,scale,3) || scale[0] != k*2/3 || scale[1] != k*8/7)
        refuse("the two exits from a spelling");
    saying_pair(&s,&h,0,30,30);
    saying_pair(&s,&h,1,10,10);
    for (size_t i = 0; i < 4; i++)
        if (saying_change(&s,&h,i,scale,3)) refuse("a neutral wave moved the lower one");
    saying_free(&s);
}

/* Three possible spellings share two beginnings. Choose the less
 * frequent beginning and check that it carries its own continuation. */
static void onset_check(void) {
    Holarchy h;
    holarchy_init(&h,2);
    Registers r;
    holarchy_registers_init(&r,&h);
    r.kinds = 8, r.grouped = r.paths = r.any = r.continue_path = r.earned = r.conditional = true;
    Knower a = holarchy_registers(&r);
    a.enter(a.self,0);
    for (size_t j = 0; j < 8; j++) simplex_ensure_port(&h.lv[0].m,j);
    Runs *t = &h.lv[0].runs;
    size_t first = runs_child(t,0,1,NONE), second = runs_child(t,0,2,NONE);
    size_t a1 = runs_child(t,first,3,NONE), a2 = runs_child(t,first,4,NONE);
    size_t b = runs_child(t,second,5,NONE);
    size_t k = runs_child(&r.links,0,8,0);
    (void)runs_child(&r.links,k,a1,30);
    (void)runs_child(&r.links,k,a2,20);
    (void)runs_child(&r.links,k,b,25);
    r.visits = nought_for(NULL,&r.visits_cap,k+1,sizeof *r.visits);
    r.visits[k] = 100;
    Reach *g = r.reach;
    g->branches = k, g->hub = r.kinds+a1, g->hits = 30, g->tries = 100;
    size_t share[8],state,rate = exposure_rate(75,100);
    if (!a.says(a.self,share,8,&state) || share[1] != rate*50/75 || share[1]+share[2] != rate)
        refuse("the openings spent a different share");
    size_t retained = r.onset[2].posterior;
    a.heed(a.self,2);
    if (g->hub != r.kinds+b || g->hub_at != 1 || g->branches || !retained ||
        !a.says(a.self,share,8,&state) || share[5] != retained)
        refuse("the chosen opening lost its continuation");
    holarchy_registers_free(&r);
    holarchy_free(&h);
}

/* Only derived labels differ. Compare the choices, fresh insertions
 * and saved bytes, then reload over a different indexed tree. */
static void column_check(void) {
    Exposure a = {0}, b = {0};
    runs_column(&b.address);
    for (size_t i = 0; i < 8192; i++) {
        size_t key[] = {i % 3 ? i*97 % 251 : SIZE_MAX-i%5, (i/3)%23, (i/97)%31};
        size_t x,y,hit = (i/3)%2;
        if (i%29 == 0) runs_drop_column(&b.address);
        if (i%7 == 0 || i == 8191) runs_column(&b.address);
        size_t old = exposure(&a,key,3,hit,&x), next = exposure(&b,key,3,hit,&y);
        if (x != y || old != next || a.address.n_nodes != b.address.n_nodes)
            refuse("a changed ordered search");
        for (size_t at = 0; at < 3; at++)
            if (runs_find(&a.address,0,key[at]) != runs_find(&b.address,0,key[at]))
                refuse("a different address in search order");
    }
    FILE *left = tmpfile(), *right = tmpfile();
    if (!left || !right || !b.address.symbols) refuse("a missing search comparison");
    exposure_io(&(Io){left,true},&a), exposure_io(&(Io){right,true},&b);
    rewind(left), rewind(right);
    for (;;) {
        int x = getc(left), y = getc(right);
        if (x != y || ferror(left) || ferror(right)) refuse("a changed saved exposure");
        if (x == EOF) break;
    }
    size_t added = 10000;
    (void)exposure(&b,&added,1,1,NULL);
    if (runs_find(&b.address,0,added) == NONE) refuse("a missing insertion");
    rewind(left);
    exposure_io(&(Io){left,false},&b);
    if (b.address.symbols || b.address.symbol_cap) refuse("an index from a later state");
    runs_column(&b.address);
    if (runs_find(&b.address,0,added) != NONE) refuse("a future label after reloading");
    fclose(left), fclose(right);
    exposure_free(&a), exposure_free(&b);
}

static void boundary_check(void) {
    enum { K=5, PAIRS=K*K, TRIPLES=K*PAIRS };
    size_t pair[PAIRS] = {0}, tri[TRIPLES] = {0}, mirror[TRIPLES] = {0};
    bool prior[K] = {0};
    size_t left = 0, right = 1, mark = 2, rival = 3, third = 4;
    pair[left*K+left] = 12, pair[right*K+right] = 14;
    tri[(mark*K+left)*K+left] = 10;
    tri[(left*K+left)*K+mark] = 9;
    tri[(mark*K+right)*K+right] = 14;
    tri[(right*K+right)*K+mark] = 13;
    /* Lower counts seven and thirteen. Even after the larger
     * leaves, seven can pay the five places of twenty. */
    if (exposure_rest(K,pair,tri,NULL) != mark) refuse("a lost common boundary");
    for (size_t i = 0; i < K; i++) for (size_t j = 0; j < K; j++) for (size_t k = 0; k < K; k++)
        mirror[(k*K+j)*K+i] = tri[(i*K+j)*K+k];
    if (exposure_rest(K,pair,mirror,NULL) != mark) refuse("a directional boundary");
    /* The rival can close twice or never. An exact tie against
     * its largest possibility cannot introduce a new boundary. */
    pair[third*K+third] = 4;
    tri[(rival*K+third)*K+third] = tri[(third*K+third)*K+rival] = 2;
    if (exposure_rest(K,pair,tri,prior) != NONE) refuse("a boundary on an upper tie");
    prior[mark] = true;
    if (exposure_rest(K,pair,tri,prior) != mark) refuse("a supported boundary lost");
    /* The same two are now certain. Retention also needs a
     * strict excess over what the others can guarantee. */
    pair[third*K+third] = 2;
    if (exposure_rest(K,pair,tri,prior) != NONE) refuse("a boundary kept on a lower tie");
    if (exposure_rest(1,(size_t[]){SIZE_MAX},(size_t[]){SIZE_MAX},NULL) != NONE)
        refuse("a single constant marked itself");
}

static void prior_check(void) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    size_t proposals[] = {1,one/4,one/2,one-1};
    for (size_t i = 0; i < sizeof proposals/sizeof *proposals; i++) {
        size_t p = proposals[i];
        for (size_t a = 0; a < 32; a++) for (size_t b = 0; b < 32; b++) {
            size_t n = a+b+2, k = a*one+p+p;
            size_t x = exposure_prior((Tube){a,b},p), y = exposure_prior((Tube){b,a},one-p);
            size_t raw = k/n, other = (n*one-k)/n;
            if (x != (raw ? raw : 1) || y != (other ? other : 1) ||
                raw+other+(k%n!=0) != one || (a >= b+2 && x < one/2) ||
                (p == one/2 && x != exposure_rate(a,a+b))) refuse("a review erased its observations");
        }
    }
    if (exposure_prior((Tube){SIZE_MAX-2,0},one-1) != one-1)
        refuse("the largest contact lost its complement");
}

static void recycled_check(void) {
    Holarchy h;
    holarchy_init(&h,2);
    Registers r;
    holarchy_registers_init(&r,&h);
    r.kinds = 8;
    (void)holarchy_registers(&r);
    Runs *tree = &h.lv[0].runs;
    for (size_t j = 0; j < 40; j++) (void)runs_child(tree,0,j,NONE);
    size_t middle = runs_child(tree,1,4,NONE), end = runs_child(tree,middle,5,NONE);
    h.lv[0].at = 1; /* the surviving prefix */
    r.unit_cap = h.counted_cap = tree->n_nodes;
    r.unit_n = nought(r.unit_cap,sizeof(size_t)), r.unit_seen = nought(r.unit_cap,sizeof(bool));
    h.through = nought(h.counted_cap,sizeof(size_t)), h.ended = nought(h.counted_cap,sizeof(size_t));
    h.units = r.n_units = 14;
    h.through[1] = 11;
    h.ended[1] = r.unit_n[1] = 2;
    h.through[40] = h.ended[40] = r.unit_n[40] = 3;
    h.through[middle] = h.through[end] = h.ended[end] = r.unit_n[end] = 9;
    for (size_t i = 0; i < 384; i++) simplex_step(&h.lv[0].m,(i*i+i/7)%8);
    simplex_ensure_port(&h.lv[1].m,2);
    UnitAge u = {.h=&h};
    Knower upper = unit_age_above(&u), lower = unit_age_knower(&u);
    upper.hear(upper.self,2);
    if (!u.n) refuse("no live visit before compaction");
    size_t key = r.kinds+end;
    (void)runs_child(&r.seconds,0,key,1);
    (void)runs_child(&r.cross,0,key,1);
    (void)runs_child(&r.links,0,key,1);
    (void)exposure(&r.role,&key,1,1,NULL);
    (void)exposure(&r.condition,&key,1,1,NULL);
    holarchy_compact(&h,h.lv[0].m.n_v);
    if (h.spelling_epoch || r.seconds.n_nodes != 2) refuse("a harmless compact lost evidence");
    holarchy_compact(&h,16);
    if (!h.spelling_epoch || !tree->n_gone) refuse("the test did not retire a spelling");
    size_t recycled = runs_child(tree,0,88,NONE);
    if (recycled != end || r.seconds.n_nodes != 1 || r.cross.n_nodes != 1 || r.links.n_nodes != 1)
        refuse("reused spelling with a prior identity");
    if (h.units != 2 || h.through[1] != 2 || h.ended[1] != 2 || r.n_units != 2 ||
        h.through[middle] || h.ended[recycled] || !r.unit_seen[1] || r.unit_seen[recycled])
        refuse("retired spelling mass remained at a prefix");
    if (r.role.address.n_nodes != 1 || r.condition.address.n_nodes != 1 ||
        exposure(&r.role,&key,1,NONE,NULL) != exposure_rate(1,1))
        refuse("a surviving rate was not independent of the old address");
    size_t state = 0, tilt[8] = {0};
    if (lower.says(lower.self,tilt,8,&state) || u.n || u.step) refuse("a recycled port inherited a visit");
    unit_age_free(&u);
    holarchy_registers_free(&r);
    holarchy_free(&h);
}

/* A live prefix two levels up needs both parts of the unit it names.
 * A sibling that leaves in this very pass should keep neither part. */
static void parts_check(void) {
    Holarchy h;
    holarchy_init(&h,4);
    Level *a = h.lv, *b = a+1, *c = b+1;
    a->n_units = a->unit_cap = 4, b->n_units = b->unit_cap = 2;
    a->unit_node = nought(a->unit_cap,sizeof *a->unit_node);
    b->unit_node = nought(b->unit_cap,sizeof *b->unit_node);
    for (size_t i = 0; i < a->n_units; i++) {
        a->unit_node[i] = runs_child(&a->runs,0,i+1,i);
        simplex_ensure_port(&b->m,i);
    }
    for (size_t i = 0; i < b->n_units; i++) {
        size_t start = runs_child(&b->runs,0,2*i,NONE);
        b->unit_node[i] = runs_child(&b->runs,start,2*i+1,i);
        simplex_ensure_port(&c->m,i);
    }
    c->at = runs_child(&c->runs,0,0,NONE);
    for (size_t pass = 0; pass < 2; pass++) {
        for (size_t i = 0; i < 384; i++) simplex_step(&a->m,(i*i+i/7)%8);
        if (a->m.n_v <= 16) refuse("too little pressure on the runs");
        holarchy_compact(&h,16);
        size_t parts[2] = {NONE,NONE};
        if (!pass && (holarchy_spell(&h,1,0,parts,2) != 2 || parts[0] || parts[1] != 1 ||
                      !a->unit_node[0] || !a->unit_node[1]))
            refuse("an upper run lost a lower spelling");
        if (a->n_unit_gone != (pass ? 4 : 2) || b->n_unit_gone != (pass ? 2 : 1) ||
            a->unit_node[2] || a->unit_node[3] || b->unit_node[1])
            refuse("a retired run kept a spelling");
        c->at = 0;
    }
    holarchy_free(&h);
}

/* A peer sees an unlabelled turn, then its continuation, on the very
 * same interface used by the rings. A question cannot update an edge.
 * The amount it gives the winner comes out of the earlier grant. */
static void hearing_check(Card *card) {
    Hearing h;
    TurnReader a = hearing_init(&h,4,NULL);
    h.card = card; /* the image is already loaded by the caller */
    Met turn[16] = {0};
    for (size_t j = 0; j < 120; j++) {
        for (size_t k = 0; k < 16; k++) turn[k].kind = (k+j)%2;
        (void)a.read(a.self,turn,16,2,true);
        a.answer(a.self,4+j%2,5-j%2,true);
    }
    if (!preserve(h.pooled)) refuse("the receiver did not earn its share");
    hearing_detach(&h);
    for (size_t j = 0; j < 2; j++) {
        for (size_t k = 0; k < 16; k++) turn[k].kind = (k+j)%2;
        (void)a.read(a.self,turn,16,2,false);
        size_t v[6] = {0};
        v[5-j] = 987;
        if (!a.share(a.self,v,6,0) || v[4+j] <= v[5-j] || v[4]+v[5] != 987)
            refuse("the two readers failed to share");
        a.answer(a.self,4+j,NONE,false);
        if (h.fit.heard != 120) refuse("a question taught the reader");
    }
    (void)a.read(a.self,turn,16,2,false);
    h.by[h.grade] = (Evidence){.losses=120};
    size_t v[6] = {[4]=987};
    h.rule = VOTE_FRONTIER;
    if (a.share(a.self,v,6,COMPARISON_UNIT/2) || v[4] != 987) refuse("a concession failed");
    h.rule = VOTE_RESERVE;
    if (!a.share(a.self,v,6,COMPARISON_UNIT/2) || v[4]+v[5] != 987 || v[5] != 987/2)
        refuse("the unsupported part was not reserved");
    a.answer(a.self,NONE,NONE,false);
    h.rule = VOTE_LOCAL;
    if (!a.read(a.self,turn,16,2,true)) refuse("no blind question on a new clock");
    a.answer(a.self,5,4,true);
    if (h.audition[h.grade].arrivals != 1) refuse("the arrival was counted twice");
    hearing_free(&h);
    /* Off-center border-touching turns under VOTE_COVERAGE: per-label
     * training centroids let consistent() align and clip cleanly on an
     * unconceded tie while hearing_io preserves the centroids whole. */
    Hearing c;
    TurnReader b = hearing_init(&c,4,NULL);
    c.rule = VOTE_COVERAGE;
    Rings stub = {.centred=true};
    c.turns = &stub;
    Met grid[64] = {0};
    for (size_t j = 0; j < 40; j++) {
        memset(grid,0,sizeof grid);
        size_t lbl = 4 + (j & 1);
        for (size_t y = 0; y < 8; y++) {
            grid[y*8 + (lbl == 4 ? 1 : 2)].kind = 2;
            grid[y*8 + (lbl == 4 ? 2 : 3)].kind = 3;
        }
        (void)b.read(b.self,grid,64,8,true);
        b.answer(b.self,lbl,NONE,true);
    }
    if (c.origin_cap < 2 || !c.origin[0].n || !c.origin[1].n) refuse("missing label centroids");
    FILE *tf = tmpfile();
    if (!tf) refuse("a temporary centroid file");
    hearing_io(&(Io){tf,true},&c);
    rewind(tf);
    Hearing d;
    TurnReader dr = hearing_init(&d,4,NULL);
    d.rule = VOTE_COVERAGE, d.turns = &stub;
    hearing_io(&(Io){tf,false},&d);
    fclose(tf);
    if (d.origin_cap != c.origin_cap || memcmp(d.origin,c.origin,c.origin_cap*sizeof *c.origin))
        refuse("hearing_io altered label centroids");
    memset(grid,0,sizeof grid);
    for (size_t y = 0; y < 8; y++) grid[y*8 + 1].kind = 2, grid[y*8 + 2].kind = 3;
    (void)dr.read(dr.self,grid,64,8,false);
    size_t w[6] = {[5]=987};
    if (!dr.share(dr.self,w,6,0) || w[4] != 987 || w[5])
        refuse("off-center border-touching consistent turn was not granted");
    /* Legacy checkpoints loaded without centroids (origin == NULL) must save and reload cleanly. */
    free(d.origin), d.origin = NULL, d.origin_cap = 0;
    tf = tmpfile();
    if (!tf) refuse("a temporary legacy file");
    hearing_io(&(Io){tf,true},&d);
    rewind(tf);
    hearing_io(&(Io){tf,false},&d);
    fclose(tf);
    if (d.origin || d.origin_cap) refuse("legacy save invented centroids");
    hearing_free(&c), hearing_free(&d);
}

static void cohort_check(void) {
    Chart c = transport_chart(8,4);
    Cohorts s;
    cohorts_init(&s,c,false);
    Comparisons old, fresh;
    comparisons_init(&old,c,NULL), comparisons_init(&fresh,c,NULL);
    size_t x[32] = {0};
    while (s.clock < 100 || s.pending) {
        size_t y = s.clock%3;
        for (size_t i = 0; i < 8; i++) x[4*i] = 8+(i==0);
        (void)cohorts_read(&s,x);
        (void)comparisons_read(&old,x);
        cohorts_hear(&s,y), comparisons_hear(&old,y);
    }
    size_t before = s.clock;
    do {
        size_t y = s.clock%4; /* one new name, three old ones */
        for (size_t i = 0; i < 8; i++) x[4*i] = 0, x[4*i+1] = 8+(i==y);
        (void)cohorts_read(&s,x);
        (void)comparisons_read(&fresh,x);
        cohorts_hear(&s,y), comparisons_hear(&fresh,y);
    } while (s.pending);
    if (s.n != 2 || s.transferred != s.clock-before || s.reversed != s.transferred)
        refuse("the disjoint arrival failed to divide");
    for (size_t j = 0; j < 2; j++) {
        const Comparisons *a = cohort_member(&s,j), *b = j ? &fresh : &old;
        if (a->n != b->n || a->work != b->work || a->heard != b->heard ||
            memcmp(a->label,b->label,a->n*sizeof(size_t)) ||
            memcmp(a->weight,b->weight,a->op.width*a->op.edges*sizeof(Ratio)))
            refuse("the displaced corrections were not reversed exactly");
    }
    cohorts_free(&s), comparisons_free(&old), comparisons_free(&fresh);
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

static void exchange_check(void) {
    Exchange e = {0};
    for (size_t i = 0; i < 64; i++) (void)exchange_rate(&e,false,EXCHANGE_EARNED,1);
    size_t q = exchange_rate(&e,true,EXCHANGE_EARNED,NONE);
    if (!q || exchange_rate(&e,true,EXCHANGE_DIRECTED,NONE)) refuse("the unused side was already directed");
    if (exchange_rate(&e,true,EXCHANGE_EARNED,0) != q) refuse("a later outcome changed a past forecast");
    if (!e.test[1].revise || e.test[0].revise || exchange_rate(&e,true,EXCHANGE_EARNED,NONE) ||
        !exchange_rate(&e,false,EXCHANGE_EARNED,NONE)) refuse("a disagreement failed to separate the directions");
    if (!exchange_rate(&e,true,EXCHANGE_POOLED,NONE)) refuse("the shared control was specialised");
    if (e.both.carried != 64 || e.both.missed != 1 || e.test[1].clock.tick != 1)
        refuse("a query advanced a contact clock");
    Exchange shared = {0};
    for (size_t i = 0; i < 64; i++) (void)exchange_rate(&shared,false,EXCHANGE_SHARED_TIME,1);
    (void)exchange_rate(&shared,true,EXCHANGE_SHARED_TIME,0);
    if (shared.test[1].revise || shared.test[1].clock.tick != 65 ||
        shared.side[1].missed != 1 || exchange_rate(&shared,true,EXCHANGE_SHARED_TIME,NONE) == 0)
        refuse("a shared clock changed the local history");
    for (size_t i = 0; i < 4; i++) (void)exchange_rate(&shared,true,EXCHANGE_SHARED_TIME,0);
    if (!shared.test[1].revise || shared.test[0].revise)
        refuse("a shared clock blocked a sustained disagreement");
    /* A refinement can earn a veto even when it never nominates a
     * letter. Read the same price before and on every arrival. */
    Offer parent = {q,true};
    Exchange cold = {0};
    for (size_t i = 0; i < 32; i++) {
        Offer before = exchange_offer(&cold,false,EXCHANGE_EARNED,NONE,parent);
        Offer used = exchange_offer(&cold,false,EXCHANGE_EARNED,0,parent);
        if (before.rate != used.rate || before.ready != used.ready)
            refuse("a new contact changed the quotation it received");
    }
    if (!cold.refine.revise || exchange_offer(&cold,true,EXCHANGE_EARNED,NONE,parent).ready)
        refuse("a failed forecast at a more specific contact");
    for (size_t i = 0; i < 256; i++) (void)exchange_offer(&cold,false,EXCHANGE_EARNED,1,parent);
    if (cold.refine.revise) refuse("a no longer helpful refinement was kept");
}

static void check(Card *card) {
    check_subset();
    exit_check();
    paired_check();
    onset_check();
    exchange_check();
    column_check(), boundary_check(), prior_check(), recycled_check(), parts_check();
    hearing_check(card);
    cohort_check();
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
/* Keys only. The label follows conceptually and enters no address.
 * Print the price of both outcomes even for an unlabelled question. */
static void exposure_stream(void) {
    size_t n, y, unit = (size_t)1 << HOLD_FRACTION;
    if (scanf("%zu", &n) != 1) refuse("a field count");
    Exposure receipt = {0};
    size_t *key = nought(n, sizeof *key);
    int rc;
    while ((rc = scanf("%zu", &y)) == 1) {
        if (y > 2) refuse("a binary observation");
        for (size_t i = 0; i < n; i++) if (scanf("%zu", key+i) != 1) refuse("a short address");
        size_t depth = 0, p = exposure(&receipt, key, n, y ? y-1 : NONE, &depth);
        printf("%zu %zu %zu %zu\n", p,depth,hold_lg(unit)-hold_lg(unit-p),hold_lg(unit)-hold_lg(p));
    }
    if (rc != EOF) refuse("a missing binary observation");
    fprintf(stderr,"exposure: opened=%zu closed=%zu renewed=%zu nodes=%zu\n",
            receipt.opened,receipt.closed,receipt.renewed,receipt.address.n_nodes);
    exposure_free(&receipt);
    free(key);
}

/* A whole turn of binary observations. Zero is an unlabeled question,
 * one and two stand for the two possible outcomes. No answer may be
 * installed before the last forecast of the same turn. */
static void prerequisite_stream(int argc, char **argv) {
    Prerequisites law = {0};
    if (argc == 3 && !strcmp(argv[2],"single")) law.kind = PRIOR_SINGLE;
    else if (argc == 3 && !strcmp(argv[2],"continuous")) law.kind = PRIOR_CONTINUOUS;
    else if (argc == 3 && !strcmp(argv[2],"field")) law.kind = PRIOR_FIELD;
    else if (argc == 3 && !strcmp(argv[2],"events")) law.kind = PRIOR_EVENTS;
    else if (argc == 3 && !strcmp(argv[2],"actions")) law.kind = PRIOR_ACTIONS;
    else if (argc != 2) refuse("usage: transport prerequisites [single|continuous|field|events|actions]");
    bool whole = law.kind == PRIOR_FIELD || law.kind == PRIOR_EVENTS || law.kind == PRIOR_ACTIONS;
    Recent r = {0};
    size_t n, cap = 0;
    Receipt *heard = NULL;
    int rc;
    while ((rc = scanf("%zu",&n)) == 1) {
        heard = room_for(heard,&cap,n+1,sizeof *heard);
        for (size_t j = 0; j < n; j++) {
            Receipt *a = heard+j;
            if (scanf("%zu %zu",&a->address,&a->value) != 2 || a->value > 2)
                refuse("a binary receipt");
            if (j && !!a->value != !!heard->value) refuse("a partially observed turn");
            for (size_t k = 0; k < j; k++)
                if (heard[k].address == a->address) refuse("a repeated address in one turn");
        }
        for (size_t j = 0; j < n; j++) {
            Receipt *a = heard+j;
            a->value = a->value ? a->value-1 : NONE;
            Condition c = prerequisite(&law,&r,a->address,a->value);
            printf("%zu %zu %zu %zu %zu\n",c.offer.rate,(size_t)c.offer.ready,c.gain,
                   whole ? c.fields : c.first == NONE ? 0 : c.first+1,whole ? c.depth : c.second == NONE ? 0 : c.second+1);
        }
        if (n && heard->value != NONE) recent_install(&r,heard,n);
    }
    if (rc != EOF) refuse("a malformed turn");
    fprintf(stderr,"prerequisites: tables=%zu heard=%zu active=%zu\n",law.n,r.tick,r.n);
    free(heard), recent_free(&r), prerequisites_free(&law);
}

static void actions_stream(bool ordered, bool carry) {
    size_t n, ports, y;
    if (scanf("%zu %zu",&n,&ports) != 2) refuse("an action space");
    Actions s;
    actions_init(&s,n,ports);
    s.ordered = ordered, s.carry = carry;
    size_t *x = nought(n,sizeof *x);
    int rc;
    while ((rc = scanf("%zu",&y)) == 1) {
        for (size_t j = 0; j < n; j++)
            if (scanf("%zu",x+j) != 1) refuse("a short action frame");
        ActionReading r = actions_read(&s,x,y ? y-1 : NONE);
        printf("%zu %zu %zu %zu %zu %zu\n",r.state == NONE ? 0 : r.state+1,(size_t)r.status,r.moves,
               r.share,r.interactions,(size_t)r.provisional);
    }
    if (rc != EOF) refuse("a missing action label");
    size_t early = 0, late = 0;
    for (size_t i = 0; i < s.used; i++) {
        Tube e = s.joint[i].ordering;
        size_t h = hold_places(e.carried+e.missed);
        early += e.missed > e.carried && e.missed-e.carried > h;
        late += e.carried > e.missed && e.carried-e.missed > h;
    }
    fprintf(stderr,"actions: frames=%zu edges=%zu maps=%zu tested=%zu right=%zu joint=%zu founded=%zu retired=%zu early=%zu late=%zu\n",
        s.visits,s.edges,s.n,s.tested,s.right,s.used,s.founded,s.retired,early,late);
    free(x), actions_free(&s);
}

static void decimal(const Count *n) {
    size_t cap = count_width(n)+2;
    char *s = nought(cap,1);
    count_decimal(s,cap,n);
    fputs(s,stdout);
    free(s);
}

static void rational_row(const Count *unit, const Pair *a, size_t n) {
    decimal(unit);
    for (size_t i = 0; i < n; i++) {
        putchar(' ');
        if (a[i].back.n) putchar('-');
        decimal(a[i].back.n ? &a[i].back : &a[i].fore);
    }
    puts("");
}

static void read_cells(size_t *x, size_t n) {
    for (size_t j = 0; j < n; j++) if (scanf("%zu",x+j) != 1) refuse("an incomplete observation");
}

static void partition_stream(bool portable, bool coupled) {
    size_t n,m,y;
    if (scanf("%zu%zu",&n,&m) != 2) refuse("a field count and an alphabet");
    Partition r, recent = {0};
    Review test = {0};
    partition_init(&r,m);
    if (coupled) partition_init(&recent,m);
    r.portable = portable;
    size_t *key = nought(n,sizeof *key), *p = nought(m,sizeof *p);
    size_t *q = coupled ? nought(m,sizeof *q) : NULL;
    int rc;
    while ((rc = scanf("%zu",&y)) == 1) {
        if (y == NONE && coupled) {
            test = (Review){0}; /* new clock, both sets of observations stay */
            continue;
        }
        if (y > m) refuse("a return beyond the alphabet");
        read_cells(key,n);
        size_t d = partition_read(&r,key,n,y ? y-1 : NONE,p);
        if (coupled) {
            size_t next = partition_read(&recent,key,n,y ? y-1 : NONE,q);
            if (y ? review_step(&test,p[y-1],q[y-1]) : test.revise) {
                size_t *swap = p; p = q; q = swap;
                d = next;
            }
        }
        printf("%zu",d);
        for (size_t i = 0; i < m; i++) printf(" %zu",p[i]);
        puts("");
    }
    if (rc != EOF) refuse("a missing return");
    if (r.price) fprintf(stderr,"partition: cost=%zu nodes=%zu\n",r.price[0].best,r.policy.address.n_nodes);
    partition_free(&r), partition_free(&recent);
    free(key), free(p), free(q);
}

/* A denominator of zero signals an observation outside support. Otherwise
 * the remaining fields are the signed numerators in the common quotient. */
static void relation_answer(const Relation *r, const size_t *y, const size_t *x, size_t *released) {
    if (r->sealed && relation_ports(r,y,x,released)) {
        putchar('1');
        for (size_t j = 0; j < r->to; j++) printf(" %zu",released[j]);
        puts("");
        return;
    }
    Pair *a = nought(r->to,sizeof *a);
    if (!relation_read(r,y,x,a)) puts("0");
    else {
        rational_row(&r->unit,a,r->to);
        for (size_t i = 0; i < r->to; i++) pair_free(a+i);
    }
    free(a);
}

static void relation_stream(bool witnessed) {
    size_t m,n;
    if (scanf("%zu%zu",&m,&n) != 2) refuse("the two chart widths");
    Relation r;
    relation_init(&r,m,n);
    Corroboration proof = {0};
    size_t *y = nought(m,sizeof *y), *x = nought(n,sizeof *x), *out = nought(n,sizeof *out);
    Ratio *form = nought(n,sizeof *form);
    char op[16];
    while (scanf("%15s",op) == 1) {
        if (!strcmp(op,"hear")) {
            read_cells(y,m), read_cells(x,n);
            if (witnessed) corroborate(&proof,&r,y,x);
            else (void)relation_hear(&r,y,x);
        } else if (!strcmp(op,"read")) {
            read_cells(y,m), relation_answer(&r,y,NULL,out);
        } else if (!strcmp(op,"project")) {
            read_cells(x,n), relation_answer(&r,NULL,x,out);
        } else if (!strcmp(op,"preserves")) {
            for (size_t i = 0; i < n; i++)
                if (scanf("%zu%zu",&form[i].up,&form[i].down) != 2) refuse("a partial covector");
            puts(relation_preserves(&r,form) ? "1" : "0");
        } else if (!strcmp(op,"normal")) {
            Orthogonal p = relation_normal(&r);
            for (size_t j = 0; j < n; j++) rational_row(&p.unit,p.matrix+j*n,n);
            orthogonal_free(&p);
        } else if (!strcmp(op,"rank")) printf("%zu %zu %zu\n",r.rank-r.lost,r.lost,count_width(&r.unit));
        else if (!strcmp(op,"seal")) relation_seal(&r);
        else refuse("unrecognised relation operation");
    }
    corroboration_free(&proof), relation_free(&r);
    free(x), free(y), free(form), free(out);
}

static void align_stream(bool witnessed) {
    size_t m,n;
    if (scanf("%zu%zu",&m,&n) != 2) refuse("the two series widths");
    Alignment s;
    alignment_init(&s,m,n);
    s.witnessed = witnessed;
    Relation fixed = {0};
    size_t *y = nought(m,sizeof *y), *x = nought(n,sizeof *x), *out = nought(n,sizeof *out);
    char op[16];
    while (scanf("%15s",op) == 1) {
        Registration a = alignment_read(&s);
        if (!strcmp(op,"hear")) {
            if (fixed.sealed) refuse("a closed calibration");
            read_cells(y,m), read_cells(x,n);
            alignment_hear(&s,y,x);
        } else if (!strcmp(op,"seal")) {
            if (!alignment_take(&s,&fixed)) refuse("no unique registration");
        } else if (!strcmp(op,"read") || !strcmp(op,"local")) {
            read_cells(y,m);
            if (!strcmp(op,"local") && a.local) relation_answer(a.local,y,NULL,out);
            else if (fixed.sealed) relation_answer(&fixed,y,NULL,out);
            else if (a.span) relation_answer(a.span,y,NULL,out);
            else puts("0");
        } else if (!strcmp(op,"project")) {
            read_cells(x,n);
            if (fixed.sealed) relation_answer(&fixed,NULL,x,out);
            else if (a.span) relation_answer(a.span,NULL,x,out);
            else puts("0");
        } else if (!strcmp(op,"clock")) {
            if (fixed.sealed) refuse("a closed calibration");
            printf("%zu %zu %zu %zu %zu %zu %zu %zu %zu %zu\n",s.ticks,s.starts,a.delay.up,a.delay.down,
                   a.common,a.supported,a.refuted,s.space.rank-s.space.lost,s.space.lost,
                   a.local ? a.local->lost : 0);
        } else refuse("unrecognised alignment operation");
    }
    alignment_free(&s), relation_free(&fixed);
    free(y), free(x), free(out);
}

/* Two sections of a quotient, each seeing the same examples. A change
 * of representation must have saved mistakes before the present turn.
 * The held questions contain no answer, even after the prediction. */
static void sections(void) {
    size_t t,d,label;
    if (scanf("%zu%zu",&t,&d) != 2) refuse("a section chart");
    Chart chart = transport_chart(t,d);
    Comparisons a,b;
    comparisons_init(&a,chart,NULL), comparisons_init(&b,chart,NULL);
    Evidence e = {0};
    size_t *x = nought(product(t,d),sizeof *x);
    int rc;
    while ((rc = scanf("%zu",&label)) == 1) {
        read_cells(x,t*d);
        Verdict u = comparisons_read(&a,x);
        read_cells(x,t*d);
        Verdict v = comparisons_read(&b,x);
        printf("%zu %zu %zu %zu %zu\n",preserve(e) ? v.winner : u.winner,u.winner,v.winner,e.wins,e.losses);
        if (!label) continue;
        witness(&e,v.winner == label-1,u.winner == label-1);
        comparisons_hear(&a,label-1), comparisons_hear(&b,label-1);
    }
    if (rc != EOF) refuse("a missing label");
    free(x);
    comparisons_free(&a), comparisons_free(&b);
}

typedef struct { size_t n, arrivals, hits, false_starts, bits; } EntryScore;

static void record_entry(EntryScore *s, size_t q, bool enters) {
    size_t unit = (size_t)1 << HOLD_FRACTION;
    if (!q || q >= unit) refuse("an entrance with a closed exit");
    s->n++, s->arrivals += enters;
    s->hits += enters && q > unit/2;
    s->false_starts += !enters && q > unit/2;
    size_t price = hold_lg(unit) - hold_lg(enters ? q : unit-q);
    s->bits = hold_sum(s->bits,price,"the entrance price");
}

/* Read a stream with a declared band, in order. Every nonempty
 * interval outside the band offers one binary forecast per symbol.
 * A second, simultaneous reader can see only the current window of the
 * passage. It neither updates the clock nor discloses a previous turn. */
static void entrances(int argc, char **argv) {
    if (argc != 5) refuse("usage: transport entrances FIRST KINDS WINDOW < WORLD");
    size_t first = strtoull(argv[2],NULL,10), kinds = strtoull(argv[3],NULL,10);
    size_t window = strtoull(argv[4],NULL,10);
    if (!window || first > UCHAR_MAX || !kinds || kinds-1 > UCHAR_MAX-first) refuse("an invalid band or window");
    Cadence clocks[] = {{0}, {.relative=true}};
    EntryScore all[3] = {0}, partial[3] = {0};
    Tube by[UCHAR_MAX+1] = {0};
    bool origin = false;
    size_t width = 0, age = 0, x = 0, pre = 0;
    int ch;
    while ((ch = getchar()) != EOF) {
        bool enters = (size_t)ch-first < kinds;
        if (age) {
            Tube *t = by+x;
            size_t p = exposure_rate(t->carried,t->carried+t->missed);
            record_entry(all,p,enters);
            bool missing = !origin || width <= age;
            if (missing) record_entry(partial,p,enters);
            for (size_t j = 0; j < 2; j++) {
                Cadence *c = clocks+j;
                if (missing) {
                    size_t n = width < age ? width : age;
                    size_t cold = cadence(c,n,false,n > 1 ? pre : 0,x,NONE);
                    record_entry(partial+1+j,cold,enters);
                }
                size_t rate = cadence(c,age,origin,pre,x,enters);
                record_entry(all+1+j,rate,enters);
            }
            if (enters) t->carried++;
            else t->missed++;
        }
        pre = age ? x+1 : 0, x = (size_t)ch;
        age = enters ? 0 : age+1, origin |= enters;
        width = width == window ? 1 : width+1;
    }
    if (ferror(stdin) || !all[0].n) refuse("no entrance opportunities");
    const char *names[] = {"cue","meter","cycle"};
    for (size_t k = 0; k < 2; k++) for (size_t j = 0; j < 3; j++) {
        EntryScore u = k ? partial[j] : all[j];
        printf("%s %s n=%zu cost=%zu hit=%zu/%zu false=%zu\n",k ? "partial" : "all",names[j],
               u.n,u.bits >> HOLD_FRACTION,u.hits,u.arrivals,u.false_starts);
    }
    for (size_t j = 0; j < 2; j++) cadence_free(clocks+j);
}

static void cohort_stream(int argc, char **argv) {
    bool centre = false, stationary = false, single = false, inertia = false;
    for (int i = 2; i < argc; i++) {
        if (!strcmp(argv[i],"centre")) centre = true;
        else if (!strcmp(argv[i],"stationary")) stationary = true;
        else if (!strcmp(argv[i],"single")) single = true;
        else if (!strcmp(argv[i],"inertia")) inertia = true;
        else refuse("usage: transport cohort [centre] [inertia] [single|stationary]");
    }
    size_t t,d,y;
    if (scanf("%zu%zu",&t,&d) != 2) refuse("a cohort chart");
    size_t *x = nought(product(t,d),sizeof *x);
    Cohorts s;
    Chart c = transport_chart(t,d);
    cohorts_init(&s,c,centre);
    s.stationary = stationary, s.single = single, s.inertia = inertia;
    int rc;
    while ((rc = scanf("%zu",&y)) == 1) {
        for (size_t i = 0; i < t*d; i++) if (scanf("%zu",x+i) != 1) refuse("a short turn");
        Verdict v = cohorts_read(&s,x);
        printf("%zu %zu %zu %zu %zu\n",v.winner,v.potential,s.selected,s.pending,s.n);
        if (y) {
            size_t before = s.n;
            cohorts_hear(&s,y-1);
            if (before != s.n)
                fprintf(stderr,"split at=%zu graphs=%zu moved=%zu reversed=%zu\n",s.clock,s.n,s.transferred,s.reversed);
        }
    }
    if (rc != EOF) refuse("a missing label");
    fprintf(stderr,"cohort turns=%zu graphs=%zu moved=%zu reversed=%zu reassigned=%zu pending=%zu peak=%zu\n",
        s.clock,s.n,s.transferred,s.reversed,s.reassigned,s.pending,s.peak);
    free(x);
    cohorts_free(&s);
}

static void sheet_stream(int argc, char **argv) {
    enum Grain grain = AGREEMENT;
    bool nearest = false, stationary = false, local = false;
    for (int i = 2; i < argc; i++) {
        if (!strcmp(argv[i],"interaction")) grain = INTERACTION;
        else if (!strcmp(argv[i],"changes")) grain = CHANGES;
        else if (!strcmp(argv[i],"direction")) grain = DIRECTION;
        else if (!strcmp(argv[i],"nearest")) nearest = true;
        else if (!strcmp(argv[i],"stationary")) stationary = true;
        else if (!strcmp(argv[i],"local")) local = true;
        else refuse("usage: transport sheets [interaction|changes|direction] [nearest] [stationary|local]");
    }
    size_t t,d,y;
    if (scanf("%zu%zu",&t,&d) != 2) refuse("a sheet chart");
    size_t *x = nought(product(t,d),sizeof *x);
    Sheets s;
    sheets_init(&s,transport_chart(t,d),NULL,grain,nearest);
    s.stationary = stationary, s.local_only = local;
    int rc;
    while ((rc = scanf("%zu",&y)) == 1) {
        if (y == NONE) { sheets_detach(&s); continue; }
        for (size_t i = 0; i < t*d; i++) if (scanf("%zu",x+i) != 1) refuse("a short turn");
        Verdict v = sheets_read(&s,x);
        printf("%zu %zu %zu %zu %zu\n",v.winner,s.shared.winner,s.local.winner,s.raw,s.n);
        if (y) sheets_hear(&s,y-1);
    }
    if (rc != EOF) refuse("a missing label");
    free(x);
    sheets_free(&s);
}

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
    if (argc >= 2 && !strcmp(argv[1],"partition")) {
        bool coupled = argc == 3 && !strcmp(argv[2],"coupled");
        if (argc > 3 || (argc == 3 && !coupled && strcmp(argv[2],"portable")))
            refuse("usage: transport partition [portable|coupled]");
        partition_stream(argc == 3,coupled);
        return 0;
    }
    if (argc >= 2 && (!strcmp(argv[1], "align") || !strcmp(argv[1], "relation"))) {
        bool witnessed = argc == 3 && !strcmp(argv[2],"witnessed");
        if (argc > 2 && !witnessed) refuse("usage: transport (align|relation) [witnessed]");
        (!strcmp(argv[1],"align") ? align_stream : relation_stream)(witnessed);
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "sections")) { sections(); return 0; }
    if (argc >= 2 && !strcmp(argv[1], "entrances")) { entrances(argc,argv); return 0; }
    if (argc >= 2 && !strcmp(argv[1], "cohort")) { cohort_stream(argc,argv); return 0; }
    if (argc >= 2 && !strcmp(argv[1], "sheets")) { sheet_stream(argc,argv); return 0; }
    if (argc >= 2 && !strcmp(argv[1], "actions")) {
        bool ordered = argc == 3 && !strcmp(argv[2],"ordered");
        bool carry = argc == 3 && !strcmp(argv[2],"carry");
        if (argc != 2 && !ordered && !carry) refuse("usage: transport actions [ordered|carry]");
        actions_stream(ordered || carry,carry);
        return 0;
    }
    if (argc == 2 && !strcmp(argv[1], "exposure")) { exposure_stream(); return 0; }
    if (argc >= 2 && !strcmp(argv[1], "prerequisites")) { prerequisite_stream(argc,argv); return 0; }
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
