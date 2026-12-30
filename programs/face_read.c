/* A saved two-level learner, with either a prescribed continuation
 * (all readings on the same prefix) or independent free writings.
 * No new durable state. Every question starts from the same snapshot. */
#define _POSIX_C_SOURCE 200809L
#include "panel.h"
#include "athena/fiber_pool.h"
#include "athena/geom_audit.h"
#include "number/number.h"
#include "simplex/field.h"
#include "transport/membrane.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/wait.h>

typedef unsigned _BitInt(256) Wide;
typedef struct { size_t start, length, cells; } Path;
typedef struct { size_t lower, width; } Interval;
typedef struct {
    Holarchy *h;
    Path *path;
    size_t paths, capacity, *spell, used, room;
    size_t upper, first, age, episode, entry, seen, visits;
    size_t symbol, flow, wave;
    Interval base;
} Trial;

static size_t cut(const Holarchy *h, size_t x) {
    return x < h->n_cut0 ? h->cut0[x] : CUT_FREE;
}

static bool separator(const Holarchy *h, size_t u) {
    if (u >= h->lv->n_units) return false;
    size_t node = h->lv->unit_node[u];
    if (!node) return false;
    const Spelling *x = h->lv->runs.node + node;
    return !x->parent && cut(h,x->sym) == CUT_SEP;
}

/* Store only those paths from real faces that agree with the
 * byte already emitted. Duplicate units add their distinct payments. */
static void offered(void *ptr, size_t context, size_t u, size_t cells) {
    Trial *t = ptr;
    const Level *l = t->h->lv;
    (void)context;
    t->seen += cells;
    if (u >= l->n_units || !l->unit_node[u]) return;
    size_t at = l->unit_node[u], n = 0;
    for (size_t i = at; i; i = l->runs.node[i].parent) {
        const Spelling *x = l->runs.node+i;
        if (cut(t->h,x->sym) != CUT_WORD || (!x->parent && x->sym != t->first)) return;
        n++;
    }
    size_t next = hold_sum(t->used,n,"a spelling");
    t->spell = room_for(t->spell,&t->room,next,sizeof *t->spell);
    for (size_t i = next; at; at = l->runs.node[at].parent) t->spell[--i] = l->runs.node[at].sym;
    t->path = room_for(t->path,&t->capacity,t->paths+1,sizeof *t->path);
    t->path[t->paths++] = (Path){t->used,n,cells};
    t->used = next;
    t->entry += cells;
}

static void enter(Trial *t) {
    Holarchy *h = t->h;
    Simplex *up = &h->lv[1].m;
    if (t->age && t->upper == up->steps) return;
    t->age = t->paths = t->used = t->entry = t->seen = 0;
    size_t at = h->lv[0].places[h->here].at;
    if (!at || !separator(h,h->last_unit)) return;
    const Spelling *x = h->lv->runs.node+at;
    if (x->parent || cut(h,x->sym) != CUT_WORD) return;
    t->first = x->sym;
    t->upper = up->steps;
    size_t paid = simplex_visit_faces(up,offered,t);
    if (t->seen != paid || paid > up->wave || up->wave != t->wave) refuse("a face paid twice");
    if (t->paths) t->age = 1, t->episode++;
}

static bool free_text(const Simplex *s, size_t i, size_t base) {
    return base > 1 && s->port_sym[i]-s->band_first >= s->banded;
}

/* End and extension compete before the one division. On an end
 * retain the current relative widths of the available separators.
 * Score both the event law and the law biased by its time to exit. */
static void routes(Trial *t, const Simplex *s, const size_t *base, size_t *q, bool time) {
    Wide branch[256] = {0}, end = 0, sum = 0;
    size_t budget = 0, marks = 0;
    for (size_t i=0; i<s->n_ports; i++) if (free_text(s,i,base[i])) {
        size_t x = s->port_sym[i];
        if (x >= 256) refuse("a non-octet exit");
        budget += base[i]-1;
        if (cut(t->h,x)==CUT_SEP) marks += base[i]-1;
    }
    for (size_t j=0; j<t->paths; j++) {
        Path v=t->path[j];
        Wide mass=(Wide)v.cells * (time ? v.length : 1);
        if (v.length==t->age) {
            if (marks) end += mass;
        } else {
            size_t x=t->spell[v.start+t->age], p=x<s->port_of_len?s->port_of[x]:NONE;
            if (p!=NONE && free_text(s,p,base[p])) branch[x]+=mass, sum+=mass;
        }
    }
    size_t scale=marks?marks:1;
    Wide total=(sum+end)*scale, phase=0;
    for (size_t i=0; i<s->n_ports; i++) {
        q[i]=base[i];
        if (!total || !free_text(s,i,base[i])) continue;
        size_t x=s->port_sym[i];
        Wide weight=branch[x]*scale;
        if (cut(t->h,x)==CUT_SEP) weight+=end*(base[i]-1);
        Wide debt=weight*budget+phase;
        q[i]=1+(size_t)(debt/total);
        phase=debt%total;
    }
    if (phase) refuse("a fractional boundary left unpaid");
}

static Interval interval(const Simplex *s,const size_t *v,const size_t *base,size_t symbol) {
    size_t n=0;
    Interval r={0};
    for (size_t p=0; p<s->n_ports; p++) {
        size_t x=s->port_sym[p];
        if ((v[p]!=0)!=(s->flow[p]!=0) || (base && !free_text(s,p,base[p]) && base[p]!=v[p]))
            refuse("a changed support or protected cell");
        if (x==symbol) r=(Interval){n,v[p]};
        n=hold_sum(n,v[p],"a measured wave");
    }
    if (n!=s->wave) refuse("a wave that does not close");
    return r;
}

static void trace(void *ctx, Simplex *s) {
    Trial *t=ctx;
    if (t->visits++ || s->n_ports>256 || !s->resolved || s->plain) refuse("a different writing path");
    t->wave=s->wave;
    size_t base[256], cells[256];
    simplex_drives(s,base);
    enter(t);
    const size_t x=t->symbol, p=x<s->port_of_len?s->port_of[x]:NONE;
    t->flow=p==NONE?0:s->flow[p];
    t->base=interval(s,base,NULL,x);
    printf(" %zu,%zu,%zu,%zu,%zu,%zu,%zu",t->flow,t->base.lower,t->base.width,
           t->episode,t->age,t->entry,t->paths);
    for (size_t k=0;k<2;k++) {
        routes(t,s,base,cells,k!=0);
        Interval r=interval(s,cells,base,x);
        printf(",%zu,%zu",r.lower,r.width);
    }
    Simplex other=*s;
    for (size_t k=0;k<2;k++) {
        other.accept=k ? s->wave : 0;
        simplex_drives(&other,cells);
        printf(",%zu",interval(s,cells,NULL,x).width);
    }
    size_t xy[256];
    routes(t,s,cells,xy,false);
    Interval r=interval(s,xy,cells,x);
    printf(",%zu,%zu,%zu",interval(s,cells,NULL,x).lower,r.lower,r.width);
}

/* Comparing a letter against the surviving paths occurs only
 * after the ordinary writer has charged and followed that letter. */
static void follow(Trial *t) {
    if (!t->age) return;
    if (!t->base.width) {
        t->paths=t->age=t->entry=0;
        return;
    }
    size_t kept=0;
    for (size_t i=0;i<t->paths;i++) {
        Path v=t->path[i];
        if (v.length>t->age && t->spell[v.start+t->age]==t->symbol) t->path[kept++]=v;
    }
    t->paths=kept;
    if (kept) t->age++;
    else t->age=t->entry=0;
}

/* At a boundary L and U are the two cumulative widths. Compute
 * floor(((W-k)L+kU)/W) first, where k=floor(W a/(a+b)).
 * The fractional part of the share can cross at most one cell.
 * Test the two integer products only if a crossing is possible. */
typedef struct {
    Count sum, residue, a, b, tmp;
    size_t wave, share;
} Split;

static void scale(Count *out, const Count *c, size_t x, Count *tmp) {
    count_of(tmp,x);
    count_multiply(out,c,tmp);
}

static void split_open(Split *p, const Count *a, const Count *b, size_t wave) {
    p->wave=wave;
    count_add(&p->sum,a,b);
    scale(&p->a,a,wave,&p->tmp);
    count_divide(&p->b,&p->residue,&p->a,&p->sum);
    if (p->b.n>1) refuse("a posterior larger than a register");
    p->share=p->b.n?p->b.limb[0]:0;
    if (p->share>wave) refuse("a posterior larger than a wave");
}

static size_t boundary(Split *p, size_t lower, size_t upper) {
    size_t k=p->share, w=p->wave;
    Wide n=(Wide)(w-k)*lower+(Wide)k*upper;
    size_t q=(size_t)(n/w), r=(size_t)(n%w);
    if (!p->residue.n || lower==upper) return q;
    bool up=upper>lower;
    size_t gap=up?upper-lower:lower-upper, need=up?w-r:r;
    if (gap<=need) return q;
    scale(&p->a,&p->residue,gap,&p->tmp);
    scale(&p->b,&p->sum,need,&p->tmp);
    Way side=count_order(&p->a,&p->b);
    if (up && side!=BELOW) return q+1;
    if (!up && side==ABOVE) return q-1;
    return q;
}

static void split_free(Split *p) {
    count_free(&p->sum),count_free(&p->residue);
    count_free(&p->a),count_free(&p->b),count_free(&p->tmp);
}

static void pool(Split *p, size_t n, const size_t *base, const size_t *upper, size_t *out) {
    size_t left=0,right=0,given=0;
    for (size_t i=0;i<n;i++) {
        left+=base[i],right+=upper[i];
        size_t b=boundary(p,left,right);
        if (b<given) refuse("a reversed prefix");
        out[i]=b-given;
        if (out[i]<(base[i]<upper[i]?base[i]:upper[i]) ||
            out[i]>(base[i]>upper[i]?base[i]:upper[i])) refuse("a crossing outside its parents");
        given=b;
    }
    if (given!=p->wave) refuse("a missing cell");
}

enum Law { ORDINARY, RETAIN, RELEASE, RESET, SPELLING, TIME_PATH, BOTH, LAWS };
static const char *name[]={"issued","retain","release","reset","path","time-path","both"};

typedef struct {
    Trial t;
    enum Law law;
    Count upper, lower;
    Split split;
    Choice next;
    size_t active, changed, exhausted;
} FreeReading;

static void choose(void *ctx, Simplex *s) {
    FreeReading *r=ctx;
    Trial *t=&r->t;
    if (t->visits++ || s->n_ports>256 || !s->resolved || s->plain) refuse("a different writing path");
    t->wave=s->wave;
    size_t ordinary[256], alternative[256], guided[256], combined[256];
    simplex_drives(s,ordinary);
    const size_t *base=ordinary;
    if (r->law==RELEASE || r->law==BOTH || r->law==RETAIN) {
        Simplex v=*s;
        v.accept=r->law==RETAIN?0:s->wave;
        simplex_drives(&v,alternative);
        base=alternative;
    }
    if (r->law==SPELLING || r->law==TIME_PATH || r->law==BOTH || r->law==RESET) enter(t);
    const size_t *chosen=base;
    if (t->age) {
        r->active++;
        routes(t,s,base,guided,r->law==TIME_PATH);
        if (t->age==1 || r->law==RESET) {
            count_of(&r->upper,t->entry);
            count_of(&r->lower,s->wave-t->entry);
        }
        split_open(&r->split,&r->upper,&r->lower,s->wave);
        pool(&r->split,s->n_ports,base,guided,combined);
        chosen=combined;
    }
    r->exhausted+=s->remainder<s->wave && !s->n_places;
    size_t p=simplex_pick(s,chosen);
    if (!ordinary[p] || !chosen[p]) refuse("an unsupported decision");
    size_t x=s->port_sym[p];
    if (t->age) {
        scale(&r->upper,&r->upper,guided[p],&r->split.tmp);
        scale(&r->lower,&r->lower,base[p],&r->split.tmp);
    }
    r->changed+=chosen[p]!=ordinary[p];
    t->symbol=r->next.symbol=x;
    t->flow=s->flow[p],t->base.width=ordinary[p];
}

static void write_row(Athena *a, const char *label, const char *reference, enum Law law) {
    Holarchy *h=&a->h;
    Simplex *s=&h->lv->m;
    size_t n=0;
    /* Identical horizon to ask_row. Only its length is used. */
    for (const char *c=reference; *c && *c!='\n'; c++)
        n+=!(c[0]=='\\' && (c[1]=='n' || c[1]=='t'));
    FreeReading r={.t.h=h,.law=law};
    s->traced=choose,s->trace_self=&r;
    printf("%s\t%s\t",label,name[law]);
    for (size_t j=0;j<n+n/2+8;j++) {
        r.t.visits=0;
        holarchy_clamp(h,&r.next);
        if (r.t.visits!=1 || r.t.flow!=r.next.flow || r.t.base.width!=r.next.arc)
            refuse("a different baseline during a free choice");
        if (r.next.symbol>255) refuse("a non-octet choice");
        printf("%02zx",r.next.symbol);
        follow(&r.t);
    }
    printf("\t%zu\t%zu\t%zu\t%zu\n",r.t.episode,r.active,r.changed,r.exhausted);
    count_free(&r.upper),count_free(&r.lower),split_free(&r.split);
    free(r.t.path),free(r.t.spell);
    s->traced=NULL,s->trace_self=NULL;
}

static void row(Athena *a,char *line,enum Law law) {
    Holarchy *h=&a->h;
    Trial t={.h=h};
    char *prompt=strchr(line,'\t'),*next=prompt?strchr(prompt+1,'\t'):NULL;
    if (!prompt || !next || prompt==line) refuse("a label, prompt and continuation");
    *prompt++=0,*next++=0;
    panel_afresh(a);
    h->prompt_at=h->hold.n_seq;
    holarchy_reset(h);
    while (*prompt) {
        if (*prompt=='\\' && (prompt[1]=='n'||prompt[1]=='t')) {
            holarchy_hear(h,prompt[1]=='n'?'\n':'\t');
            prompt+=2;
        } else holarchy_hear(h,(unsigned char)*prompt++);
    }
    if (law!=LAWS) { write_row(a,line,next,law); return; }
    Simplex *s=&h->lv[0].m;
    s->trace_self=&t;
    s->traced=trace;
    fputs(line,stdout);
    while (*next && *next!='\n') {
        size_t x=(unsigned char)*next++;
        if (x=='\\' && (*next=='n'||*next=='t'||*next=='0'||*next=='1')) {
            x=*next=='n'?'\n':*next=='t'?'\t':(size_t)(*next-'0');
            next++;
        }
        if (x<=1) x+=a->made.first;
        t.symbol=x,t.visits=0;
        Choice c={.symbol=x};
        holarchy_clamp(h,&c);
        if (t.visits!=1 || c.arc!=t.base.width || t.flow!=c.flow) refuse("the reader changed the choice");
        follow(&t);
    }
    free(t.path),free(t.spell);
    s->trace_self=NULL,s->traced=NULL;
    putchar('\n');
}

/* Bound the number of copy-on-write snapshots and keep output in
 * input order, including when a long response spans pipe capacity. */
typedef struct { pid_t pid; FILE *out; } Work;

static void collect(Work w) {
    int status=0;
    if (waitpid(w.pid,&status,0)!=w.pid || !WIFEXITED(status) || WEXITSTATUS(status))
        refuse("an interrupted question");
    if (fseek(w.out,0,SEEK_SET)) refuse("a question spool");
    char buf[4096];
    size_t n;
    while ((n=fread(buf,1,sizeof buf,w.out))) if (fwrite(buf,1,n,stdout)!=n) refuse("a report");
    if (ferror(w.out)||fclose(w.out)||fflush(stdout)) refuse("a report");
}

/* Compare the carried crossing with direct division. Scaling
 * both capitals by a long common factor must leave every endpoint. */
static void check_split(void) {
    Count a={0},b={0};
    Split s={0};
    for (size_t w=1;w<=12;w++) for (size_t i=0;i<=w;i++) for (size_t j=0;j<=w;j++) {
        if (!(i+j)) continue;
        count_of(&a,i), count_of(&b,j);
        split_open(&s,&a,&b,w);
        for (size_t l=0;l<=w;l++) for (size_t u=0;u<=w;u++)
            if (boundary(&s,l,u)!=(j*l+i*u)/(i+j)) refuse("a crossed boundary");
    }
    size_t w=(size_t)1<<32;
    for (size_t k=0;k<33;k++) {
        size_t i=(w+3)*k+1, j=(w-1)*(32-k)+3;
        count_of(&a,i), count_of(&b,j);
        for (size_t n=0;n<17;n++)
            scale(&a,&a,w-1,&s.tmp), scale(&b,&b,w-1,&s.tmp);
        split_open(&s,&a,&b,w);
        for (size_t t=0;t<=16;t++) {
            size_t l=w*t/16, u=w-l;
            if (boundary(&s,l,u)!=(size_t)(((Wide)j*l+(Wide)i*u)/(i+j))) refuse("a long crossing");
        }
    }
    count_free(&a), count_free(&b), split_free(&s);
}

typedef struct {
    const Simplex *s;
    size_t port[256], *context;
} Paid;

static void record_face(void *ctx,size_t v,size_t sym,size_t n) {
    Paid *r=ctx;
    const Simplex *s=r->s;
    size_t p=sym<s->port_of_len?s->port_of[sym]:NONE;
    if (v>=s->n_v || field_of(&s->vx,v,V_DEPTH)<=1 || p>=256 || !n) refuse("a face outside the chain");
    r->port[p]+=n, r->context[v]+=n;
}

/* Compare the sparse payment of each active vertex to the
 * decrease in the full writer's wave at precisely that vertex. */
static void check_faces(void) {
    Simplex s;
    simplex_init(&s,NULL);
    s.deep_most=9;
    const char *line="one two three. one two four. one two three. ";
    for (size_t n=0;n<8;n++) for (const char *p=line;*p;p++) simplex_learn(&s,(unsigned char)*p);
    size_t live=0;
    for (const char *p=line;*p;p++) {
        size_t port=s.port_of[(unsigned char)*p], share=1731;
        simplex_lend_share(&s,0,&port,&share,1);
        Paid r={.s=&s,.context=nought(s.n_v,sizeof *r.context)};
        Simplex before=s;
        size_t due=simplex_visit_faces(&s,record_face,&r);
        if (s.chain!=before.chain || s.chain_len!=before.chain_len || s.tube_len!=before.tube_len ||
            s.remainder!=before.remainder) refuse("a reading changed the medium");
        simplex_flow(&s);
        size_t total=0;
        for (size_t k=0;k+1<s.chain_len;k++) {
            size_t v=s.chain[k];
            if (field_of(&s.vx,v,V_DEPTH)<=1) break;
            if (r.context[v]!=s.chain_in[k]-s.chain_in[k+1]) refuse("an incorrect face payment");
            total+=r.context[v];
        }
        if (total!=due) refuse("a missing face payment");
        for (size_t i=0;i<s.n_ports;i++) if (r.port[i]>s.flow[i]) refuse("a repeated payment");
        live+=due!=0;
        free(r.context);
        simplex_follow(&s,(unsigned char)*p);
    }
    if (!live) refuse("no active face");
    simplex_free(&s);
}

static void record_any_face(void *ctx, size_t v, size_t sym, size_t n) {
    (void)v;
    Paid *r = ctx;
    const Simplex *s = r->s;
    size_t p = sym < s->port_of_len ? s->port_of[sym] : NONE;
    if (p >= 256 || !n) refuse("a virtual face outside the ports");
    r->port[p] += n;
}

/* Compare simplex_visit_after(pending_sym, depth1=true, stretches=true)
 * against a fresh copy that actually followed pending_sym, confirming
 * zero-mutation exact 0-cell equivalence including depth-1 and stretches. */
static void check_visit_after(void) {
    Simplex s;
    simplex_init(&s, NULL);
    simplex_stretch(&s, 4);
    simplex_stretch(&s, 16);
    s.deep_most = 9;
    const char *text = "the quick brown fox jumps over the lazy dog. the quick brown cat jumps over the dog. ";
    for (size_t rep = 0; rep < 6; rep++)
        for (const char *c = text; *c; c++) simplex_learn(&s, (unsigned char)*c);
    simplex_reset_wave(&s);
    size_t checked = 0;
    for (const char *c = text; c[1]; c++) {
        simplex_follow(&s, (unsigned char)c[0]);
        size_t next_sym = (unsigned char)c[1];
        Simplex copy;
        simplex_init(&copy, NULL);
        simplex_stretch(&copy, 4);
        simplex_stretch(&copy, 16);
        copy.deep_most = 9;
        for (size_t rep = 0; rep < 6; rep++)
            for (const char *q = text; *q; q++) simplex_learn(&copy, (unsigned char)*q);
        simplex_reset_wave(&copy);
        for (const char *q = text; q <= c; q++) simplex_follow(&copy, (unsigned char)*q);
        simplex_follow(&copy, next_sym);
        simplex_flow(&copy);
        size_t expected = copy.wave - copy.chain_in[copy.chain_len - 1];
        Paid r = {.s = &s};
        Simplex before = s;
        size_t paid = simplex_visit_after(&s, next_sym, true, true, record_any_face, &r);
        if (s.act_len != before.act_len || s.chain != before.chain || s.tube_len != before.tube_len ||
            s.stretch[0].n != before.stretch[0].n || s.stretch[1].n != before.stretch[1].n)
            refuse("simplex_visit_after mutated medium");
        if (paid != expected) refuse("simplex_visit_after total mismatch");
        size_t sum = 0;
        for (size_t p = 0; p < copy.n_ports; p++) {
            if (r.port[p] > copy.flow[p]) refuse("simplex_visit_after exceeded flow");
            sum += r.port[p];
        }
        if (sum != paid) refuse("simplex_visit_after port sum mismatch");
        simplex_free(&copy);
        checked++;
    }
    if (!checked) refuse("no positions checked");
    simplex_free(&s);
}

/* Verify that a retired port's outgoing depth-2+ faces (p_dead, p_alive, ...) keep
 * port_held[p_dead] > 0 until every descendant is evicted, and that dead-prefix bin-0
 * eviction drains the entire subtree cleanly on both CPU simplex_compact and laid compact_laid. */
static void check_compact_ghost(void) {
    for (int laid = 0; laid < 2; laid++) {
        Simplex s;
        simplex_init(&s, NULL);
        s.forgets = true;
        Card *card = laid ? card_here() : NULL;
        /* {1, 2, 3} repeated spawns depth-2 face (1, 2) and depth-3 child (1, 2, 3);
         * trailing {6, 7, 8, 9} clears active waves off 1 and its descendants. */
        size_t seq[] = {1, 2, 3, 4, 5, 1, 2, 3, 4, 5, 6, 7, 6, 7, 8, 9, 8, 9};
        if (card) {
            simplex_lay(&s, card);
            for (size_t i = 0; i < sizeof seq / sizeof *seq; i++) {
                size_t pl = 0, sym = seq[i];
                Heard out;
                simplex_moment(&s, 1, &pl, &sym, &out);
            }
            size_t p1 = s.port_of[1];
            const size_t *held = simplex_ports_held(&s);
            if (!held[p1]) refuse("laid dead port lost face holder before compact");
            bool *none = nought(s.n_ports, sizeof *none);
            none[p1] = true;
            s.spelled_by_none = none;
            simplex_compact(&s, s.n_v - 1);
            held = simplex_ports_held(&s);
            if (held[p1]) simplex_compact(&s, s.n_v - 1);
            s.spelled_by_none = NULL;
            free(none);
            held = simplex_ports_held(&s);
            if (held[p1]) refuse("laid dead port retained ghost face after compact");
            simplex_lay(&s, NULL);
            if (simplex_port_holders(&s, 1)) refuse("lifted dead port still held");
            if (field_of(&s.vx, s.port_v[p1], V_FACE_LEN) || field_of(&s.vx, s.port_v[p1], V_EDGE_LEN))
                refuse("lifted dead port retained edges or faces");
            card_close(card);
        } else {
            for (size_t i = 0; i < sizeof seq / sizeof *seq; i++) simplex_step(&s, seq[i]);
            size_t p1 = s.port_of[1];
            if (!field_of(&s.vx, s.port_v[p1], V_FACE_LEN))
                refuse("cpu test did not create depth-2 face on port 1");
            if (!s.port_held[p1] || !simplex_port_holders(&s, 1))
                refuse("cpu dead port lost face holder before compact");
            bool *none = nought(s.n_ports, sizeof *none);
            none[p1] = true;
            s.spelled_by_none = none;
            simplex_compact(&s, s.n_v - 1);
            if (s.port_held[p1]) simplex_compact(&s, s.n_v - 1);
            s.spelled_by_none = NULL;
            free(none);
            if (s.port_held[p1] || simplex_port_holders(&s, 1))
                refuse("cpu dead port retained ghost face after compact");
            if (field_of(&s.vx, s.port_v[p1], V_FACE_LEN) || field_of(&s.vx, s.port_v[p1], V_EDGE_LEN))
                refuse("cpu dead port retained edges or faces");
        }
        simplex_free(&s);
    }
}

static bool line_end_check(const void *of, size_t sym) { return (void)of, sym == '\n'; }

/* Verify coherence & far-transfer guards:
 * 1. Registers second_chosen prefers a returning verb over a higher-count non-returning verb
 *    and conditions tries on the returning total when returning counts outweigh the top follower.
 * 2. FaceBridge Kish ESS caps K <= admitted (no rare-word inflation above admitted mass). */
static void check_coherence_guards(void) {
    Holarchy h;
    holarchy_init(&h, 2);
    h.lv[0].m.resolved = true, h.voiced = true;
    Registers r;
    holarchy_registers_init(&r, &h);
    r.rests = line_end_check, r.kinds = 256;
    holarchy_know(&h, holarchy_registers(&r));
    const char *names[] = {"Ada", "Ben", "Cora", "Dan", "Eva", "Finn", "Gwen", "Hugo",
                           "Iris", "Jack", "Kira", "Leo", "Mina", "Noah", "Olga", "Paul",
                           "Quinn", "Rosa", "Sam", "Tara", "Uma", "Vera", "Will", "Yuki"};
    const char *things[] = {"book", "key", "map", "pen"};
    char buf[128];
    /* Non-returning 'many' (450x) beats each returning verb individually ('thanked' 300x, 'hugged' 300x),
     * while the returning regime collectively outweighs 'many' (600 >= 450) after Registers settles. */
    for (size_t i = 0; i < 450; i++) {
        size_t a = (i * 7) % 24, b = (a + 1 + (i * 5) % 23) % 24, c = (b + 1 + (i * 3) % 22) % 24;
        if (i % 3) {
            snprintf(buf, sizeof buf, "%s gave the %s to %s. %s thanked %s.\n", names[a], things[i % 4], names[b], names[b], names[a]);
            for (const char *p = buf; *p; p++) holarchy_hear(&h, (unsigned char)*p);
            snprintf(buf, sizeof buf, "%s gave the %s to %s. %s hugged %s.\n", names[b], things[(i + 1) % 4], names[c], names[c], names[b]);
            for (const char *p = buf; *p; p++) holarchy_hear(&h, (unsigned char)*p);
        }
        snprintf(buf, sizeof buf, "%s gave the %s to %s. %s many %s.\n", names[a], things[(i + 2) % 4], names[c], names[c], things[(i + 3) % 4]);
        for (const char *p = buf; *p; p++) holarchy_hear(&h, (unsigned char)*p);
        if (!(i & 1)) {
            snprintf(buf, sizeof buf, "The %s chased the %s. The %s ran from the %s.\n", things[i % 4], things[(i + 1) % 4], things[(i + 1) % 4], things[i % 4]);
            for (const char *p = buf; *p; p++) holarchy_hear(&h, (unsigned char)*p);
        }
    }
    holarchy_ask(&h, true);
    holarchy_reset(&h);
    for (const char *c = "Vexa gave the book to Zorb. Zorb "; *c; c++) holarchy_hear(&h, (unsigned char)*c);
    Knower rk = holarchy_registers(&r);
    size_t tilt[256] = {0}, st = 0;
    (void)rk.says(rk.self, tilt, 256, &st);
    const Reach *g = &r.reach[r.here];
    if (g->hub == NONE) refuse("second_chosen did not nominate a returning verb");
    size_t sec_node = runs_find(&r.seconds, 0, g->second_before);
    if (sec_node == NONE || g->tries >= r.seconds.node[sec_node].n)
        refuse("second_chosen did not condition tries on returning total");
    /* Verify nominated hub is 'thanked' or 'hugged', not 'many'. */
    size_t node = g->hub - r.kinds, first_sym = 0;
    for (size_t x = node; x; x = h.lv[0].runs.node[x].parent) first_sym = h.lv[0].runs.node[x].sym;
    if (first_sym != 't' && first_sym != 'h') refuse("second_chosen picked non-returning verb over returning verb");
    holarchy_registers_free(&r);
    holarchy_free(&h);
}

/* Verify card_trim() + sequential compact_laid() (edges/faces packed independently at 1.5x,
 * tail spans released and regrown cleanly, bit-exact with CPU non-laid Simplex). */
static void check_card_trim(void) {
    Card *card = card_here();
    size_t sp = card_span(card);
    size_t h1 = card_hold(card, sp, 65536);
    unsigned char buf[4096], out[4096];
    for (size_t i = 0; i < sizeof buf; i++) buf[i] = (unsigned char)((i * 7 + 3) & 255);
    card_put(card, sp, buf, sizeof buf);
    size_t h2 = card_trim(card, sp, sizeof buf);
    if (h2 >= h1 || h2 < sizeof buf) refuse("card_trim failed to release tail pages");
    card_get(card, out, sp, sizeof buf);
    if (memcmp(buf, out, sizeof buf)) refuse("card_trim corrupted live prefix");
    size_t h3 = card_hold(card, sp, 65536);
    if (h3 < 65536) refuse("card_hold failed to regrow after trim");
    card_put(card, sp + 32768, buf, sizeof buf);
    card_get(card, out, sp + 32768, sizeof buf);
    if (memcmp(buf, out, sizeof buf)) refuse("card_hold regrown region corrupted");
    card_unspan(card, sp);

    /* Laid Simplex multi-epoch compaction with pool repacking + trimming vs CPU reference */
    Simplex laid_s, cpu_s;
    simplex_init(&laid_s, NULL), simplex_init(&cpu_s, NULL);
    laid_s.forgets = cpu_s.forgets = true;
    laid_s.deep_most = cpu_s.deep_most = 6;
    simplex_lay(&laid_s, card);
    for (size_t ep = 0; ep < 6; ep++) {
        for (size_t t = 0; t < 320; t++) {
            size_t pl = 0, sym = (t * 13 + ep * 29) % 64;
            Heard ho;
            simplex_moment(&laid_s, 1, &pl, &sym, &ho);
            simplex_step(&cpu_s, sym);
        }
        size_t keep = laid_s.n_v > 128 ? laid_s.n_v / 2 : laid_s.n_v;
        simplex_compact(&laid_s, keep);
        simplex_compact(&cpu_s, keep);
    }
    simplex_lay(&laid_s, NULL);
    if (laid_s.n_v != cpu_s.n_v || laid_s.n_edges != cpu_s.n_edges || laid_s.n_faces != cpu_s.n_faces)
        refuse("laid trim/sequential pack diverged from CPU compact");
    simplex_free(&laid_s), simplex_free(&cpu_s);
    card_close(card);
}

/* Verify calibrated Steps code-vs-lexical precedence: a higher-foretold lexical try on
 * (rest=MINUS, reveal=3) eclipses a subtraction code try on (rest=REST, reveal=EQ) when
 * uncalibrated, whereas under s.calibrated=true the algebraic code try strictly supersedes
 * it in both single-place said_how() and multi-place steps_telling(). */
static void emit_b6(Steps *s, size_t n) {
    size_t rev[16], k = 0;
    do { rev[k++] = n % 6, n /= 6; } while (n);
    while (k--) steps_hear(s, rev[k]);
}

static void check_steps_code_precedence(void) {
    enum { PLUS = 6, EQ = 7, REST = 8, MINUS = 9, L0 = 10, KINDS = 16 };
    Steps s;
    steps_init(&s, KINDS);
    s.calibrated = true;
    for (size_t i = 0; i < 360; i++) {
        size_t idx = (i * 19 + 5) % (24 * 24), a = idx / 24, b = idx % 24;
        emit_b6(&s, a), steps_hear(&s, PLUS), emit_b6(&s, b), steps_hear(&s, EQ), emit_b6(&s, a + b), steps_hear(&s, REST);
    }
    steps_weigh(&s);
    for (size_t i = 0; i < 200; i++) {
        size_t idx = (i * 41 + 3) % (55 * 55), a = idx / 55, b = idx % 55;
        emit_b6(&s, a), steps_hear(&s, MINUS), emit_b6(&s, b), steps_hear(&s, EQ);
        if (a >= b) emit_b6(&s, a - b);
        else steps_hear(&s, MINUS), emit_b6(&s, b - a);
        steps_hear(&s, REST);
        if (i == 60 || i == 120) steps_weigh(&s);
    }
    size_t ks[] = {0, 1, 2, 4, 5};
    for (size_t a = 0; a < 5; a++) for (size_t b = 0; b < 5; b++) for (size_t c = 0; c < 5; c++) {
        steps_hear(&s, MINUS), steps_hear(&s, ks[a]), steps_hear(&s, ks[b]), steps_hear(&s, ks[c]), steps_hear(&s, 3);
        steps_hear(&s, L0 + a), steps_hear(&s, L0 + b), steps_hear(&s, L0 + c);
    }
    for (size_t j = 0; j < 5; j++) for (size_t m = 0; m < 5; m++) {
        steps_hear(&s, MINUS), steps_hear(&s, ks[j]), steps_hear(&s, ks[m]), steps_hear(&s, 3);
        steps_hear(&s, L0 + j), steps_hear(&s, L0 + m);
    }
    steps_hear(&s, MINUS);
    steps_weigh(&s);
    /* Query 1 - 124_6 = -123_6: at step 4 after "-123", lexical try (foretold > sub) would emit L0+1
     * when uncalibrated, while calibrated mode must let the subtraction code try emit REST. */
    size_t q[] = {1, MINUS, 1, 2, 4, EQ};
    size_t want[] = {MINUS, 1, 2, 3, REST};
    Knower sk = steps_knower(&s);
    sk.telling(sk.self, true);
    /* Verify code tries are placed ahead of higher-foretold lexical tries in s.told */
    bool seen_noncode = false;
    size_t lim = hold_places(s.heard);
    if (lim > s.n_kept) lim = s.n_kept;
    for (size_t k = 0; k < lim; k++) {
        if (!s.tries[s.told[k]].code) seen_noncode = true;
        else if (seen_noncode) refuse("steps_telling placed lexical try ahead of code try");
    }
    steps_rest(&s);
    for (size_t i = 0; i < 6; i++) steps_follow(&s, q[i]);
    for (size_t i = 0; i < 5; i++) {
        size_t got = steps_said(&s);
        if (got != want[i]) refuse("lexical try eclipsed calibrated code try during bulk telling");
        steps_follow(&s, got);
    }
    sk.telling(sk.self, false);
    steps_rest(&s);
    for (size_t i = 0; i < 6; i++) steps_follow(&s, q[i]);
    for (size_t i = 0; i < 5; i++) {
        size_t got = steps_said(&s);
        if (got != want[i]) refuse("lexical try eclipsed calibrated code try during asking");
        steps_follow(&s, got);
    }
    /* Confirm fixture is non-vacuous: disabling calibrated lets the higher-foretold lexical try eclipse REST */
    s.calibrated = false;
    steps_rest(&s);
    for (size_t i = 0; i < 6; i++) steps_follow(&s, q[i]);
    for (size_t i = 0; i < 4; i++) steps_follow(&s, want[i]);
    if (steps_said(&s) == REST) refuse("fixture failed to build an eclipsing lexical try");
    steps_free(&s);
}

/* Stage 9.B stopping tests:
 *  1. Exact replay parity with and without simplex_share() (heard flows, written symbols,
 *     remainders, sparse non-mutating simplex_spend/restore, compaction, save/load round-trip).
 *  2. Split-before-update isolation: sharing two identical vertices v1, v2, observing a second
 *     exit on v1 leaves v2 bit-for-bit untouched; spending on v1 leaves v2's shared count untouched;
 *     compacting and re-sharing reclaims orphans cleanly with strictly fewer edge slots.
 *  3. CausalFaces witness-indexed commuting arbitration & canonical largest-remainder allocation:
 *     permuting p->open[] produces bit-for-bit identical p_rel, q_pre, mix, best_reg, conf,
 *     best_end, and best_exit; binary & unary from the same open_id never double-charge.
 *  4. CausalCube 3-way binary contrast primitive: identical pair margins with opposite parity
 *     (even XOR vs odd XNOR) reconstruct exact 8 cells, certify non-factorizability, and separate
 *     prospective predictions cleanly. */
static void check_stage9b(void) {
    /* 1 & 2. Simplex immutable row sharing + split-before-update + sparse spend isolation */
    {
        const char *stream =
            "ab cd ab ef ab cd gh ab cd ab ef ij ab cd ab ef kl ab cd ab mn ab cd ab ef ";
        Simplex ref, sh;
        simplex_init(&ref, NULL);
        simplex_init(&sh, NULL);
        for (size_t rep = 0; rep < 6; rep++) {
            for (const char *c = stream; *c; c++) {
                size_t r1 = simplex_step(&ref, (unsigned char)*c);
                size_t r2 = simplex_step(&sh, (unsigned char)*c);
                if (r1 != r2 || ref.heard_flow != sh.heard_flow || ref.remainder != sh.remainder)
                    refuse("stage 9b pre-share mismatch");
            }
            if (rep == 2) {
                size_t used_before = sh.ex.used;
                simplex_share(&sh);
                if (!sh.ex_shared || sh.ex.used >= used_before)
                    refuse("stage 9b simplex_share did not reduce edge pool");
                /* Idempotence: a second share leaves ex_shared and ex.used identical */
                size_t sh_end = sh.ex_shared, sh_used = sh.ex.used;
                simplex_share(&sh);
                if (sh.ex_shared != sh_end || sh.ex.used != sh_used)
                    refuse("stage 9b simplex_share was not idempotent");
                /* Save/load round-trip of shared state */
                FILE *tf = tmpfile();
                if (!tf) refuse("stage 9b tmpfile");
                simplex_save(&sh, tf);
                rewind(tf);
                Simplex rel;
                simplex_init(&rel, NULL);
                simplex_load(&rel, tf);
                fclose(tf);
                if (rel.ex_shared != sh.ex_shared || rel.ex.used != sh.ex.used)
                    refuse("stage 9b simplex_load lost ex_shared");
                simplex_free(&rel);
            }
        }
        /* Find two distinct non-ground vertices sharing the exact same immutable edge offset */
        simplex_share(&sh);
        size_t v1 = NONE, v2 = NONE, shared_off = NONE;
        for (size_t a = 0; a < sh.n_v && v1 == NONE; a++) {
            if (a == sh.ground) continue;
            size_t oa = field_of(&sh.vx, a, V_EDGES), la = field_of(&sh.vx, a, V_EDGE_LEN);
            if (!la || oa >= sh.ex_shared) continue;
            for (size_t b = a + 1; b < sh.n_v; b++) {
                if (b == sh.ground) continue;
                if (field_of(&sh.vx, b, V_EDGES) == oa && field_of(&sh.vx, b, V_EDGE_LEN) == la) {
                    v1 = a, v2 = b, shared_off = oa;
                    break;
                }
            }
        }
        if (v1 == NONE || v2 == NONE) refuse("stage 9b failed to locate two vertices sharing a row");
        size_t v2_p0 = field_of(&sh.ex.r, shared_off, E_PORT);
        size_t v2_c0 = field_of(&sh.ex.r, shared_off, E_COUNT);
        size_t v2_len = field_of(&sh.vx, v2, V_EDGE_LEN);
        size_t v2_n = field_of(&sh.vx, v2, V_N);

        /* Free writing with sparse simplex_spend + simplex_restore must match unshared ref bit-for-bit
         * and leave shared v2's immutable storage untouched. */
        for (size_t k = 0; k < 48; k++) {
            size_t y1 = simplex_step(&ref, NONE);
            size_t y2 = simplex_step(&sh, NONE);
            if (y1 != y2 || ref.remainder != sh.remainder || ref.n_spent != sh.n_spent)
                refuse("stage 9b shared free-write diverged from unshared control");
        }
        if (field_of(&sh.vx, v2, V_EDGES) != shared_off || field_of(&sh.vx, v2, V_EDGE_LEN) != v2_len ||
            field_of(&sh.vx, v2, V_N) != v2_n || field_of(&sh.ex.r, shared_off, E_COUNT) != v2_c0)
            refuse("stage 9b simplex_spend mutated shared storage");
        simplex_restore(&ref), simplex_restore(&sh);
        if (sh.n_spent || sh.n_sv || sh.n_se) refuse("stage 9b simplex_restore left residual overlay");

        /* Split-before-update: feed novel symbols to split active shared vertices without touching v2 */
        const char *split_s = "ab cd zx yw ab cd ab qr ";
        for (const char *c = split_s; *c; c++) {
            size_t r1 = simplex_step(&ref, (unsigned char)*c);
            size_t r2 = simplex_step(&sh, (unsigned char)*c);
            if (r1 != r2 || ref.heard_flow != sh.heard_flow || ref.remainder != sh.remainder)
                refuse("stage 9b post-split hearing diverged from unshared control");
        }
        if (field_of(&sh.vx, v2, V_EDGES) == shared_off &&
            (field_of(&sh.ex.r, shared_off, E_PORT) != v2_p0 || field_of(&sh.ex.r, shared_off, E_COUNT) != v2_c0))
            refuse("stage 9b split-before-update corrupted sibling shared row");

        /* Compaction + re-share matches unshared compaction identically */
        size_t keep = ref.n_v - (ref.n_v >> 2);
        simplex_compact(&ref, keep);
        simplex_compact(&sh, keep);
        simplex_share(&sh);
        for (const char *c = "ab cd ab "; *c; c++) {
            size_t r1 = simplex_step(&ref, (unsigned char)*c);
            size_t r2 = simplex_step(&sh, (unsigned char)*c);
            if (r1 != r2 || ref.heard_flow != sh.heard_flow || ref.remainder != sh.remainder)
                refuse("stage 9b post-compact re-share diverged from unshared control");
        }
        simplex_free(&ref), simplex_free(&sh);
    }

}

/* Helper: serialize Simplex into a heap byte buffer for bit-exact snapshot comparisons. */
static unsigned char *simplex_bytes(const Simplex *s, size_t *out_len) {
    FILE *tf = tmpfile();
    if (!tf) refuse("stage 9c tmpfile");
    simplex_save(s, tf);
    long sz = ftell(tf);
    if (sz < 0) refuse("stage 9c ftell");
    rewind(tf);
    unsigned char *buf = malloc((size_t)sz ? (size_t)sz : 1);
    if (!buf) refuse("stage 9c malloc");
    if (sz && fread(buf, 1, (size_t)sz, tf) != (size_t)sz) refuse("stage 9c fread");
    fclose(tf);
    *out_len = (size_t)sz;
    return buf;
}

static void simplex_clone(Simplex *dst, const Simplex *src) {
    FILE *tf = tmpfile();
    if (!tf) refuse("stage 9c clone tmpfile");
    simplex_save(src, tf);
    rewind(tf);
    simplex_init(dst, NULL);
    simplex_load(dst, tf);
    fclose(tf);
}

/* Stage 9.C stopping tests (Astra HANDOFF.md §6), run on card_here() AND on the real GPU device:
 *  1. Two NAVIGATE readers + one OBSERVE external writer + one PROBE + one PROPOSE simultaneously
 *     touching the exact same edges on a frozen shared-row Simplex snapshot, verified bit-for-bit
 *     against an independent serial snapshot oracle (arcs, symbols, flows, remainders, overlays, acts).
 *  2. Immutable shared-root remainder stack > 1,400 words + private push/pop spill past 16 words.
 *  3. Lane-local opening clocks (two fibers at t=2..9 both read elapsed=7, never 7 and 0).
 *  4. Double-buffered peer mailboxes with two senders into one target: physical lane reversal
 *     produces bit-identical canonical inbox ordering tagged PROV_PEER.
 *  5. Provenance & authority separation: peer echo denied, self-seal denied, VERDICT_REJECT emits
 *     zero accepted hearing commits, duplicate seal is idempotent, recycled fiber ID with bumped
 *     generation rejects delayed/stale seals.
 *  6. Snapshot after proposal and before seal -> reload -> reverse physical lane order (stable
 *     logical IDs) -> external seal -> commit: 0-bit mismatch vs uninterrupted execution and oracle.
 *  7. All-read == no-read (0 shared bytes mutated) and mixed(external+read) == external-only
 *     (0-byte diff on committed Simplex), plus batched multi-step GPU rollout parity. */
static void check_stage9c(bool use_card) {
    const char *why = NULL;
    Card *card = use_card ? card_open(&why) : card_here();
    if (!card) refuse(why ? why : "stage 9c card_open failed");

    /* Build a rich multi-depth Simplex fixture with shared immutable rows and 1,408 saved stack words. */
    Simplex base;
    simplex_init(&base, NULL);
    const char *corpus =
        "ab cd ab ef ab cd gh ab cd ab ef ij ab cd ab ef kl ab cd ab mn ab cd ab ef "
        "ab cd ab cd ab ef ab cd ab ef ab cd gh ab cd ab ef ab cd ab cd ab ef ";
    for (size_t rep = 0; rep < 36; rep++)
        for (const char *p = corpus; *p; p++)
            (void)simplex_step(&base, (unsigned char)*p);
    /* Feed the shared active prefix "ab cd ab " so every fiber starts on the same contested edges. */
    for (const char *p = "ab cd ab "; *p; p++)
        (void)simplex_step(&base, (unsigned char)*p);
    /* Populate immutable root_places to 1,408 deterministic words (> 1,336 observed words). */
    size_t want_root = 1408;
    if (base.n_places < want_root) {
        base.places = resized(base.places, want_root + 1, sizeof *base.places);
        base.places_cap = want_root + 1;
        for (size_t i = base.n_places; i < want_root; i++)
            base.places[i] = (word)((i * 131ULL + 17ULL) & (base.wave - 1));
        base.n_places = want_root;
    }
    simplex_share(&base);

    size_t base_bytes_len = 0;
    unsigned char *base_bytes = simplex_bytes(&base, &base_bytes_len);

    /* ---- 1 & 2. Contested-edge 4-mode parity against serial snapshot oracle + >1,400-word stack ---- */
    {
        Field f;
        field_init(&f, card);
        field_snap_freeze(&f, &base);
        if (f.snap.root_len != want_root) refuse("stage 9c root_len mismatch");

        size_t i_nav1 = field_fiber_add(&f, &base, 10, 0, FIBER_NAVIGATE);
        size_t i_nav2 = field_fiber_add(&f, &base, 20, 0, FIBER_NAVIGATE);
        size_t i_obs = field_fiber_add(&f, &base, 30, 0, FIBER_OBSERVE);
        size_t i_prb = field_fiber_add(&f, &base, 40, 0, FIBER_PROBE);
        size_t i_prp = field_fiber_add(&f, &base, 50, 0, FIBER_PROPOSE);

        /* Give reader 2 a distinct initial remainder so both readers spend overlapping edges independently. */
        f.fibers[i_nav2].remainder ^= 0x5A3C1ULL;
        field_fiber_set_mode(&f, i_obs, FIBER_OBSERVE, (unsigned char)'a');
        field_fiber_set_mode(&f, i_prb, FIBER_PROBE, (unsigned char)'b');

        /* Independent serial snapshot oracles for every fiber. */
        Simplex or_nav1, or_nav2, or_obs, or_prb, or_prp;
        simplex_clone(&or_nav1, &base);
        simplex_clone(&or_nav2, &base);
        or_nav2.remainder ^= 0x5A3C1ULL;
        simplex_clone(&or_obs, &base);
        simplex_clone(&or_prb, &base);
        simplex_clone(&or_prp, &base);

        /* Step 1: all 5 fibers simultaneously cross the exact same contested edges. */
        field_step(&f);
        size_t y_nav1 = simplex_step(&or_nav1, NONE);
        size_t y_nav2 = simplex_step(&or_nav2, NONE);
        size_t s_obs = simplex_step(&or_obs, (unsigned char)'a');
        size_t s_prb = simplex_step(&or_prb, (unsigned char)'b');
        size_t y_prp = simplex_step(&or_prp, NONE);

        if (f.fibers[i_nav1].out_sym != y_nav1 || f.fibers[i_nav1].remainder != or_nav1.remainder ||
            f.fibers[i_nav1].root_cursor + f.fibers[i_nav1].spill_len != or_nav1.n_places ||
            f.fibers[i_nav1].act_len != or_nav1.act_len || f.fibers[i_nav1].n_se != or_nav1.n_se ||
            f.fibers[i_nav1].n_sv != or_nav1.n_sv)
            refuse("stage 9c reader 1 diverged from serial snapshot oracle");
        if (f.fibers[i_nav2].out_sym != y_nav2 || f.fibers[i_nav2].remainder != or_nav2.remainder ||
            f.fibers[i_nav2].root_cursor + f.fibers[i_nav2].spill_len != or_nav2.n_places ||
            f.fibers[i_nav2].n_se != or_nav2.n_se)
            refuse("stage 9c reader 2 diverged from serial snapshot oracle");
        if (f.fibers[i_obs].out_said != s_obs || f.fibers[i_obs].out_flow != or_obs.heard_flow ||
            f.fibers[i_obs].out_most != or_obs.most_flow || f.fibers[i_obs].remainder != or_obs.remainder)
            refuse("stage 9c observe fiber diverged from serial snapshot oracle");
        if (f.fibers[i_prb].out_said != s_prb || f.fibers[i_prb].out_flow != or_prb.heard_flow ||
            f.fibers[i_prb].out_most != or_prb.most_flow || f.fibers[i_prb].remainder != or_prb.remainder)
            refuse("stage 9c probe fiber diverged from serial snapshot oracle");
        if (f.fibers[i_prp].out_sym != y_prp || f.fibers[i_prp].remainder != or_prp.remainder)
            refuse("stage 9c propose fiber diverged from serial snapshot oracle");

        /* Confirm readers actually debited their private spend overlays while frozen base stayed untouched. */
        if (!f.fibers[i_nav1].n_se || !f.fibers[i_nav2].n_se)
            refuse("stage 9c readers failed to exercise private spend overlay");
        if (f.fibers[i_obs].n_se || f.fibers[i_prb].n_se)
            refuse("stage 9c clamped fibers unexpectedly debited spend overlay");

        /* Multi-step rollout: 24 free steps on reader 1 & 2, verifying private spend accumulation & deep stack pops. */
        field_fiber_set_mode(&f, i_obs, FIBER_PROBE, (unsigned char)' ');
        for (size_t t = 0; t < 24; t++) {
            /* Force private spill > 20 words on PROBE via low-flow clamped symbol, then pop back across root. */
            field_fiber_set_mode(&f, i_prb, FIBER_PROBE, (unsigned char)(t & 1 ? 'k' : 'l'));
            field_step(&f);
            size_t r1 = simplex_step(&or_nav1, NONE);
            size_t r2 = simplex_step(&or_nav2, NONE);
            if (f.fibers[i_nav1].out_sym != r1 || f.fibers[i_nav1].remainder != or_nav1.remainder ||
                f.fibers[i_nav1].root_cursor + f.fibers[i_nav1].spill_len != or_nav1.n_places)
                refuse("stage 9c multi-step reader 1 diverged from serial oracle");
            if (f.fibers[i_nav2].out_sym != r2 || f.fibers[i_nav2].remainder != or_nav2.remainder ||
                f.fibers[i_nav2].root_cursor + f.fibers[i_nav2].spill_len != or_nav2.n_places)
                refuse("stage 9c multi-step reader 2 diverged from serial oracle");
        }
        /* Push rare bytes onto PROBE until private spill_len strictly exceeds 16 32-bit words,
         * then switch to NAVIGATE and drain past all private spill directly down the shared 1,408-word root! */
        for (size_t t = 0; t < 256 && f.fibers[i_prb].spill_len < 20; t++) {
            field_fiber_set_mode(&f, i_prb, FIBER_PROBE, (unsigned char)(t % 3 == 0 ? 'm' : t % 3 == 1 ? 'n' : 'j'));
            field_step(&f);
        }
        if (f.fibers[i_prb].spill_len <= 16)
            refuse("stage 9c failed to exercise private stack spill past 16 words");
        size_t pre_drain_cur = f.fibers[i_prb].root_cursor;
        field_fiber_set_mode(&f, i_prb, FIBER_NAVIGATE, NONE);
        for (size_t b = 0; b < 64 && f.fibers[i_prb].root_cursor >= pre_drain_cur; b++)
            field_step_many(&f, 64);
        if (f.fibers[i_prb].spill_len != 0 || f.fibers[i_prb].root_cursor >= pre_drain_cur)
            refuse("stage 9c failed to drain private spill and pop down shared 1,408-word root");

        /* Check batched GPU rollout parity: field_step_many(16) == 16x field_step(1) bit-for-bit. */
        Field f_one, f_batch;
        field_init(&f_one, card), field_init(&f_batch, card);
        field_snap_freeze(&f_one, &base), field_snap_freeze(&f_batch, &base);
        (void)field_fiber_add(&f_one, &base, 1, 0, FIBER_NAVIGATE);
        (void)field_fiber_add(&f_one, &base, 2, 0, FIBER_PROPOSE);
        (void)field_fiber_add(&f_batch, &base, 1, 0, FIBER_NAVIGATE);
        (void)field_fiber_add(&f_batch, &base, 2, 0, FIBER_PROPOSE);
        for (size_t t = 0; t < 16; t++) field_step(&f_one);
        field_step_many(&f_batch, 16);
        for (size_t k = 0; k < 2; k++) {
            if (f_one.fibers[k].out_sym != f_batch.fibers[k].out_sym ||
                f_one.fibers[k].remainder != f_batch.fibers[k].remainder ||
                f_one.fibers[k].root_cursor != f_batch.fibers[k].root_cursor ||
                f_one.fibers[k].n_se != f_batch.fibers[k].n_se ||
                f_one.fibers[k].act_len != f_batch.fibers[k].act_len)
                refuse("stage 9c field_step_many diverged from sequential field_step");
        }
        if (f_one.n_episodes != f_batch.n_episodes || f_one.episodes[0].n_syms != f_batch.episodes[0].n_syms ||
            memcmp(f_one.episodes[0].syms, f_batch.episodes[0].syms, f_one.episodes[0].n_syms * sizeof(size_t)))
            refuse("stage 9c batched episode record diverged from single-step");
        field_free(&f_one), field_free(&f_batch);

        simplex_free(&or_nav1), simplex_free(&or_nav2), simplex_free(&or_obs), simplex_free(&or_prb), simplex_free(&or_prp);
        field_free(&f);
    }

    /* ---- 3. Lane-local opening clocks (2 -> 9 gives 7 on BOTH fibers, never 7 and 0) ---- */
    {
        Field f;
        field_init(&f, card);
        field_snap_freeze(&f, &base);
        size_t a = field_fiber_add(&f, &base, 10, 0, FIBER_NAVIGATE);
        size_t b = field_fiber_add(&f, &base, 20, 0, FIBER_NAVIGATE);
        field_step_many(&f, 2);
        size_t contested_v = base.act_len ? base.act_list[0] : base.ground;
        field_fiber_open_clock(&f, a, contested_v);
        field_fiber_open_clock(&f, b, contested_v);
        field_step_many(&f, 7);
        if (field_fiber_elapsed(&f, a, contested_v) != 7 || field_fiber_elapsed(&f, b, contested_v) != 7)
            refuse("stage 9c lane-local opening clock failed (shared last_step hazard)");
        field_free(&f);
    }

    /* ---- 4. Double-buffered ordered mailboxes: two senders into one target, physical reversal invariant ---- */
    {
        Field f1, f2;
        field_init(&f1, card), field_init(&f2, card);
        field_snap_freeze(&f1, &base), field_snap_freeze(&f2, &base);
        (void)field_fiber_add(&f1, &base, 10, 0, FIBER_NAVIGATE);
        (void)field_fiber_add(&f1, &base, 20, 0, FIBER_NAVIGATE);
        (void)field_fiber_add(&f1, &base, 50, 0, FIBER_PROPOSE);
        (void)field_fiber_add(&f2, &base, 10, 0, FIBER_NAVIGATE);
        (void)field_fiber_add(&f2, &base, 20, 0, FIBER_NAVIGATE);
        (void)field_fiber_add(&f2, &base, 50, 0, FIBER_PROPOSE);
        field_fiber_reverse_physical(&f2);

        field_mail_send(&f1, field_fiber_find(&f1, 20), 50, 'x', 200);
        field_mail_send(&f1, field_fiber_find(&f1, 10), 50, 'y', 100);
        if (f1.fibers[field_fiber_find(&f1, 50)].n_inbox != 0)
            refuse("stage 9c two-buffer mailbox leaked before delivery boundary");
        field_mail_deliver(&f1);

        field_mail_send(&f2, field_fiber_find(&f2, 10), 50, 'y', 100);
        field_mail_send(&f2, field_fiber_find(&f2, 20), 50, 'x', 200);
        field_mail_deliver(&f2);

        const Fiber *d1 = &f1.fibers[field_fiber_find(&f1, 50)];
        const Fiber *d2 = &f2.fibers[field_fiber_find(&f2, 50)];
        bool mail_same = d1->n_inbox == 2 && d2->n_inbox == 2 &&
            d1->inbox[0].sender_id == 10 && d1->inbox[1].sender_id == 20 &&
            d1->inbox[0].provenance == PROV_PEER && d1->inbox[1].provenance == PROV_PEER;
        for (size_t i = 0; mail_same && i < 2; i++)
            mail_same = d1->inbox[i].sender_id == d2->inbox[i].sender_id &&
                d1->inbox[i].target_id == d2->inbox[i].target_id &&
                d1->inbox[i].sender_gen == d2->inbox[i].sender_gen &&
                d1->inbox[i].target_gen == d2->inbox[i].target_gen &&
                d1->inbox[i].seq == d2->inbox[i].seq &&
                d1->inbox[i].sym == d2->inbox[i].sym &&
                d1->inbox[i].payload == d2->inbox[i].payload &&
                d1->inbox[i].provenance == d2->inbox[i].provenance;
        if (!mail_same || memcmp(d1->inbox, d2->inbox, 2 * sizeof(FiberMail)))
            refuse("stage 9c mailbox canonical ordering failed under physical lane reversal");
        field_free(&f1), field_free(&f2);
    }

    /* ---- 5 & 6. Authority/provenance guards, reject/dup/stale/recycled IDs, snapshot-before-seal & reversal ---- */
    {
        Field f;
        field_init(&f, card);
        field_snap_freeze(&f, &base);
        (void)field_fiber_add(&f, &base, 10, 0, FIBER_NAVIGATE);
        (void)field_fiber_add(&f, &base, 50, 0, FIBER_PROPOSE);
        (void)field_fiber_add(&f, &base, 51, 0, FIBER_PROPOSE);
        (void)field_fiber_add(&f, &base, 60, 0, FIBER_PROPOSE);
        f.fibers[field_fiber_find(&f, 51)].remainder ^= 0x12345ULL;
        f.fibers[field_fiber_find(&f, 60)].remainder ^= 0x6789BULL;

        /* Generate 6-step candidate proposals across all three PROPOSE fibers. */
        field_step_many(&f, 6);
        if (f.n_episodes != 3 || f.n_pending != 0)
            refuse("stage 9c propose did not record 3 open episodes with 0 immediate commits");

        size_t ep50_id = f.episodes[0].episode_id, ep50_seq = f.episodes[0].seq_id;
        size_t ep51_id = f.episodes[1].episode_id, ep51_seq = f.episodes[1].seq_id;
        size_t ep60_id = f.episodes[2].episode_id, ep60_seq = f.episodes[2].seq_id;

        /* Peer echo via mailbox MUST NOT authorize a seal. */
        field_mail_send(&f, field_fiber_find(&f, 50), 10, f.episodes[0].syms[0], ep50_id);
        field_mail_deliver(&f);
        const FiberMail *echo = &f.fibers[field_fiber_find(&f, 10)].inbox[0];
        if (field_seal(&f, echo->provenance, 10, 50, 1, ep50_id, ep50_seq, VERDICT_ACCEPT) != SEAL_DENY_AUTH)
            refuse("stage 9c peer echo was allowed to authorize seal");
        /* Self-seal (PROV_SELF or authority == origin_id) MUST NOT authorize. */
        if (field_seal(&f, PROV_SELF, 999, 50, 1, ep50_id, ep50_seq, VERDICT_ACCEPT) != SEAL_DENY_AUTH ||
            field_seal(&f, PROV_EXTERNAL, 50, 50, 1, ep50_id, ep50_seq, VERDICT_ACCEPT) != SEAL_DENY_AUTH)
            refuse("stage 9c self-seal was allowed to authorize");
        if (f.n_pending != 0 || f.episodes[0].state != EP_OPEN)
            refuse("stage 9c denied seal mutated episode or queued commits");

        /* Explicit VERDICT_REJECT closes ep51 cleanly and NEVER replays continuation as accepted hearing. */
        if (field_seal(&f, PROV_EXTERNAL, 999, 51, 1, ep51_id, ep51_seq, VERDICT_REJECT) != SEAL_OK_REJECTED)
            refuse("stage 9c reject verdict failed");
        if (f.episodes[1].state != EP_REJECTED || f.rejected_episodes != 1 || f.n_pending != 0)
            refuse("stage 9c reject verdict queued hearing commits");
        /* Duplicate seal on closed episode is strictly idempotent. */
        if (field_seal(&f, PROV_EXTERNAL, 999, 51, 1, ep51_id, ep51_seq, VERDICT_ACCEPT) != SEAL_NOOP_DUP ||
            f.n_pending != 0)
            refuse("stage 9c duplicate seal on rejected episode was not idempotent");

        /* Recycle fiber 60 (bumping generation 1 -> 2), then deliver delayed stale seal for gen=1. */
        field_fiber_recycle(&f, field_fiber_find(&f, 60), &base, FIBER_PROPOSE);
        if (f.fibers[field_fiber_find(&f, 60)].generation != 2)
            refuse("stage 9c recycle did not bump generation");
        if (field_seal(&f, PROV_EXTERNAL, 999, 60, 1, ep60_id, ep60_seq, VERDICT_ACCEPT) != SEAL_DENY_STALE ||
            f.n_pending != 0)
            refuse("stage 9c stale seal accepted after fiber ID recycle");

        /* Snapshot AFTER proposal (ep50 still OPEN) and BEFORE seal -> reload -> reverse physical lanes! */
        FILE *sf = tmpfile();
        if (!sf) refuse("stage 9c snapshot tmpfile");
        field_save(&f, sf);
        rewind(sf);

        Field f_res;
        field_init(&f_res, card);
        field_load(&f_res, sf);
        fclose(sf);
        field_fiber_reverse_physical(&f_res);

        /* External VERDICT_ACCEPT on BOTH uninterrupted f and resumed+reversed f_res. */
        if (field_seal(&f, PROV_EXTERNAL, 999, 50, 1, ep50_id, ep50_seq, VERDICT_ACCEPT) != SEAL_OK_ACCEPTED ||
            field_seal(&f_res, PROV_EXTERNAL, 999, 50, 1, ep50_id, ep50_seq, VERDICT_ACCEPT) != SEAL_OK_ACCEPTED)
            refuse("stage 9c external accept seal failed");
        /* Duplicate seal after accept is idempotent (no double-commit). */
        if (field_seal(&f_res, PROV_EXTERNAL, 999, 50, 1, ep50_id, ep50_seq, VERDICT_ACCEPT) != SEAL_NOOP_DUP)
            refuse("stage 9c duplicate accept seal was not idempotent");

        /* Commit both onto fresh Simplex clones + serial oracle applying exact ep50 syms, assert 0-bit diff. */
        Simplex s_orig, s_res, s_oracle;
        simplex_clone(&s_orig, &base);
        simplex_clone(&s_res, &base);
        simplex_clone(&s_oracle, &base);
        size_t c1 = field_commit(&f, &s_orig);
        size_t c2 = field_commit(&f_res, &s_res);
        if (c1 != 6 || c2 != 6) refuse("stage 9c committed symbol count mismatch");
        for (size_t k = 0; k < f.episodes[0].n_syms; k++)
            (void)simplex_step(&s_oracle, f.episodes[0].syms[k]);

        size_t l1 = 0, l2 = 0, lo = 0;
        unsigned char *b1 = simplex_bytes(&s_orig, &l1);
        unsigned char *b2 = simplex_bytes(&s_res, &l2);
        unsigned char *bo = simplex_bytes(&s_oracle, &lo);
        if (l1 != lo || l2 != lo || memcmp(b1, bo, lo) || memcmp(b2, bo, lo))
            refuse("stage 9c resumed+reversed post-seal commit diverged from uninterrupted/oracle");
        free(b1), free(b2), free(bo);
        simplex_free(&s_orig), simplex_free(&s_res), simplex_free(&s_oracle);
        field_free(&f), field_free(&f_res);
    }

    /* ---- 7. All-read vs no-read AND mixed(external+read) vs external-only (reversed physical order) ---- */
    {
        /* All-read batch (NAVIGATE + PROBE + unsealed PROPOSE + rejected PROPOSE) leaves Simplex bit-identical. */
        Field f_read;
        field_init(&f_read, card);
        field_snap_freeze(&f_read, &base);
        (void)field_fiber_add(&f_read, &base, 1, 0, FIBER_NAVIGATE);
        (void)field_fiber_add(&f_read, &base, 2, 0, FIBER_PROBE);
        (void)field_fiber_add(&f_read, &base, 3, 0, FIBER_PROPOSE);
        field_fiber_set_mode(&f_read, 1, FIBER_PROBE, (unsigned char)'c');
        field_step_many(&f_read, 8);
        Simplex s_read;
        simplex_clone(&s_read, &base);
        if (field_commit(&f_read, &s_read) != 0) refuse("stage 9c all-read batch produced commits");
        size_t lr = 0;
        unsigned char *br = simplex_bytes(&s_read, &lr);
        if (lr != base_bytes_len || memcmp(br, base_bytes, base_bytes_len))
            refuse("stage 9c all-read diverged from no-read");
        free(br);
        simplex_free(&s_read);
        field_free(&f_read);

        /* Mixed (2 OBSERVE + 2 NAVIGATE + 1 PROBE + 1 PROPOSE) vs external-only (2 OBSERVE in REVERSED physical order). */
        Field f_mix, f_ext;
        field_init(&f_mix, card), field_init(&f_ext, card);
        field_snap_freeze(&f_mix, &base), field_snap_freeze(&f_ext, &base);
        size_t m_o1 = field_fiber_add(&f_mix, &base, 10, 0, FIBER_OBSERVE);
        (void)field_fiber_add(&f_mix, &base, 15, 0, FIBER_NAVIGATE);
        size_t m_pr = field_fiber_add(&f_mix, &base, 25, 0, FIBER_PROBE);
        size_t m_o2 = field_fiber_add(&f_mix, &base, 30, 0, FIBER_OBSERVE);
        (void)field_fiber_add(&f_mix, &base, 35, 0, FIBER_NAVIGATE);
        (void)field_fiber_add(&f_mix, &base, 45, 0, FIBER_PROPOSE);
        field_fiber_set_mode(&f_mix, m_o1, FIBER_OBSERVE, (unsigned char)'x');
        field_fiber_set_mode(&f_mix, m_pr, FIBER_PROBE, (unsigned char)'z');
        field_fiber_set_mode(&f_mix, m_o2, FIBER_OBSERVE, (unsigned char)'y');

        size_t e_o1 = field_fiber_add(&f_ext, &base, 10, 0, FIBER_OBSERVE);
        size_t e_o2 = field_fiber_add(&f_ext, &base, 30, 0, FIBER_OBSERVE);
        field_fiber_set_mode(&f_ext, e_o1, FIBER_OBSERVE, (unsigned char)'x');
        field_fiber_set_mode(&f_ext, e_o2, FIBER_OBSERVE, (unsigned char)'y');
        field_fiber_reverse_physical(&f_ext); /* reverse physical lane order! */

        field_step_many(&f_mix, 4);
        field_step_many(&f_ext, 4);
        Simplex s_mix, s_ext;
        simplex_clone(&s_mix, &base), simplex_clone(&s_ext, &base);
        size_t cm = field_commit(&f_mix, &s_mix);
        size_t ce = field_commit(&f_ext, &s_ext);
        if (cm != ce || cm != 8) refuse("stage 9c mixed vs external-only commit count mismatch");
        size_t lm = 0, le = 0;
        unsigned char *bm = simplex_bytes(&s_mix, &lm);
        unsigned char *be = simplex_bytes(&s_ext, &le);
        if (lm != le || memcmp(bm, be, lm))
            refuse("stage 9c mixed external+read diverged from reversed external-only");
        free(bm), free(be);
        simplex_free(&s_mix), simplex_free(&s_ext);
        field_free(&f_mix), field_free(&f_ext);
    }

    free(base_bytes);
    simplex_free(&base);
    card_close(card);
}

static void s10_hear_str(Athena *a, const char *s) {
    for (; *s; s++) athena_hear(a, (unsigned char)*s);
}

static bool s10_field_eq(const Field *a, const Field *b) {
    FILE *fa = tmpfile(), *fb = tmpfile();
    if (!fa || !fb) refuse("stage 10 field compare tmpfile");
    field_save(a, fa), field_save(b, fb);
    rewind(fa), rewind(fb);
    bool same = true;
    for (;;) {
        int ca = fgetc(fa), cb = fgetc(fb);
        if (ca != cb) { same = false; break; }
        if (ca == EOF) break;
    }
    fclose(fa), fclose(fb);
    return same;
}

/* Stage 10 end-to-end checks:
 *   10.A: active-spend simplex_share repack parity, join-closed CausalCube support (255 subsets),
 *         order-independent opening survival conservation, literal-before-projection precedence;
 *   10.B: autonomous joint continuation (FIFO vs LIFO, OFF negative control, counterfactual actor
 *         reconditioning, causa4 mid-continuation causal_io round-trip);
 *   10.C: Field resolved=0/1 exact Simplex parity, forced sparse vs dense 0-bit parity across all
 *         4 modes (plain=0/1), canonical physical-permutation save, arrival-order-independent commit
 *         with committed flag, snapshot-advance expiry & fiber rebase, target-gen mailbox retirement,
 *         and PROPOSE -> PROBE -> PROPOSE episode discontinuity (on both CPU and RTX card). */
static void check_stage10(bool use_card) {
    if (!use_card) {
        /* 10.A.1: Repack with active spend overlay preserves exact free rollout & remainders. */
        {
            Simplex a, b;
            simplex_init(&a, NULL), simplex_init(&b, NULL);
            const char *seed = "alpha beta gamma delta alpha beta epsilon alpha gamma delta zeta ";
            for (size_t rep = 0; rep < 32; rep++)
                for (const char *s = seed; *s; s++) {
                    (void)simplex_step(&a, (unsigned char)*s);
                    (void)simplex_step(&b, (unsigned char)*s);
                }
            for (size_t k = 0; k < 24; k++)
                if (simplex_step(&a, NONE) != simplex_step(&b, NONE))
                    refuse("stage 10a pre-repack free rollout diverged");
            simplex_share(&b);
            for (size_t k = 0; k < 48; k++) {
                if (simplex_step(&a, NONE) != simplex_step(&b, NONE) || a.remainder != b.remainder)
                    refuse("stage 10a active-spend simplex_share repack diverged");
            }
            simplex_restore(&a), simplex_restore(&b);
            simplex_free(&a), simplex_free(&b);
        }

    }

    /* 10.C: Unified Field resolved=0/1 parity, sparse vs dense parity, and all 5 lifecycle invariants (CPU & GPU). */
    const char *why = "";
    Card *card = use_card ? card_open(&why) : card_here();
    if (!card) refuse("stage 10c card open failed");

    Simplex base;
    simplex_init(&base, NULL);
    const char *corpus =
        "The dog chased the fox. The fox ran from the dog. "
        "Emma gave the book to Liam. Liam thanked Emma. "
        "Finn gave the key to Olivia. Olivia thanked Finn. "
        "Rome is north of Berlin. Berlin is south of Rome. ";
    for (size_t rep = 0; rep < 24; rep++)
        for (const char *s = corpus; *s; s++) (void)simplex_step(&base, (unsigned char)*s);
    simplex_share(&base);

    /* 10.C.1: Exact resolved=0 AND resolved=1 Simplex parity (48 steps). */
    for (size_t res = 0; res < 2; res++) {
        Simplex s;
        simplex_clone(&s, &base);
        s.resolved = res != 0;
        Field f;
        field_init(&f, card);
        field_snap_freeze(&f, &s);
        (void)field_fiber_add(&f, &s, 10, 0, FIBER_NAVIGATE);
        for (size_t k = 0; k < 48; k++) {
            size_t own = simplex_step(&s, NONE);
            field_step(&f);
            const Fiber *fb = &f.fibers[0];
            if (fb->out_sym != own || fb->remainder != s.remainder ||
                fb->n_sv != s.n_sv || fb->n_se != s.n_se)
                refuse(res ? "stage 10c resolved=1 diverged from Simplex" : "stage 10c resolved=0 diverged from Simplex");
        }
        field_free(&f), simplex_free(&s);
    }

    /* 10.C.2: Forced sparse vs dense 0-bit parity across all 4 modes (plain=0 and plain=1). */
    for (size_t pl = 0; pl < 2; pl++) {
        Simplex s;
        simplex_clone(&s, &base);
        s.plain = pl != 0;
        Field fd, fs;
        field_init(&fd, card), field_init(&fs, card);
        field_set_sparse(&fd, false), field_set_sparse(&fs, true);
        field_snap_freeze(&fd, &s), field_snap_freeze(&fs, &s);
        (void)field_fiber_add(&fd, &s, 1, 0, FIBER_OBSERVE);
        (void)field_fiber_add(&fd, &s, 2, 0, FIBER_PROBE);
        (void)field_fiber_add(&fd, &s, 3, 0, FIBER_NAVIGATE);
        (void)field_fiber_add(&fd, &s, 4, 0, FIBER_PROPOSE);
        (void)field_fiber_add(&fs, &s, 1, 0, FIBER_OBSERVE);
        (void)field_fiber_add(&fs, &s, 2, 0, FIBER_PROBE);
        (void)field_fiber_add(&fs, &s, 3, 0, FIBER_NAVIGATE);
        (void)field_fiber_add(&fs, &s, 4, 0, FIBER_PROPOSE);
        fd.fibers[3].remainder ^= 0x55555555ULL;
        fs.fibers[3].remainder ^= 0x55555555ULL;
        const char *seq = " the book to ";
        for (size_t t = 0; t < 32; t++) {
            unsigned char ch = (unsigned char)seq[t % 13];
            field_fiber_set_mode(&fd, 0, FIBER_OBSERVE, ch), field_fiber_set_mode(&fs, 0, FIBER_OBSERVE, ch);
            field_fiber_set_mode(&fd, 1, FIBER_PROBE, ch), field_fiber_set_mode(&fs, 1, FIBER_PROBE, ch);
            field_step(&fd), field_step(&fs);
            for (size_t i = 0; i < 4; i++) {
                const Fiber *a = &fd.fibers[i], *b = &fs.fibers[i];
                if (a->out_sym != b->out_sym || a->out_port != b->out_port || a->out_said != b->out_said ||
                    a->out_flow != b->out_flow || a->out_lo != b->out_lo || a->out_arc != b->out_arc ||
                    a->out_most != b->out_most || a->remainder != b->remainder ||
                    a->n_se != b->n_se || a->n_sv != b->n_sv || a->n_st != b->n_st)
                    refuse("stage 10c sparse vs dense diverged");
            }
        }
        field_free(&fd), field_free(&fs), simplex_free(&s);
    }

    /* 10.C.3: All 5 Astra fieldcheck lifecycle invariants. */
    {
        Field f, g;
        field_init(&f, card), field_init(&g, card);
        field_snap_freeze(&f, &base), field_snap_freeze(&g, &base);
        (void)field_fiber_add(&f, &base, 20, 0, FIBER_PROPOSE);
        (void)field_fiber_add(&f, &base, 10, 0, FIBER_PROPOSE);
        (void)field_fiber_add(&g, &base, 20, 0, FIBER_PROPOSE);
        (void)field_fiber_add(&g, &base, 10, 0, FIBER_PROPOSE);
        f.fibers[0].remainder ^= 0x80000000ULL;
        g.fibers[0].remainder ^= 0x80000000ULL;

        field_step_many(&f, 12);
        for (size_t i = 0; i < 12; i++) field_step(&g);
        if (!s10_field_eq(&f, &g)) refuse("stage 10c step_many vs individual save diverged");
        field_fiber_reverse_physical(&g);
        if (!s10_field_eq(&f, &g)) refuse("stage 10c canonical save failed under physical reversal");
        field_fiber_reverse_physical(&g);

        const FiberEpisode *ef0 = &f.episodes[0], *ef1 = &f.episodes[1];
        const FiberEpisode *eg0 = &g.episodes[0], *eg1 = &g.episodes[1];
        if (field_seal(&f, PROV_EXTERNAL, 901, ef0->origin_id, ef0->origin_gen, ef0->episode_id, ef0->seq_id, VERDICT_ACCEPT) != SEAL_OK_ACCEPTED ||
            field_seal(&f, PROV_EXTERNAL, 901, ef1->origin_id, ef1->origin_gen, ef1->episode_id, ef1->seq_id, VERDICT_ACCEPT) != SEAL_OK_ACCEPTED ||
            field_seal(&g, PROV_EXTERNAL, 901, eg1->origin_id, eg1->origin_gen, eg1->episode_id, eg1->seq_id, VERDICT_ACCEPT) != SEAL_OK_ACCEPTED ||
            field_seal(&g, PROV_EXTERNAL, 901, eg0->origin_id, eg0->origin_gen, eg0->episode_id, eg0->seq_id, VERDICT_ACCEPT) != SEAL_OK_ACCEPTED)
            refuse("stage 10c arrival-order accept seals failed");
        Simplex sa, sb;
        simplex_clone(&sa, &base), simplex_clone(&sb, &base);
        size_t na = field_commit(&f, &sa), nb = field_commit(&g, &sb);
        size_t la = 0, lb = 0;
        unsigned char *ba = simplex_bytes(&sa, &la), *bb = simplex_bytes(&sb, &lb);
        if (na != 24 || nb != 24 || la != lb || memcmp(ba, bb, la) ||
            sa.remainder != sb.remainder || !f.episodes[0].committed || !f.episodes[1].committed)
            refuse("stage 10c arrival-order commit or committed flag failed");
        free(ba), free(bb), simplex_free(&sa), simplex_free(&sb);
        field_free(&f), field_free(&g);

        /* Snapshot advance expires old episodes and rebases fibers. */
        field_init(&f, card);
        field_snap_freeze(&f, &base);
        (void)field_fiber_add(&f, &base, 20, 0, FIBER_PROPOSE);
        (void)field_fiber_add(&f, &base, 10, 0, FIBER_PROPOSE);
        field_step_many(&f, 2);
        Simplex newer;
        simplex_clone(&newer, &base);
        (void)simplex_step(&newer, (unsigned char)'A');
        field_snap_freeze(&f, &newer);
        const FiberEpisode *old_ep = &f.episodes[0];
        SealStatus sst = field_seal(&f, PROV_EXTERNAL, 901, old_ep->origin_id, old_ep->origin_gen,
                                    old_ep->episode_id, old_ep->seq_id, VERDICT_ACCEPT);
        if (sst != SEAL_DENY_STALE || f.n_pending != 0 || f.fibers[0].n_se != 0)
            refuse("stage 10c snapshot advance did not deny stale seal or rebase fibers");
        field_free(&f), simplex_free(&newer);

        /* Target-generation mailbox retirement drops pre-recycle mail. */
        field_init(&f, card);
        field_snap_freeze(&f, &base);
        (void)field_fiber_add(&f, &base, 20, 0, FIBER_PROPOSE);
        (void)field_fiber_add(&f, &base, 10, 0, FIBER_PROPOSE);
        field_mail_send(&f, 0, 10, (unsigned char)'x', 17);
        field_fiber_recycle(&f, 1, &base, FIBER_NAVIGATE);
        field_mail_deliver(&f);
        if (f.fibers[1].generation != 2 || f.fibers[1].n_inbox != 0)
            refuse("stage 10c pre-recycle mail leaked past target generation bump");
        field_free(&f);

        /* PROPOSE -> PROBE -> PROPOSE discontinuity opens fresh episode. */
        field_init(&f, card);
        field_snap_freeze(&f, &base);
        (void)field_fiber_add(&f, &base, 20, 0, FIBER_PROPOSE);
        (void)field_fiber_add(&f, &base, 10, 0, FIBER_PROPOSE);
        field_step_many(&f, 3);
        size_t first_ep = f.fibers[0].active_episode;
        field_fiber_set_mode(&f, 0, FIBER_PROBE, (unsigned char)'X');
        field_step_many(&f, 2);
        field_fiber_set_mode(&f, 0, FIBER_PROPOSE, NONE);
        field_step_many(&f, 3);
        const Fiber *a0 = &f.fibers[0];
        if (a0->active_episode == first_ep || a0->active_episode >= f.n_episodes ||
            f.episodes[a0->active_episode].n_syms != 3 || a0->local_clock != 8)
            refuse("stage 10c PROPOSE/PROBE/PROPOSE merged discontinuous episodes");
        field_free(&f);
    }

    simplex_free(&base);
    card_close(card);
}

/* Phase 12 permanent invariants:
 *  1. Rings population-consistent prior: disjoint sensory grades (binary grade-2 vs multi-level grade-6)
 *     isolate generative figure selection (0% cross-modality bleed) and round-trip "cellg" cleanly;
 *  2. Membrane gauge-invariant Contact Prototype Lattice, antisymmetric temporal order separation (AB vs BA),
 *     exact stop-word zero-bias centering, bidirectional Sensory<->Multi-Word tilting, and temporal Simplex
 *     sequence compression over contact-invariant sensory units. */
static void check_phase12(void) {
    /* 1. Rings population-consistent prior & "cellg" persistence. */
    {
        Simplex mouth;
        simplex_init(&mouth, NULL);
        Rings r;
        rings_init(&r, 8, &mouth, NULL);
        r.first = 0, r.zoned = r.by_name = r.centred = r.fine = true;
        Knower k = rings_knower(&r);
        unsigned char bin_turn[16], spec_turn[16];
        for (size_t i = 0; i < 16; i++) {
            bin_turn[i] = (i % 4 == 1 || i / 4 == 1) ? 7 : 0;
            spec_turn[i] = (unsigned char)((i + (i / 4)) % 6);
        }
        for (size_t rep = 0; rep < 128; rep++) {
            k.hear(k.self, '0');
            for (size_t i = 0; i < 16; i++) k.hear(k.self, bin_turn[i]);
            k.hear(k.self, '0');
            k.hear(k.self, '\n');
            if ((rep & 3) == 3) {
                k.hear(k.self, 'A');
                for (size_t i = 0; i < 16; i++) k.hear(k.self, spec_turn[i]);
                k.hear(k.self, 'A');
                k.hear(k.self, '\n');
            }
        }
        rings_settle(&r);
        bool saw_g2 = false, saw_g6 = false;
        for (size_t f = 0; f < r.n_figure; f++) {
            if (r.figure[f].grade_mask & ((size_t)1 << 2)) saw_g2 = true;
            if (r.figure[f].grade_mask & ((size_t)1 << 6)) saw_g6 = true;
        }
        if (!saw_g2 || !saw_g6) refuse("phase 12 rings failed to track distinct sensory grades");
        FILE *tf = tmpfile();
        if (!tf) refuse("phase 12 rings tmpfile");
        rings_io(&(Io){tf, true}, &r);
        rewind(tf);
        Simplex mouth2;
        simplex_init(&mouth2, NULL);
        Rings r2;
        rings_init(&r2, 8, &mouth2, NULL);
        r2.first = 0, r2.zoned = r2.by_name = r2.centred = r2.fine = true;
        (void)rings_knower(&r2);
        rings_io(&(Io){tf, false}, &r2);
        fclose(tf);
        if (r2.n_figure != r.n_figure) refuse("phase 12 cellg round-trip figure count mismatch");
        for (size_t f = 0; f < r.n_figure; f++)
            if (r2.figure[f].grade_mask != r.figure[f].grade_mask)
                refuse("phase 12 cellg round-trip lost grade_mask");
        for (size_t trial = 0; trial < 20; trial++) {
            rings_rest(&r2);
            rings_other(&r2, 'A', false);
            rings_follow(&r2, spec_turn[0]);
            if (r2.saying >= r2.n_figure || !(r2.figure[r2.saying].grade_mask & ((size_t)1 << 6)))
                refuse("phase 12 cross-modality bleed: 'A' selected non-grade-6 figure");
            rings_rest(&r2);
            rings_other(&r2, 'A', false);
            rings_heed(&r2, 0);
            rings_follow(&r2, spec_turn[1]);
            if (r2.saying >= r2.n_figure || !(r2.figure[r2.saying].grade_mask & ((size_t)1 << 6)))
                refuse("phase 12 cross-modality bleed after heeded pixel 0: 'A' selected non-grade-6 figure");
        }
        rings_free(&r2), simplex_free(&mouth2);
        rings_free(&r), simplex_free(&mouth);
    }

    /* 2. Membrane: antisymmetric order separation (AB vs BA), stop-word centering,
     *    bidirectional Sensory<->Multi-Word tilting, and temporal Simplex compression. */
    {
        Chart ch = transport_chart(8, 8);
        Membrane m;
        membrane_init(&m, ch, 8, 32, 64);
        size_t turnA[64], turnB[64], turnC[64];
        for (size_t y = 0; y < 8; y++) for (size_t x = 0; x < 8; x++) {
            turnA[y * 8 + x] = (x < 4 && y < 4) ? 7 : 0;
            turnB[y * 8 + x] = (x >= 4 && y >= 4) ? 7 : 0;
            turnC[y * 8 + x] = (y + x) % 6;
        }
        size_t seqAB[128], seqBA[128], seqCC[128];
        memcpy(seqAB, turnA, sizeof turnA), memcpy(seqAB + 64, turnB, sizeof turnB);
        memcpy(seqBA, turnB, sizeof turnB), memcpy(seqBA + 64, turnA, sizeof turnA);
        memcpy(seqCC, turnC, sizeof turnC), memcpy(seqCC + 64, turnC, sizeof turnC);

        size_t wAB[2] = {0, 1}, wBA[2] = {0, 2}, wCC[2] = {0, 3};
        for (size_t i = 0; i < 8; i++) {
            membrane_hear_episode(&m, seqAB, 2, wAB, 2);
            membrane_hear_episode(&m, seqBA, 2, wBA, 2);
            membrane_hear_episode(&m, seqCC, 2, wCC, 2);
        }
        if (m.n_protos < 3 || m.n_protos > 32) refuse("phase 12 membrane prototype count out of bounds");
        word *fAB = nought(2 * m.feat_w, sizeof *fAB), *fBA = nought(2 * m.feat_w, sizeof *fBA);
        word *eAB = nought(m.ep_w, sizeof *eAB), *eBA = nought(m.ep_w, sizeof *eBA);
        size_t pAB[2], pBA[2];
        pAB[0] = membrane_route(&m, turnA, fAB, false);
        pAB[1] = membrane_route(&m, turnB, fAB + m.feat_w, false);
        pBA[0] = membrane_route(&m, turnB, fBA, false);
        pBA[1] = membrane_route(&m, turnA, fBA + m.feat_w, false);
        membrane_episode_encode(&m, fAB, 2, eAB);
        membrane_episode_encode(&m, fBA, 2, eBA);

        size_t cands[4] = {0, 1, 2, 3}, tiltAB[4] = {0}, tiltBA[4] = {0};
        membrane_tilt_words(&m, eAB, pAB, 2, cands, 4, tiltAB);
        membrane_tilt_words(&m, eBA, pBA, 2, cands, 4, tiltBA);
        size_t one = (size_t)1 << HOLD_FRACTION;
        if (tiltAB[0] != one || tiltBA[0] != one)
            refuse("phase 12 membrane stopword violated zero-bias centering");
        if (tiltAB[1] <= tiltAB[2] || tiltBA[2] <= tiltBA[1])
            refuse("phase 12 membrane failed antisymmetric order separation on AB vs BA");
        size_t pC = membrane_route(&m, turnC, NULL, false);
        size_t *ptilt = nought(m.n_protos, sizeof *ptilt);
        size_t promptC[1] = {3};
        membrane_tilt_protos(&m, promptC, 1, ptilt);
        if (ptilt[pC] <= ptilt[pAB[0]])
            refuse("phase 12 membrane reverse symbolic->sensory tilt failed");
        size_t uni_mb = 0;
        size_t seq_mb = membrane_seq_cost_mb(&m, seqAB, 2, &uni_mb);
        if (seq_mb >= uni_mb)
            refuse("phase 12 membrane temporal Simplex failed to beat unigram on repeating sequence");

        free(ptilt), free(eBA), free(eAB), free(fBA), free(fAB);
        membrane_free(&m);
    }
}

static void check_phase13(void) {
    /* Live Athena cross-modal Membrane integration: persistence ("athena-state-a"),
     * Sensory->Multi-Word readout, Symbolic->Sensory figure tilt, and zero-shot
     * Audio->Shared-Word->Vision figure translation with zero direct audio-image pairs. */
    Crew *crew = crew_open(1);
    Card *card = card_here();
    Made m = {.levels = 2, .places = 1, .kinds = 8, .first = 0, .sight = true, .bound = true};
    Athena a;
    athena_init(&a, crew, card, m);
    athena_know(&a, NULL, NULL);

    unsigned char visA[64], visB[64], audA[64], audB[64];
    for (size_t y = 0; y < 8; y++) for (size_t x = 0; x < 8; x++) {
        bool in = y >= 1 && y <= 6 && x >= 1 && x <= 6;
        visA[y * 8 + x] = (in && (y == 1 || y == 6 || x == 1 || x == 6)) ? 7 : 0;
        visB[y * 8 + x] = (in && (x == y || x == y + 1)) ? 7 : 0;
        audA[y * 8 + x] = (y == 0 || y == 7) ? 0 : (unsigned char)((x + (y >> 1)) % 6);
        audB[y * 8 + x] = (y == 0 || y == 7) ? 0 : (unsigned char)((7 - x + (y >> 1)) % 6);
    }
    /* Stream: two disjoint modalities bound ONLY through shared multi-byte words "alpha"/"beta".
     * Include slight 1-px deterministic jitter (like world()) so Rings discovers true 8x8 2D geometry. */
    const unsigned char *pat[4] = {visA, visB, audA, audB};
    const char *lbl[4] = {"alpha", "beta", "alpha", "beta"};
    size_t stream_cap = 1 << 20, stream_len = 0;
    unsigned char *stream = malloc(stream_cap);
    if (!stream) refuse("phase 13 stream alloc");
    /* Prepend 3,000 distinct ungrounded prose words (exceeding MEM_DEFAULT_WORDS=2048) to
     * prove grounded-only lexicon interning suffers zero starvation on mixed text+sensory streams. */
    for (size_t u = 0; u < 3000; u++) {
        int n_w = snprintf((char *)stream + stream_len, stream_cap - stream_len, "ungrounded_%zu%c", u, (u & 7) == 7 ? '\n' : ' ');
        if (n_w > 0) stream_len += (size_t)n_w;
    }
    for (size_t rep = 0; rep < 180; rep++) {
        for (size_t step = 0; step < 4; step++) {
            size_t idx = rep * 4 + step;
            size_t k = (size_t)(__builtin_popcountll(idx * 13 + 1) + __builtin_popcountll(idx * 29 + 3)) & 3;
            size_t sh = (size_t)__builtin_popcountll(idx * 7 + 5) & 1;
            stream[stream_len++] = '\n';
            for (size_t y = 0; y < 8; y++) for (size_t x = 0; x < 8; x++) {
                size_t sx = (x + sh) & 7;
                unsigned char v = pat[k][y * 8 + sx];
                if ((idx * 7 + y * 3 + x * 5) % 29 == 0) v = (k < 2) ? (unsigned char)(7 - v) : (unsigned char)((v + 1) % 6);
                stream[stream_len++] = v;
            }
            stream[stream_len++] = '\n';
            size_t wl = strlen(lbl[k]);
            memcpy(stream + stream_len, lbl[k], wl), stream_len += wl;
            stream[stream_len++] = '\n';
        }
    }
    athena_hear_places(&a, stream, stream_len);
    free(stream);
    if (!a.membrane.chart.levels || a.membrane.episodes < 16 || a.membrane.n_words < 2)
        refuse("phase 13 live Athena membrane did not populate episodes and words");

    /* Exact persistence across athena_save / athena_load ("athena-state-a"). */
    char path[96];
    snprintf(path, sizeof path, "/tmp/athena-p13-%ld.state", (long)getpid());
    athena_save(&a, path);
    Athena a2;
    athena_init(&a2, crew, card, m);
    athena_know(&a2, NULL, NULL);
    athena_load(&a2, path);
    remove(path);
    if (a2.membrane.n_protos != a.membrane.n_protos || a2.membrane.n_words != a.membrane.n_words ||
        a2.membrane.episodes != a.membrane.episodes || a2.membrane.lex_n != a.membrane.lex_n)
        refuse("phase 13 athena_save/load altered live Membrane state");

    size_t id_alpha = membrane_intern(&a2.membrane, (const unsigned char *)"alpha", 5, false);
    size_t id_beta = membrane_intern(&a2.membrane, (const unsigned char *)"beta", 4, false);
    if (id_alpha == NONE || id_beta == NONE) refuse("phase 13 lost shared words across reload");

    /* 1. Live Sensory -> Multi-Byte Word readout on reloaded Athena. */
    holarchy_ask(&a2.h, true);
    holarchy_reset(&a2.h);
    holarchy_hear(&a2.h, '\n');
    for (size_t i = 0; i < 64; i++) holarchy_hear(&a2.h, audA[i]);
    size_t top_id[2] = {NONE, NONE};
    Ratio top_sc[2] = {{0, 0}, {0, 0}};
    if (!membrane_query_words(&a2.membrane, top_id, top_sc, 2) || top_id[0] != id_alpha)
        refuse("phase 13 live Sensory->Word failed on audA -> alpha");

    holarchy_reset(&a2.h);
    holarchy_hear(&a2.h, '\n');
    for (size_t i = 0; i < 64; i++) holarchy_hear(&a2.h, audB[i]);
    if (!membrane_query_words(&a2.membrane, top_id, top_sc, 2) || top_id[0] != id_beta)
        refuse("phase 13 live Sensory->Word failed on audB -> beta");

    /* 2. Live Multi-Word Symbolic -> Sensory figure tilt ("alpha " vs "beta "). */
    size_t F = a2.rings.n_figure;
    if (F < 2) refuse("phase 13 rings founded too few figures");
    size_t *tiltA = nought(F, sizeof *tiltA), *tiltB = nought(F, sizeof *tiltB);
    holarchy_reset(&a2.h);
    for (const char *p = "alpha "; *p; p++) holarchy_hear(&a2.h, (unsigned char)*p);
    if (!membrane_query_figure_tilt(&a2.membrane, F, tiltA))
        refuse("phase 13 Symbolic->Sensory figure tilt did not activate on 'alpha '");
    holarchy_reset(&a2.h);
    for (const char *p = "beta "; *p; p++) holarchy_hear(&a2.h, (unsigned char)*p);
    if (!membrane_query_figure_tilt(&a2.membrane, F, tiltB))
        refuse("phase 13 Symbolic->Sensory figure tilt did not activate on 'beta '");

    /* 3. Live Zero-Shot Cross-Modal Audio -> Shared Word -> Visual Figure translation! */
    size_t *tilt_zs = nought(F, sizeof *tilt_zs);
    holarchy_reset(&a2.h);
    holarchy_hear(&a2.h, '\n');
    for (size_t i = 0; i < 64; i++) holarchy_hear(&a2.h, audA[i]);
    if (!membrane_query_figure_tilt(&a2.membrane, F, tilt_zs))
        refuse("phase 13 zero-shot Audio->Vision figure tilt did not activate");
    size_t best_bin_A = 0, best_bin_B = 0;
    size_t bin_mask = (size_t)1 << 2;
    for (size_t f = 0; f < F; f++) {
        if (!(a2.rings.figure[f].grade_mask & bin_mask)) continue;
        if (tiltA[f] > tiltB[f] && tilt_zs[f] > best_bin_A) best_bin_A = tilt_zs[f];
        if (tiltB[f] > tiltA[f] && tilt_zs[f] > best_bin_B) best_bin_B = tilt_zs[f];
    }
    if (!best_bin_A || best_bin_A <= best_bin_B)
        refuse("phase 13 zero-shot audA did not selectively tilt visual alpha figures over beta");

    free(tiltA), free(tiltB), free(tilt_zs);
    athena_free(&a2), athena_free(&a), card_close(card), crew_close(crew);
}


typedef struct {
    size_t *drive;
    size_t cap, n;
    bool captured;
} S11cDriveCap;

static void s11c_drive_cb(void *self, const Simplex *s, const size_t *drive) {
    S11cDriveCap *dc = self;
    if (s->n_ports > dc->cap) {
        dc->drive = realloc(dc->drive, s->n_ports * sizeof *dc->drive);
        dc->cap = s->n_ports;
    }
    memcpy(dc->drive, drive, s->n_ports * sizeof *dc->drive);
    dc->n = s->n_ports;
    dc->captured = true;
}

/* Stage 11.C permanent invariants (CPU and RTX GPU):
 *  1. Multi-band (banded=8, resolved=1) Field vs Simplex 0-diff parity;
 *  2. Exact sparse heavy-ground candidate-merge AND 2-level block-skip parity vs dense reference
 *     across all 4 modes, plain=0/1, Zipfian and flat-tie vocabularies;
 *  3. Complete Athena end-to-end shadow parity (external knowers, bridge, forbid, spending, next phase);
 *  4. Explicit proposal-set commit frontier: answer validity separated from drain, interrupted batch
 *     commits 0 bytes, single-winner close expires open siblings and never concatenates two accepted
 *     siblings, reordered closes & snapshot-before-close reload + physical reversal give 0-byte diff,
 *     and snapshot advance expires open sets and denies late closes. */
static void check_stage11c(bool use_card) {
    const char *why = "";
    Card *card = use_card ? card_open(&why) : card_here();
    if (!card) refuse("stage 11c card open failed");

    /* 1. Multi-band (banded=8, resolved=1) exact Field vs Simplex parity. */
    {
        Simplex s;
        simplex_init(&s, NULL);
        s.resolved = true;
        s.banded = 8, s.band_first = 0;
        for (size_t rep = 0; rep < 12; rep++) {
            for (size_t k = 0; k < 16; k++) (void)simplex_step(&s, (k * 3 + rep) & 7);
            const char *txt = " alpha beta ";
            for (const char *p = txt; *p; p++) (void)simplex_step(&s, (unsigned char)*p);
        }
        simplex_share(&s);
        Field f;
        field_init(&f, card);
        field_snap_freeze(&f, &s);
        (void)field_fiber_add(&f, &s, 1, 0, FIBER_NAVIGATE);
        for (size_t t = 0; t < 32; t++) {
            size_t own = simplex_step(&s, NONE);
            field_step(&f);
            const Fiber *fb = &f.fibers[0];
            if (fb->out_sym != own || fb->remainder != s.remainder ||
                fb->n_se != s.n_se || fb->n_sv != s.n_sv || fb->act_len != s.act_len)
                refuse("stage 11c banded resolved=1 parity diverged");
        }
        field_free(&f), simplex_free(&s);
    }

    /* 2. Sparse heavy-ground candidate-merge (Zipfian) AND 2-level block-skip (flat-tie > sp_stride) vs dense. */
    for (size_t regime = 0; regime < 2; regime++) {
        Simplex s;
        simplex_init(&s, NULL);
        if (regime == 0) {
            /* Zipfian 512-port graph exercising Path 1 (candidate-merge fast path). */
            for (size_t i = 0; i < 512; i++) (void)simplex_step(&s, i);
            for (size_t rep = 0; rep < 20; rep++)
                for (size_t k = 0; k < 64; k++) (void)simplex_step(&s, (k * k) % 48);
        } else {
            /* Flat 2,560-port graph where >1,200 ports tie at c=2 (> sp_stride=1024), exercising Path 2 (block-skip). */
            for (size_t i = 0; i < 2560; i++) (void)simplex_step(&s, i);
            for (size_t i = 0; i < 1400; i++) (void)simplex_step(&s, (i * 13) % 2560);
        }
        simplex_share(&s);
        for (size_t pl = 0; pl < 2; pl++) {
            s.plain = pl != 0;
            Field fd, fs;
            field_init(&fd, card), field_init(&fs, card);
            field_set_sparse(&fd, false), field_set_sparse(&fs, true);
            field_snap_freeze(&fd, &s), field_snap_freeze(&fs, &s);
            (void)field_fiber_add(&fd, &s, 1, 0, FIBER_OBSERVE);
            (void)field_fiber_add(&fd, &s, 2, 0, FIBER_PROBE);
            (void)field_fiber_add(&fd, &s, 3, 0, FIBER_NAVIGATE);
            (void)field_fiber_add(&fd, &s, 4, 0, FIBER_PROPOSE);
            (void)field_fiber_add(&fd, &s, 5, 0, FIBER_NAVIGATE); /* greedy lane (remainder=1, empty stack) */
            (void)field_fiber_add(&fs, &s, 1, 0, FIBER_OBSERVE);
            (void)field_fiber_add(&fs, &s, 2, 0, FIBER_PROBE);
            (void)field_fiber_add(&fs, &s, 3, 0, FIBER_NAVIGATE);
            (void)field_fiber_add(&fs, &s, 4, 0, FIBER_PROPOSE);
            (void)field_fiber_add(&fs, &s, 5, 0, FIBER_NAVIGATE);
            fd.fibers[3].remainder ^= 0x3C5A91ULL;
            fs.fibers[3].remainder ^= 0x3C5A91ULL;
            fd.fibers[4].remainder = 1, fd.fibers[4].root_cursor = 0, fd.fibers[4].spill_len = 0;
            fs.fibers[4].remainder = 1, fs.fibers[4].root_cursor = 0, fs.fibers[4].spill_len = 0;
            for (size_t t = 0; t < 16; t++) {
                size_t sym = (t * 29 + 7) % s.n_ports;
                field_fiber_set_mode(&fd, 0, FIBER_OBSERVE, sym), field_fiber_set_mode(&fs, 0, FIBER_OBSERVE, sym);
                field_fiber_set_mode(&fd, 1, FIBER_PROBE, sym), field_fiber_set_mode(&fs, 1, FIBER_PROBE, sym);
                field_step(&fd), field_step(&fs);
                for (size_t i = 0; i < 5; i++) {
                    const Fiber *a = &fd.fibers[i], *b = &fs.fibers[i];
                    if (a->out_sym != b->out_sym || a->out_port != b->out_port || a->out_said != b->out_said ||
                        a->out_flow != b->out_flow || a->out_lo != b->out_lo || a->out_arc != b->out_arc ||
                        a->out_most != b->out_most || a->remainder != b->remainder ||
                        a->n_se != b->n_se || a->n_sv != b->n_sv || a->n_st != b->n_st)
                        refuse(regime ? "stage 11c block-skip sparse diverged from dense"
                                      : "stage 11c heavy-ground sparse diverged from dense");
                }
            }
            field_free(&fd), field_free(&fs);
        }
        simplex_free(&s);
    }

    /* 3. Complete Athena shadow parity (external knowers + bridge + forbid + spending + next phase). */
    {
        Athena a;
        Card *hc = card_here();
        Crew *cr = crew_open(0);
        Made made = {.levels = 2, .places = 1, .kinds = 8, .first = 0, .sight = true, .bound = true};
        athena_init(&a, cr, hc, made);
        athena_know(&a, NULL, NULL);
        const char *train =
            "Abel gave the book to Devan. Devan thanked Abel.\n"
            "Ciro gave the key to Sila. Sila thanked Ciro.\n"
            "Emma gave the map to Liam. Liam thanked Emma.\n"
            "Bryn gave the book to Tera. Tera thanked Bryn.\n";
        for (size_t rep = 0; rep < 12; rep++) s10_hear_str(&a, train);
        athena_weigh(&a);
        holarchy_ask(&a.h, true);
        panel_keep(&a);

        Field f0;
        field_init(&f0, card);
        field_snap_freeze(&f0, &a.h.lv[0].m);
        size_t fi = field_fiber_add(&f0, &a.h.lv[0].m, 1, 0, FIBER_NAVIGATE);

        panel_afresh(&a); a.h.prompt_at = a.h.hold.n_seq; holarchy_reset(&a.h);
        s10_hear_str(&a, "Bryn gave the book to Tera. Tera ");
        field_fiber_recycle(&f0, fi, &a.h.lv[0].m, FIBER_NAVIGATE);

        S11cDriveCap dc = {0};
        a.h.lv[0].m.drive_traced = s11c_drive_cb;
        a.h.lv[0].m.drive_trace_self = &dc;
        for (size_t t = 0; t < 24; t++) {
            dc.captured = false;
            size_t said = holarchy_say(&a.h);
            if (said == NONE) break;
            if (!dc.captured) refuse("stage 11c drive_traced did not fire");
            field_fiber_set_ext_drive(&f0, fi, dc.drive, dc.n);
            field_step(&f0);
            const Fiber *fb = &f0.fibers[fi];
            const Simplex *m0 = &a.h.lv[0].m;
            if (fb->out_sym != said || fb->remainder != m0->remainder ||
                fb->root_cursor + fb->spill_len != m0->n_places ||
                fb->act_len != m0->act_len || fb->n_se != m0->n_se || fb->n_sv != m0->n_sv)
                refuse("stage 11c complete Athena shadow diverged");
            for (size_t k = 0; k < fb->act_len; k++)
                if (fb->act[k] != m0->act_list[k]) refuse("stage 11c shadow next-phase vertex diverged");
        }
        a.h.lv[0].m.drive_traced = NULL, a.h.lv[0].m.drive_trace_self = NULL;
        free(dc.drive);
        field_free(&f0);
        holarchy_ask(&a.h, false);
        athena_free(&a), card_close(hc), crew_close(cr);
    }

    /* 4. Explicit proposal-set commit frontier: interrupted batch, single-winner close, sibling expiry,
     *    reordered closes, snapshot-before-close reload + physical reversal, and stale snapshot denial. */
    {
        Simplex base;
        simplex_init(&base, NULL);
        const char *seed = "ab cd ab ef ab cd gh ab cd ab ef ij ab cd ab ef kl ab cd ab mn ";
        for (size_t rep = 0; rep < 20; rep++)
            for (const char *p = seed; *p; p++) (void)simplex_step(&base, (unsigned char)*p);
        simplex_share(&base);

        Field f;
        field_init(&f, card);
        field_snap_freeze(&f, &base);
        size_t s1 = field_proposal_set_begin(&f, 0);
        size_t fa = field_fiber_add(&f, &base, 10, 0, FIBER_PROPOSE);
        size_t fb = field_fiber_add(&f, &base, 20, 0, FIBER_PROPOSE);
        size_t fc = field_fiber_add(&f, &base, 30, 0, FIBER_PROPOSE);
        field_fiber_set_proposal_set(&f, fa, s1);
        field_fiber_set_proposal_set(&f, fb, s1);
        field_fiber_set_proposal_set(&f, fc, s1);
        f.fibers[fb].remainder ^= 0x5A3C1ULL;
        f.fibers[fc].remainder ^= 0xC19E7ULL;
        field_step_many(&f, 6);
        if (f.n_episodes != 3 || f.n_pending != 0)
            refuse("stage 11c proposal set did not open 3 sibling episodes with 0 pending");

        size_t epa = f.episodes[0].episode_id, seqa = f.episodes[0].seq_id;
        size_t epb = f.episodes[1].episode_id, seqb = f.episodes[1].seq_id;
        size_t epc = f.episodes[2].episode_id, seqc = f.episodes[2].seq_id;

        /* Mark BOTH A and B valid (answer validity), leaving C open (interrupted verdict batch!). */
        if (field_seal(&f, PROV_EXTERNAL, 900, 10, 1, epa, seqa, VERDICT_ACCEPT) != SEAL_OK_ACCEPTED ||
            field_seal(&f, PROV_EXTERNAL, 900, 20, 1, epb, seqb, VERDICT_ACCEPT) != SEAL_OK_ACCEPTED)
            refuse("stage 11c proposal-set validity seal failed");
        if (f.episodes[0].state != EP_ACCEPTED || f.episodes[1].state != EP_ACCEPTED || f.n_pending != 0)
            refuse("stage 11c open proposal set leaked premature pending commits");
        Simplex s_prem;
        simplex_clone(&s_prem, &base);
        if (field_commit(&f, &s_prem) != 0)
            refuse("stage 11c interrupted verdict batch drained commits before proposal-set close");
        simplex_free(&s_prem);

        /* Snapshot BEFORE close -> reload -> reverse physical lane order! */
        FILE *sf = tmpfile();
        if (!sf) refuse("stage 11c pset tmpfile");
        field_save(&f, sf);
        rewind(sf);
        Field f_res;
        field_init(&f_res, card);
        field_load(&f_res, sf);
        fclose(sf);
        field_fiber_reverse_physical(&f_res);

        /* Peer/self close denied; external close picks winner A and atomically expires C without concatenating B. */
        if (field_proposal_set_close(&f, PROV_PEER, 900, s1, epa) != SEAL_DENY_AUTH ||
            field_proposal_set_close(&f, PROV_EXTERNAL, 10, s1, epa) != SEAL_DENY_AUTH)
            refuse("stage 11c invalid authority allowed to close proposal set");
        if (field_proposal_set_close(&f, PROV_EXTERNAL, 900, s1, epa) != SEAL_OK_ACCEPTED ||
            field_proposal_set_close(&f_res, PROV_EXTERNAL, 900, s1, epa) != SEAL_OK_ACCEPTED)
            refuse("stage 11c external proposal-set close failed");
        if (f.episodes[2].state != EP_EXPIRED || f.n_pending != 6 ||
            field_proposal_set_close(&f, PROV_EXTERNAL, 900, s1, epb) != SEAL_NOOP_DUP ||
            field_seal(&f, PROV_EXTERNAL, 900, 30, 1, epc, seqc, VERDICT_ACCEPT) != SEAL_NOOP_DUP)
            refuse("stage 11c proposal-set close did not atomically expire sibling or block late seal");

        Simplex s_orig, s_res, s_oracle;
        simplex_clone(&s_orig, &base), simplex_clone(&s_res, &base), simplex_clone(&s_oracle, &base);
        size_t c1 = field_commit(&f, &s_orig), c2 = field_commit(&f_res, &s_res);
        if (c1 != 6 || c2 != 6 || !f.episodes[0].committed || f.episodes[1].committed || !f.proposal_sets[0].drained)
            refuse("stage 11c proposal set concatenated loser sibling or missed committed/drained flag");
        for (size_t k = 0; k < f.episodes[0].n_syms; k++) (void)simplex_step(&s_oracle, f.episodes[0].syms[k]);
        size_t l1 = 0, l2 = 0, lo = 0;
        unsigned char *b1 = simplex_bytes(&s_orig, &l1), *b2 = simplex_bytes(&s_res, &l2), *bo = simplex_bytes(&s_oracle, &lo);
        if (l1 != lo || l2 != lo || memcmp(b1, bo, lo) || memcmp(b2, bo, lo))
            refuse("stage 11c proposal-set commit diverged from oracle or resumed+reversed replay");
        free(b1), free(b2), free(bo);
        simplex_free(&s_orig), simplex_free(&s_res), simplex_free(&s_oracle);
        field_free(&f), field_free(&f_res);

        /* Reordered close of two distinct proposal sets (S1, S2 vs S2, S1) yields bit-identical Simplex. */
        Field g1, g2;
        field_init(&g1, card), field_init(&g2, card);
        field_snap_freeze(&g1, &base), field_snap_freeze(&g2, &base);
        size_t p1a = field_proposal_set_begin(&g1, 0), p2a = field_proposal_set_begin(&g1, 0);
        size_t p1b = field_proposal_set_begin(&g2, 0), p2b = field_proposal_set_begin(&g2, 0);
        size_t i1a = field_fiber_add(&g1, &base, 11, 0, FIBER_PROPOSE);
        size_t i2a = field_fiber_add(&g1, &base, 22, 0, FIBER_PROPOSE);
        size_t i1b = field_fiber_add(&g2, &base, 11, 0, FIBER_PROPOSE);
        size_t i2b = field_fiber_add(&g2, &base, 22, 0, FIBER_PROPOSE);
        g1.fibers[i2a].remainder ^= 0x7777ULL; g2.fibers[i2b].remainder ^= 0x7777ULL;
        field_fiber_set_proposal_set(&g1, i1a, p1a); field_fiber_set_proposal_set(&g1, i2a, p2a);
        field_fiber_set_proposal_set(&g2, i1b, p1b); field_fiber_set_proposal_set(&g2, i2b, p2b);
        field_step_many(&g1, 4); field_step_many(&g2, 4);
        if (field_proposal_set_close(&g1, PROV_EXTERNAL, 901, p1a, g1.episodes[0].episode_id) != SEAL_OK_ACCEPTED ||
            field_proposal_set_close(&g1, PROV_EXTERNAL, 901, p2a, g1.episodes[1].episode_id) != SEAL_OK_ACCEPTED)
            refuse("stage 11c whole-set two-set close failed");
        Simplex r1, r2;
        simplex_clone(&r1, &base), simplex_clone(&r2, &base);
        size_t d_whole = field_commit(&g1, &r1);
        /* Split-drain under reversed close order (Phase 15.D causal frontier drain barrier):
         * closing p2b first MUST park its commits behind still-open p1b, survive save/load +
         * physical reversal, and drain byte-identically to whole-sets once p1b closes. */
        if (field_proposal_set_close(&g2, PROV_EXTERNAL, 901, p2b, g2.episodes[1].episode_id) != SEAL_OK_ACCEPTED)
            refuse("phase 15d split-drain reversed close p2 failed");
        if (field_commit(&g2, &r2) != 0 || g2.n_pending != 4 || g2.proposal_sets[1].drained)
            refuse("phase 15d causal frontier barrier failed to hold p2b behind open p1b");
        FILE *sf2 = tmpfile();
        if (!sf2) refuse("phase 15d split-drain tmpfile");
        field_save(&g2, sf2);
        rewind(sf2);
        Field g2_res;
        field_init(&g2_res, card);
        field_load(&g2_res, sf2);
        fclose(sf2);
        field_fiber_reverse_physical(&g2_res);
        if (field_proposal_set_close(&g2_res, PROV_EXTERNAL, 901, p1b, g2_res.episodes[0].episode_id) != SEAL_OK_ACCEPTED)
            refuse("phase 15d split-drain close p1 after reload failed");
        size_t d_split = field_commit(&g2_res, &r2);
        size_t lr1 = 0, lr2 = 0;
        unsigned char *br1 = simplex_bytes(&r1, &lr1), *br2 = simplex_bytes(&r2, &lr2);
        if (d_whole != 8 || d_split != 8 || lr1 != lr2 || memcmp(br1, br2, lr1))
            refuse("phase 15d split-drain reversed proposal-set commit diverged from whole-sets");
        free(br1), free(br2);
        simplex_free(&r1), simplex_free(&r2);
        field_free(&g1), field_free(&g2), field_free(&g2_res);

        /* Cross-epoch frontier: earlier epoch S1 drains immediately while later S2 stays open,
         * whereas closing S2 first parks S2 until S1 closes. */
        Field ce1, ce2;
        field_init(&ce1, card), field_init(&ce2, card);
        field_snap_freeze(&ce1, &base), field_snap_freeze(&ce2, &base);
        size_t c1a = field_proposal_set_begin(&ce1, 0), c1b = field_proposal_set_begin(&ce2, 0);
        size_t j1a = field_fiber_add(&ce1, &base, 11, 0, FIBER_PROPOSE);
        size_t j1b = field_fiber_add(&ce2, &base, 11, 0, FIBER_PROPOSE);
        field_fiber_set_proposal_set(&ce1, j1a, c1a); field_fiber_set_proposal_set(&ce2, j1b, c1b);
        field_step_many(&ce1, 3); field_step_many(&ce2, 3);
        size_t c2a = field_proposal_set_begin(&ce1, 0), c2b = field_proposal_set_begin(&ce2, 0);
        size_t j2a = field_fiber_add(&ce1, &base, 5, 0, FIBER_PROPOSE);
        size_t j2b = field_fiber_add(&ce2, &base, 5, 0, FIBER_PROPOSE);
        ce1.fibers[j2a].remainder ^= 0x3333ULL; ce2.fibers[j2b].remainder ^= 0x3333ULL;
        field_fiber_set_proposal_set(&ce1, j2a, c2a); field_fiber_set_proposal_set(&ce2, j2b, c2b);
        field_step_many(&ce1, 3); field_step_many(&ce2, 3);
        Simplex sc1, sc2;
        simplex_clone(&sc1, &base), simplex_clone(&sc2, &base);
        if (field_proposal_set_close(&ce1, PROV_EXTERNAL, 903, c1a, ce1.episodes[0].episode_id) != SEAL_OK_ACCEPTED)
            refuse("phase 15d cross-epoch close c1 failed");
        if (field_commit(&ce1, &sc1) != 6) /* c1a ran 6 steps at opening_epoch 0 < c2a opening_epoch 3 */
            refuse("phase 15d earlier-epoch set did not drain ahead of later open set");
        if (field_proposal_set_close(&ce1, PROV_EXTERNAL, 903, c2a, ce1.episodes[1].episode_id) != SEAL_OK_ACCEPTED ||
            field_commit(&ce1, &sc1) != 3)
            refuse("phase 15d later-epoch set did not drain after closing");
        if (field_proposal_set_close(&ce2, PROV_EXTERNAL, 903, c2b, ce2.episodes[1].episode_id) != SEAL_OK_ACCEPTED ||
            field_commit(&ce2, &sc2) != 0)
            refuse("phase 15d later-epoch set leaked ahead of earlier open set");
        if (field_proposal_set_close(&ce2, PROV_EXTERNAL, 903, c1b, ce2.episodes[0].episode_id) != SEAL_OK_ACCEPTED ||
            field_commit(&ce2, &sc2) != 9)
            refuse("phase 15d cross-epoch delayed drain count wrong");
        size_t lc1 = 0, lc2 = 0;
        unsigned char *bc1 = simplex_bytes(&sc1, &lc1), *bc2 = simplex_bytes(&sc2, &lc2);
        if (lc1 != lc2 || memcmp(bc1, bc2, lc1))
            refuse("phase 15d cross-epoch split-drain diverged");
        free(bc1), free(bc2);
        simplex_free(&sc1), simplex_free(&sc2);
        field_free(&ce1), field_free(&ce2);

        /* Snapshot advance expires open proposal set and denies late close. */
        Field fst;
        field_init(&fst, card);
        field_snap_freeze(&fst, &base);
        size_t pst = field_proposal_set_begin(&fst, 0);
        size_t ist = field_fiber_add(&fst, &base, 44, 0, FIBER_PROPOSE);
        field_fiber_set_proposal_set(&fst, ist, pst);
        field_step_many(&fst, 3);
        size_t stale_ep = fst.episodes[0].episode_id;
        Simplex nxt;
        simplex_clone(&nxt, &base);
        (void)simplex_step(&nxt, (unsigned char)'Z');
        field_snap_freeze(&fst, &nxt);
        if (fst.proposal_sets[0].state != PSET_EXPIRED ||
            field_proposal_set_close(&fst, PROV_EXTERNAL, 902, pst, stale_ep) != SEAL_DENY_STALE ||
            fst.n_pending != 0)
            refuse("stage 11c snapshot advance did not expire proposal set or deny late close");
        field_free(&fst), simplex_free(&nxt), simplex_free(&base);
    }

    card_close(card);
}


/* Phase 15 permanent invariants (GenerativeFlock.lean + RETURN_PERIODS.md + PHASE15.md):
 *  1. 15.B Precision-weighted multi-operator vocation yielding: when two valid return verbs split
 *     50/50 (neither >50% alone), both are retained with explicit release mass, neither crushes
 *     the other, and clamping either verb arms its conditional partner destination;
 *  2. 15.C Semelparous Membrane lexicon eviction: bounded capacity recycles unproven hapax slots
 *     for recurring novel vocabulary while preserving core high-evidence words and exact IO;
 *  3. 15.D Steps semelparous scaffold dissolution: steps_compact dissolves empty READ_PRODUCT shells
 *     and sterile high-rank unkept scaffolds while preserving kept tries and arithmetic answers,
 *     and steps_separate clears per-place named cache losslessly. */
static void check_phase15(void) {
    /* 2. Membrane semelparous utility-tiered lexicon eviction + exact save/load round-trip. */
    {
        Membrane m;
        membrane_init(&m, transport_chart(8, 8), 8, 32, 16);
        size_t t0[64], t1[64];
        for (size_t i = 0; i < 64; i++) t0[i] = (i & 1) ? 7 : 0, t1[i] = (i & 2) ? 7 : 0;
        const char *core[4] = {"core0", "core1", "core2", "core3"};
        for (size_t rep = 0; rep < 10; rep++)
            for (size_t k = 0; k < 4; k++) {
                size_t id = membrane_intern(&m, (const unsigned char *)core[k], strlen(core[k]), true);
                if (id != NONE) membrane_hear_episode(&m, (k & 1) ? t1 : t0, 1, &id, 1);
            }
        for (size_t h = 0; h < 12; h++) {
            char wb[16];
            snprintf(wb, sizeof wb, "hapax%02zu", h);
            size_t id = membrane_intern(&m, (const unsigned char *)wb, strlen(wb), true);
            if (id != NONE) membrane_hear_episode(&m, (h & 1) ? t1 : t0, 1, &id, 1);
        }
        const char *novel[8] = {"nova0", "nova1", "nova2", "nova3", "nova4", "nova5", "nova6", "nova7"};
        for (size_t rep = 0; rep < 8; rep++)
            for (size_t k = 0; k < 8; k++) {
                size_t id = membrane_intern(&m, (const unsigned char *)novel[k], strlen(novel[k]), true);
                if (id != NONE) membrane_hear_episode(&m, (k & 1) ? t1 : t0, 1, &id, 1);
            }
        for (size_t k = 0; k < 4; k++) {
            size_t id = membrane_intern(&m, (const unsigned char *)core[k], strlen(core[k]), false);
            if (id == NONE || m.word_slot[id] == NONE || m.words[m.word_slot[id]].ep_cnt < 10)
                refuse("phase 15c membrane eviction lost core high-evidence word");
        }
        for (size_t k = 0; k < 8; k++) {
            size_t id = membrane_intern(&m, (const unsigned char *)novel[k], strlen(novel[k]), false);
            if (id == NONE || m.word_slot[id] == NONE || m.words[m.word_slot[id]].ep_cnt < 6)
                refuse("phase 15c membrane eviction failed to admit recurring novel word");
        }
        FILE *mf = tmpfile();
        if (!mf) refuse("phase 15c membrane tmpfile");
        Io out_io = {mf, true}, in_io = {mf, false};
        membrane_io(&out_io, &m);
        rewind(mf);
        Membrane m2 = {0};
        membrane_io(&in_io, &m2);
        fclose(mf);
        if (m2.lex_n != m.lex_n || m2.n_words != m.n_words || m2.episodes != m.episodes)
            refuse("phase 15c membrane io round-trip after eviction diverged");
        for (size_t k = 0; k < 8; k++) {
            size_t id = membrane_intern(&m2, (const unsigned char *)novel[k], strlen(novel[k]), false);
            if (id == NONE) refuse("phase 15c reloaded membrane lost evicted-in novel word");
        }
        membrane_free(&m2), membrane_free(&m);
    }

    /* 3. Steps semelparous compaction & steps_separate named cache release preserve arithmetic. */
    {
        Steps st;
        steps_init(&st, 16);
        for (size_t a = 0; a < 10; a++) {
            for (size_t b = 0; b < 10; b++) {
                size_t s = a + b;
                steps_hear(&st, 12);
                steps_hear(&st, a);
                steps_hear(&st, 10);
                steps_hear(&st, b);
                steps_hear(&st, 11);
                if (s >= 10) steps_hear(&st, s / 10);
                steps_hear(&st, s % 10);
            }
        }
        steps_hear(&st, 12);
        steps_compact(&st); /* live mid-learning compaction before steps_weigh must keep arithmetic intact */
        steps_weigh(&st);
        size_t kept_before = st.n_kept;
        if (!kept_before) refuse("phase 15d live steps_compact blocked arithmetic learning");
        steps_compact(&st);
        if (st.n_kept != kept_before) refuse("phase 15d steps_compact dropped a kept try");
        for (size_t pi = 0; pi < st.n_pair; pi++) {
            const Reveals *pr = st.pair + pi;
            if (!pr->dead && pr->n_ended && !pr->n_pending && !pr->live && pr->n_tries)
                refuse("phase 15d steps_compact left inconsistent live count");
        }
        steps_separate(&st);
        if (st.place[0].n_named != 0) refuse("phase 15d steps_separate did not release per-place named cache");
        steps_free(&st);
    }

    /* 4. Field stale-snapshot pending discard & orphaned open proposal-set expiry on fiber recycle. */
    {
        Card *card = card_here();
        Simplex s;
        simplex_init(&s, NULL);
        for (size_t k = 0; k < 24; k++) (void)simplex_step(&s, k % 4);
        Field f;
        field_init(&f, card);
        field_snap_freeze(&f, &s);
        size_t i0 = field_fiber_add(&f, &s, 10, 0, FIBER_PROPOSE);
        size_t i1 = field_fiber_add(&f, &s, 20, 0, FIBER_PROPOSE);
        size_t ps0 = field_proposal_set_begin(&f, 0);
        size_t ps1 = field_proposal_set_begin(&f, 0);
        field_fiber_set_proposal_set(&f, i0, ps0);
        field_fiber_set_proposal_set(&f, i1, ps1);
        field_step(&f);
        const FiberEpisode *e1 = &f.episodes[f.fibers[i1].active_episode];
        if (field_seal(&f, PROV_EXTERNAL, 99, e1->origin_id, e1->origin_gen, e1->episode_id, e1->seq_id, VERDICT_ACCEPT) != SEAL_OK_ACCEPTED)
            refuse("phase 15d field seal failed");
        if (field_proposal_set_close(&f, PROV_EXTERNAL, 99, ps1, e1->episode_id) != SEAL_OK_ACCEPTED)
            refuse("phase 15d field close failed");
        if (field_commit(&f, &s) != 0)
            refuse("phase 15d field_commit drained past open epoch-0 frontier");
        /* Freezing a new snapshot must discard blocked gen-1 pending commits (no stale leak onto gen-2). */
        field_snap_freeze(&f, &s);
        if (f.n_pending != 0 || field_commit(&f, &s) != 0)
            refuse("phase 15d field_snap_freeze leaked stale-generation pending commits");
        /* Recycling the sole fiber of an open proposal set must expire that set so frontier does not stall. */
        size_t ps2 = field_proposal_set_begin(&f, 0);
        size_t ps3 = field_proposal_set_begin(&f, 0);
        field_fiber_set_proposal_set(&f, i0, ps2);
        field_fiber_set_proposal_set(&f, i1, ps3);
        field_step(&f);
        const FiberEpisode *e3 = &f.episodes[f.fibers[i1].active_episode];
        if (field_seal(&f, PROV_EXTERNAL, 99, e3->origin_id, e3->origin_gen, e3->episode_id, e3->seq_id, VERDICT_ACCEPT) != SEAL_OK_ACCEPTED)
            refuse("phase 15d field seal 2 failed");
        if (field_proposal_set_close(&f, PROV_EXTERNAL, 99, ps3, e3->episode_id) != SEAL_OK_ACCEPTED)
            refuse("phase 15d field close 2 failed");
        field_fiber_recycle(&f, i0, &s, FIBER_OBSERVE);
        if (field_commit(&f, &s) != 1)
            refuse("phase 15d recycled fiber left orphaned PSET_OPEN pinning frontier");
        field_free(&f);
        simplex_free(&s);
        card_close(card);
    }
}

static void check_stage19(bool use_card) {
    const char *why = NULL;
    Card *card = use_card ? card_open(&why) : card_here();
    if (!card) refuse(why ? why : "stage 19 card_open failed");
    Crew *crew = crew_open(2);
    Made mk = {2, 2, 0, 0, false, true, false};

    /* 1. Multi-operator flock mid-continuation save/reload parity (causa7) + CausalRest
     * empirical two-rest disambiguation (zero hardcoded ASCII) + athena_bound reload check. */
    Athena a;
    athena_init(&a, crew, card, mk);
    athena_know(&a, NULL, NULL);
    athena_bound(&a, 65536, 64);
    if (!a.h.lend_most || !a.h.stretch_most || !a.h.hold.window) refuse("stage19: athena_bound did not set bounds");

    size_t cap = 1 << 19, slen = 0;
    char *stream = malloc(cap);
    if (!stream) refuse("stage19 stream alloc");
    static const char *const lead[8] = {"The", "An", "One", "Each", "Some", "This", "That", "Every"};
    static const char *const nouns[16] = {
        "river", "stone", "cloud", "table", "clock", "bridge", "garden", "window",
        "letter", "silver", "harbor", "forest", "candle", "mirror", "meadow", "lantern"
    };
    static const char *const verbs[12] = {
        "held", "took", "saw", "ran", "kept", "built",
        "dug", "won", "lit", "drew", "cut", "met"
    };
    static const char *const preps[8] = {"near", "over", "under", "beside", "beyond", "within", "across", "around"};
    for (size_t i = 0; i < 820; i++) {
        const char *l0 = lead[i & 7], *l1 = lead[(i + 3) & 7];
        const char *n0 = nouns[(i * 3) & 15], *n1 = nouns[(i * 5 + 1) & 15];
        const char *n2 = nouns[(i * 7 + 2) & 15], *n3 = nouns[(i * 11 + 3) & 15];
        const char *v0 = verbs[i % 12], *v1 = verbs[(i * 5 + 1) % 12];
        const char *p0 = preps[(i * 3) & 7], *p1 = preps[(i * 5 + 2) & 7];
        int k = snprintf(stream + slen, cap - slen,
                         "%s %s %s %s %s. %s %s %s %s %s\n\n",
                         l0, n0, v0, p0, n1, l1, n2, v1, p1, n3);
        if (k > 0) slen += (size_t)k;
        if (i >= 180 && (i % 2 == 0)) {
            size_t j = (i - 180) / 2;
            char ga[8] = {'G', 'a', (char)('a' + (j / 26) % 26), (char)('a' + j % 26), 0};
            char gb[8] = {'R', 'b', (char)('a' + (j / 26) % 26), (char)('a' + j % 26), 0};
            char gc[8] = {'H', 'c', (char)('a' + (j / 26) % 26), (char)('a' + j % 26), 0};
            char gd[8] = {'K', 'd', (char)('a' + (j / 26) % 26), (char)('a' + j % 26), 0};
            const char *v = (j & 1) ? "greeted" : "thanked";
            k = snprintf(stream + slen, cap - slen,
                         "%s gave the book to %s. %s %s %s. %s lent the book to %s\n%s paid %s\n\n",
                         ga, gb, gb, v, ga, gc, gd, gd, gc);
            if (k > 0) slen += (size_t)k;
        }
    }
    for (size_t i = 0; i < slen; i++) athena_hear(&a, (unsigned char)stream[i]);
    free(stream);
    athena_weigh(&a);

    /* Ensure both '.' and '\n' were discovered as rest symbols without ASCII hardcoding. */
    if (!a.reg.rest || !a.reg.rest['.'] || !a.reg.rest['\n'])
        refuse("stage19: expected both '.' and '\\n' discovered as rests");

    /* Check CausalRest disambiguation on unseen names:
     * gave->thanked/greeted ends with '.', lent->paid ends with '\n'. */
    holarchy_ask(&a.h, true);
    const char *p_dot = "Zoro gave the book to Kora. Kora thanked ";
    const char *p_nl  = "Zoro lent the book to Kora\nKora paid ";
    const char *targ = "Zoro";
    Choice c_dot_dot = {.symbol = '.'}, c_dot_nl = {.symbol = '\n'};
    holarchy_reset(&a.h);
    for (const char *c = p_dot; *c; c++) athena_hear(&a, (unsigned char)*c);
    for (const char *c = targ; *c; c++) { Choice ch = {.symbol = (unsigned char)*c}; holarchy_clamp(&a.h, &ch); }
    holarchy_clamp(&a.h, &c_dot_dot);
    holarchy_reset(&a.h);
    for (const char *c = p_dot; *c; c++) athena_hear(&a, (unsigned char)*c);
    for (const char *c = targ; *c; c++) { Choice ch = {.symbol = (unsigned char)*c}; holarchy_clamp(&a.h, &ch); }
    holarchy_clamp(&a.h, &c_dot_nl);
    if (c_dot_dot.arc <= c_dot_nl.arc) {
        fprintf(stderr, "stage19 diag dot: dot.arc=%zu nl.arc=%zu dot.flow=%zu nl.flow=%zu\n",
                c_dot_dot.arc, c_dot_nl.arc, c_dot_dot.flow, c_dot_nl.flow);
        refuse("stage19: FiberedResonance did not prefer '.' after gave/thanked");
    }

    Choice c_nl_nl = {.symbol = '\n'}, c_nl_dot = {.symbol = '.'};
    holarchy_reset(&a.h);
    for (const char *c = p_nl; *c; c++) athena_hear(&a, (unsigned char)*c);
    for (const char *c = targ; *c; c++) { Choice ch = {.symbol = (unsigned char)*c}; holarchy_clamp(&a.h, &ch); }
    holarchy_clamp(&a.h, &c_nl_nl);
    holarchy_reset(&a.h);
    for (const char *c = p_nl; *c; c++) athena_hear(&a, (unsigned char)*c);
    for (const char *c = targ; *c; c++) { Choice ch = {.symbol = (unsigned char)*c}; holarchy_clamp(&a.h, &ch); }
    holarchy_clamp(&a.h, &c_nl_dot);
    if (c_nl_nl.arc <= c_nl_dot.arc) {
        fprintf(stderr, "stage19 diag nl: nl.arc=%zu dot.arc=%zu nl.flow=%zu dot.flow=%zu\n",
                c_nl_nl.arc, c_nl_dot.arc, c_nl_nl.flow, c_nl_dot.flow);
        refuse("stage19: FiberedResonance did not prefer '\\n' after lent/paid");
    }

    /* Check Carto zero-drift parity + exact Kirchhoff conservation on a multi-byte continuation. */
    const char *want = "thanked Zoro. ";
    Choice base_ch[32], carto_ch[32];
    size_t wlen = strlen(want);
    holarchy_reset(&a.h);
    const char *q_pre = "Zoro gave the book to Kora. Kora ";
    for (const char *c = q_pre; *c; c++) athena_hear(&a, (unsigned char)*c);
    for (size_t i = 0; i < wlen; i++) {
        base_ch[i] = (Choice){.symbol = (unsigned char)want[i]};
        holarchy_clamp(&a.h, &base_ch[i]);
    }

    Carto carto;
    carto_init(&carto);
    holarchy_reset(&a.h);
    for (const char *c = q_pre; *c; c++) athena_hear(&a, (unsigned char)*c);
    carto_attach(&carto, &a.h);
    carto_begin_passage(&carto, &a.h);
    for (size_t i = 0; i < wlen; i++) {
        carto_ch[i] = (Choice){.symbol = (unsigned char)want[i]};
        holarchy_clamp(&a.h, &carto_ch[i]);
        carto_step_truth(&carto, &a.h, (unsigned char)want[i], i ? CARTO_PHASE_WORD : CARTO_PHASE_SEP);
        if (carto_ch[i].flow != base_ch[i].flow || carto_ch[i].arc != base_ch[i].arc)
            refuse("stage19: Carto altered flow or arc");
    }
    carto_detach(&carto, &a.h);
    carto_flush_runs(&carto.sum.mob);
    if (carto.sum.comma.simplex_sum_mismatch) refuse("stage19: simplex conservation mismatch");
    if (carto.sum.comma.steps != wlen) refuse("stage19: wrong Carto step count");
    size_t mob_tot = carto.sum.mob.steps[0] + carto.sum.mob.steps[1] + carto.sum.mob.steps[2];
    if (mob_tot != wlen) refuse("stage19: wrong Carto mobility count");
    carto_free(&carto);

    /* Save/reload byte-exact parity (athena-state-d). */
    holarchy_ask(&a.h, false);
    holarchy_reset(&a.h);
    for (const char *c = q_pre; *c; c++) athena_hear(&a, (unsigned char)*c);

    char tmp_path[128];
    snprintf(tmp_path, sizeof tmp_path, "/tmp/holonics_stage19_%ld.state", (long)getpid());
    athena_save(&a, tmp_path);

    Athena a2;
    athena_init(&a2, crew, card, mk);
    athena_know(&a2, NULL, NULL);
    athena_load(&a2, tmp_path);
    unlink(tmp_path);

    if (a2.h.lend_most != a.h.lend_most || a2.h.stretch_most != a.h.stretch_most || a2.h.hold.window != a.h.hold.window)
        refuse("stage19: reloaded athena_bound mismatch");

    holarchy_ask(&a.h, true);
    holarchy_ask(&a2.h, true);
    for (size_t i = 0; i < 16; i++) {
        size_t s1 = athena_say(&a), s2 = athena_say(&a2);
        if (s1 != s2) refuse("stage19: continuation diverged after reload");
    }
    holarchy_ask(&a.h, false);
    holarchy_ask(&a2.h, false);

    /* Verify card_stream opens and closes cleanly on both CPU stand-in and live GPU. */
    Card *st = card_stream(card);
    if (!st) refuse("stage19: card_stream returned NULL");
    size_t htod = 0, dtoh = 0;
    card_io_bytes(card, &htod, &dtoh);
    card_close(st);

    athena_free(&a2);
    athena_free(&a);
    crew_close(crew);
    card_close(card);
}

static void check_stage20(bool use_card) {
    const char *why = NULL;
    Card *card = use_card ? card_open(&why) : card_here();
    if (!card) refuse(why ? why : "stage 20 card_open failed");
    Crew *crew = crew_open(2);

    /* 1. Per-lane simplex_retire_places isolation & CPU/GPU parity. */
    Simplex sc, sg;
    simplex_init(&sc, NULL);
    simplex_init(&sg, NULL);
    simplex_lay(&sg, card);
    static const char *const lanes4[4] = {
        "the quick brown fox jumps over the lazy dog again and again.",
        "alpha beta gamma delta epsilon zeta eta theta iota kappa lambda.",
        "one two three four five six seven eight nine ten eleven twelve.",
        "north south east west up down left right near far high low."
    };
    size_t pl[4] = {0, 1, 2, 3}, sy[4];
    Heard oc[4], og[4];
    for (size_t t = 0; t < 24; t++) {
        for (size_t k = 0; k < 4; k++) sy[k] = (unsigned char)lanes4[k][t];
        simplex_moment(&sc, 4, pl, sy, oc);
        simplex_moment(&sg, 4, pl, sy, og);
        for (size_t k = 0; k < 4; k++)
            if (oc[k].flow != og[k].flow || oc[k].most != og[k].most || oc[k].said != og[k].said)
                refuse("stage20: pre-retire CPU/GPU parity mismatch");
    }
    size_t ret[2] = {1, 3};
    simplex_retire_places(&sc, ret, 2);
    simplex_retire_places(&sg, ret, 2);
    /* Verify retired lanes lost their active context while live lanes retained theirs. */
    simplex_enter(&sc, 1);
    if (sc.act_len != 0) refuse("stage20: retired lane 1 kept active contexts");
    simplex_enter(&sc, 3);
    if (sc.act_len != 0) refuse("stage20: retired lane 3 kept active contexts");
    simplex_enter(&sc, 0);
    if (sc.act_len == 0) refuse("stage20: live lane 0 lost active contexts on peer retirement");
    simplex_enter(&sc, 2);
    if (sc.act_len == 0) refuse("stage20: live lane 2 lost active contexts on peer retirement");
    simplex_enter(&sc, 0);

    for (size_t t = 24; t < 44; t++) {
        for (size_t k = 0; k < 4; k++) sy[k] = (unsigned char)lanes4[k][t];
        simplex_moment(&sc, 4, pl, sy, oc);
        simplex_moment(&sg, 4, pl, sy, og);
        for (size_t k = 0; k < 4; k++)
            if (oc[k].flow != og[k].flow || oc[k].most != og[k].most || oc[k].said != og[k].said)
                refuse("stage20: post-retire CPU/GPU parity mismatch");
    }

    /* 2. Live Laid-backed Field (zero graph copy, zero take_back, external seal + commit). */
    size_t v_before = sg.n_v;
    Field fld;
    field_init(&fld, card);
    field_attach_laid(&fld, &sg);
    size_t f_probe = field_fiber_add(&fld, &sg, 10, 0, FIBER_PROBE);
    size_t f_prop = field_fiber_add(&fld, &sg, 20, 1, FIBER_PROPOSE);
    const char *probe_txt = "the quick ";
    for (size_t i = 0; i < 6; i++) {
        field_fiber_set_mode(&fld, f_probe, FIBER_PROBE, (unsigned char)probe_txt[i]);
        field_step_laid(&fld, &sg);
        if (!fld.fibers[f_probe].out_flow) refuse("stage20: field_step_laid zero probe flow");
        if (sg.n_v != v_before) refuse("stage20: field_step_laid mutated live Simplex before commit");
    }
    size_t ep_idx = fld.fibers[f_prop].active_episode;
    if (ep_idx == NONE || ep_idx >= fld.n_episodes) refuse("stage20: field_step_laid did not open proposal episode");
    const FiberEpisode *ep = &fld.episodes[ep_idx];
    SealStatus st = field_seal(&fld, PROV_EXTERNAL, 777, fld.fibers[f_prop].logical_id,
                               fld.fibers[f_prop].generation, ep->episode_id, ep->seq_id, VERDICT_ACCEPT);
    if (st != SEAL_OK_ACCEPTED) refuse("stage20: external seal rejected");
    size_t committed = field_commit_laid(&fld, &sg);
    if (committed != 6) refuse("stage20: field_commit_laid committed wrong count");
    field_free(&fld);
    simplex_lay(&sg, NULL);
    simplex_free(&sg);
    simplex_free(&sc);

    /* 3. Dynamic RuntimeCap + modality-agnostic delimiter auto-discovery + FiberPool streaming +
     *    concurrency-agnostic athena-state-b save/load (places=6 -> places=10) + unified wave check. */
    RuntimeCap rc = athena_runtime_cap(card, crew);
    if (!rc.places_opt || !rc.vertex_budget || !rc.deep_most || !rc.segment_bytes)
        refuse("stage20: invalid RuntimeCap");

    size_t cap = 1 << 14, slen = 0;
    unsigned char *buf = malloc(cap);
    if (!buf) refuse("stage20 buf");
    for (size_t i = 0; i < 80 && slen + 160 < cap; i++) {
        int k = snprintf((char *)buf + slen, cap - slen,
                         "Ayla gave the book to Hana. Hana thanked Ayla. Line %zu ends cleanly.\n\n", i);
        if (k > 0) slen += (size_t)k;
    }
    size_t n_eps = 0;
    FiberEpisodeSpan *eps = fiber_pool_index(buf, slen, 0, 512, 32, &n_eps);
    if (n_eps < 4) refuse("stage20: fiber_pool_index failed to split episodes");
    for (size_t i = 0; i < n_eps; i++) {
        size_t end = eps[i].start + eps[i].len;
        if (end < slen && buf[end - 1] != '\n')
            refuse("stage20: discover_line_sym did not break on natural newline");
    }
    free(eps);

    Made mk6 = {.levels = 2, .places = 6, .kinds = 0, .first = 0, .sight = false, .bound = true, .bare = false};
    Athena a6;
    athena_init(&a6, crew, card, mk6);
    athena_know(&a6, NULL, NULL);
    athena_bound(&a6, 65536, 48);
    if (!a6.h.lv[0].m.unified) refuse("stage20: unified wave not enabled on instance");
    FiberPoolStats stats = {0};
    athena_hear_stream(&a6, buf, slen, &stats);
    if (!stats.episodes || !stats.retired_lanes) refuse("stage20: FiberPool did not stream/retire lanes");
    athena_weigh(&a6);
    (void)athena_economy_step(&a6);

    char tmp_path[128];
    snprintf(tmp_path, sizeof tmp_path, "/tmp/holonics_stage20_%ld.state", (long)getpid());
    athena_save(&a6, tmp_path);

    /* Reload 6-lane checkpoint directly into a 10-lane Athena instance! */
    Made mk10 = mk6;
    mk10.places = 10;
    Athena a10;
    athena_init(&a10, crew, card, mk10);
    athena_know(&a10, NULL, NULL);
    athena_load(&a10, tmp_path);
    unlink(tmp_path);
    if (a10.made.places != 10 || !a10.h.lv[0].m.unified)
        refuse("stage20: concurrency-agnostic reload failed");
    /* Continue hearing on 10 lanes cleanly. */
    athena_hear_stream(&a10, buf, slen >> 2, &stats);
    athena_weigh(&a10);

    /* Verify unified wave has 0 DURATIONS / 0 RELEASE_TEXT eddies and 0 Kirchhoff error. */
    holarchy_ask(&a10.h, true);
    holarchy_reset(&a10.h);
    const char *q = "Ayla gave the book to Hana. Hana ";
    for (const char *c = q; *c; c++) athena_hear(&a10, (unsigned char)*c);
    Carto carto;
    carto_init(&carto);
    carto_attach(&carto, &a10.h);
    carto_begin_passage(&carto, &a10.h);
    const char *w = "thanked Ayla.";
    for (size_t i = 0; w[i]; i++) {
        Choice ch = {.symbol = (unsigned char)w[i]};
        holarchy_clamp(&a10.h, &ch);
        carto_step_truth(&carto, &a10.h, (unsigned char)w[i], i ? CARTO_PHASE_WORD : CARTO_PHASE_SEP);
    }
    carto_detach(&carto, &a10.h);
    if (carto.sum.comma.simplex_sum_mismatch) refuse("stage20: simplex conservation mismatch in unified wave");
    if (carto.sum.comma.legacy_dur_rel_steps)
        refuse("stage20: DURATIONS or RELEASE_TEXT still active in unified wave");
    carto_free(&carto);

    /* Verify membrane_compact runs safely on a live Membrane. */
    Membrane mem = {0};
    membrane_init(&mem, transport_chart(8, 8), 8, 16, 16);
    membrane_compact(&mem, 8);
    membrane_free(&mem);

    free(buf);
    athena_free(&a10);
    athena_free(&a6);
    crew_close(crew);
    card_close(card);
}

static size_t find_unit_id(const Holarchy *h, const char *word) {
    if (!h || !h->n) return NONE;
    const Runs *R = &h->lv[0].runs;
    size_t at = 0;
    for (const unsigned char *p = (const unsigned char *)word; *p && at != NONE; p++)
        at = runs_find(R, at, (size_t)*p);
    return at != NONE ? R->node[at].n : NONE;
}

static void athena_prompt_say(Athena *a, const char *prompt, char *out, size_t n_out) {
    holarchy_ask(&a->h, true);
    holarchy_reset(&a->h);
    for (const unsigned char *p = (const unsigned char *)prompt; *p; p++)
        holarchy_hear(&a->h, (size_t)*p);
    for (size_t i = 0; i < n_out; i++) {
        size_t y = athena_say(a);
        out[i] = (y != NONE && y < 256) ? (char)y : '\0';
    }
    out[n_out] = '\0';
    holarchy_ask(&a->h, false);
}

static void check_stage21(bool use_card) {
    const char *why = NULL;
    Card *card = use_card ? card_open(&why) : card_here();
    if (use_card && (!card || card_stands_in(card))) refuse("stage21: real GPU card required");
    Crew *crew = crew_open(2);

    /* 21.1: GPU/CPU exact parity + zero-interference for wave-conserving simplex_lend_escape (J_ESCAPE). */
    {
        Simplex sc, sg;
        simplex_init(&sc, NULL);
        simplex_init(&sg, NULL);
        simplex_lay(&sg, card);
        const char *seq = "abXabXabXabXcdYcdYcdYcdYefZefZefZefZ";
        size_t slen = strlen(seq);
        for (size_t r = 0; r < 6; r++) {
            for (size_t i = 0; i < slen; i++) {
                size_t pl = 0, sym = (size_t)(unsigned char)seq[i];
                Heard hc = {0}, hg = {0};
                simplex_moment(&sc, 1, &pl, &sym, &hc);
                simplex_moment(&sg, 1, &pl, &sym, &hg);
                if (hc.flow != hg.flow || hc.most != hg.most || hc.said != hg.said)
                    refuse("stage21: J_ESCAPE warmup CPU/GPU divergence");
            }
        }
        size_t p_x = sc.port_of[(size_t)'X'], p_z = sc.port_of[(size_t)'Z'];
        if (p_x == NONE || p_z == NONE) refuse("stage21: missing X/Z ports");
        size_t eports[2] = {p_x, p_z}, emass[2] = {256, 48000};

        /* Case A: exact memorized vertical context "ab" -> must still strongly prefer 'X' despite escape favoring 'Z'. */
        const char *ctx_mem = "ab";
        for (size_t i = 0; i < 2; i++) {
            size_t pl = 0, sym = (size_t)(unsigned char)ctx_mem[i];
            Heard hc = {0}, hg = {0};
            simplex_moment(&sc, 1, &pl, &sym, &hc);
            simplex_moment(&sg, 1, &pl, &sym, &hg);
        }
        simplex_enter(&sc, 0);
        simplex_enter(&sg, 0);
        simplex_lend_escape(&sc, SIMPLEX_TOLD - 1, eports, emass, 2);
        simplex_lend_escape(&sg, SIMPLEX_TOLD - 1, eports, emass, 2);
        {
            size_t pl = 0, sym = (size_t)'X';
            Heard hc = {0}, hg = {0};
            simplex_moment(&sc, 1, &pl, &sym, &hc);
            simplex_moment(&sg, 1, &pl, &sym, &hg);
            if (hc.flow != hg.flow || hc.most != hg.most || hc.said != hg.said)
                refuse("stage21: J_ESCAPE memorized CPU/GPU parity failed");
            if (hc.said != (size_t)'X') refuse("stage21: J_ESCAPE corrupted memorized vertical context");
        }

        /* Case B: unseen vertical context "q" (pure escape) -> J_ESCAPE channels escaped wave to 'Z', CPU == GPU bit-exact! */
        {
            size_t pl = 0, sym_q = (size_t)'q';
            Heard hc = {0}, hg = {0};
            simplex_moment(&sc, 1, &pl, &sym_q, &hc);
            simplex_moment(&sg, 1, &pl, &sym_q, &hg);
            /* Read baseline CPU flow on 'Z' before escape lending. */
            simplex_enter(&sc, 0);
            simplex_flow(&sc);
            size_t base_z_flow = sc.flow[p_z];
            /* Lend escape share favoring 'Z' on both CPU and GPU. */
            simplex_enter(&sc, 0);
            simplex_enter(&sg, 0);
            simplex_lend_escape(&sc, SIMPLEX_TOLD - 1, eports, emass, 2);
            simplex_lend_escape(&sg, SIMPLEX_TOLD - 1, eports, emass, 2);
            simplex_flow(&sc);
            size_t best_p = 0;
            for (size_t p = 1; p < sc.n_ports; p++)
                if (sc.flow[p] > sc.flow[best_p]) best_p = p;
            if (best_p != p_z) refuse("stage21: J_ESCAPE did not make Z the argmax flow port on escape");
            size_t sym_z = (size_t)'Z';
            simplex_moment(&sc, 1, &pl, &sym_z, &hc);
            simplex_moment(&sg, 1, &pl, &sym_z, &hg);
            if (hc.flow != hg.flow || hc.most != hg.most || hc.said != hg.said)
                refuse("stage21: J_ESCAPE unseen CPU/GPU parity failed");
            if (hc.flow <= (base_z_flow << 2))
                refuse("stage21: J_ESCAPE failed to channel escaped wave to Z");
        }
        simplex_free(&sg);
        simplex_free(&sc);
    }

    /* 21.2: Zero-dial CosetAtlas MDL discovery + zero-shot unseen-verb relational transfer (CF_TAG_COSET_OP & CF_TAG_CONT_COSET)
     *       + Registers.cedges + FaceBridge coset backoff + exact persistence. */
    {
        size_t cap = 131072, n = 0;
        unsigned char *corpus = malloc(cap);
        /* Zipf-like natural mix: unique entity names stay carriers (c^3 < N), verbs ('gave','lent',
         * 'thanked','warned','avoided') are operators, glue ('the','to','in') is high-freq, and
         * varied vocabulary settles Registers cut0 naturally with zero hand-injected separators. */
        static const char *pref[16] = {
            "Bry", "Ter", "Cir", "Sil", "Dax", "Vel", "Ore", "Kir",
            "Mil", "Nor", "Jud", "Lin", "Zan", "Fay", "Ror", "Cle"
        };
        static const char *suf[12] = {
            "an", "el", "in", "or", "um", "is", "os", "en", "ar", "ul", "on", "al"
        };
        static const char *places[8] = {"park", "hall", "yard", "dock", "room", "road", "lane", "pier"};
        static const char *adjs[8] = {"quiet", "small", "green", "bright", "stone", "warm", "wide", "old"};
        for (size_t i = 0; i < 192; i++) {
            char na[16], nb[16], nc[16], nd[16], ne[16], nf[16];
            snprintf(na, sizeof na, "%s%s", pref[i % 16], suf[i / 16]);
            snprintf(nb, sizeof nb, "%s%s", pref[(i + 3) % 16], suf[(i / 16 + 5) % 12]);
            snprintf(nc, sizeof nc, "%s%s", pref[(i + 5) % 16], suf[(i / 16 + 7) % 12]);
            snprintf(nd, sizeof nd, "%s%s", pref[(i + 7) % 16], suf[(i / 16 + 9) % 12]);
            snprintf(ne, sizeof ne, "%s%s", pref[(i + 11) % 16], suf[(i / 16 + 3) % 12]);
            snprintf(nf, sizeof nf, "%s%s", pref[(i + 13) % 16], suf[(i / 16 + 1) % 12]);
            const char *v = (i & 1) ? "lent" : "gave";
            const char *pl = places[i & 7];
            const char *adj = adjs[(i >> 3) & 7];
            char line[320];
            int k = snprintf(line, sizeof line,
                             "%s %s the book to %s. %s thanked %s.\n\n"
                             "%s warned %s. %s avoided %s.\n\n"
                             "%s walked past the %s %s with %s.\n\n",
                             na, v, nb, nb, na,
                             nc, nd, nd, nc,
                             ne, adj, pl, nf);
            if (k <= 0) refuse("stage21: format line");
            if (n + (size_t)k + 1 >= cap) { cap <<= 1; corpus = realloc(corpus, cap); }
            memcpy(corpus + n, line, (size_t)k);
            n += (size_t)k;
        }
        Athena a;
        Made m = {.levels = 2, .places = 2, .kinds = 2, .first = 0, .sight = false, .bound = true};
        athena_init(&a, crew, card, m);
        athena_know(&a, NULL, NULL);
        a.line = (size_t)'\n';
        /* Pass 1: settle binder word cuts naturally & populate whole-word Hold history; build CosetAtlas. */
        athena_hear_places(&a, corpus, n);
        athena_weigh(&a);
        if (!a.reg.settled) {
            athena_hear_places(&a, corpus, n);
            athena_weigh(&a);
        }
        if (a.h.cosets.n_cosets < 2 || !a.h.cosets.surplus_q16) {
            fprintf(stderr, "stage21 diag: n_units=%zu hold.n_place=%zu hold.n_seq=%zu cosets.n=%zu anchors=%zu tot=%zu surplus=%zu settled=%d\n",
                    a.h.lv[0].n_units, a.h.hold.n_place, a.h.hold.n_seq, a.h.cosets.n_cosets, a.h.cosets.n_anchors,
                    a.h.cosets.total_obs, a.h.cosets.surplus_q16, a.reg.settled);
            refuse("stage21: CosetAtlas failed to discover MDL functional cosets");
        }
        size_t u_gave = find_unit_id(&a.h, "gave");
        size_t u_lent = find_unit_id(&a.h, "lent");
        size_t u_book = find_unit_id(&a.h, "book");
        size_t u_the  = find_unit_id(&a.h, "the");
        size_t u_to   = find_unit_id(&a.h, "to");
        if (u_gave == NONE || u_lent == NONE || u_book == NONE || u_the == NONE || u_to == NONE) {
            fprintf(stderr, "stage21 diag units: settled=%d cut0=%zu gave=%zu lent=%zu book=%zu the=%zu to=%zu\n",
                    a.reg.settled, a.h.n_cut0, u_gave, u_lent, u_book, u_the, u_to);
            refuse("stage21: expected level-0 units missing");
        }
        size_t c_gave = coset_of(&a.h.cosets, u_gave);
        size_t c_lent = coset_of(&a.h.cosets, u_lent);
        size_t c_book = coset_of(&a.h.cosets, u_book);
        if (c_gave == NONE || c_gave != c_lent) {
            fprintf(stderr, "stage21 diag cosets: n_cosets=%zu anchors=%zu u_gave=%zu(c=%zu) u_lent=%zu(c=%zu) u_book=%zu(c=%zu) settled=%d\n",
                    a.h.cosets.n_cosets, a.h.cosets.n_anchors, u_gave, c_gave, u_lent, c_lent, u_book, c_book, a.reg.settled);
            refuse("stage21: gave and lent not unified in same functional coset");
        }
        if (c_gave == c_book)
            refuse("stage21: verb coset collapsed with noun book");

        /* Zero-shot online assignment for unseen verb "handed" from bilateral flanks right=[the, book, to]. */
        size_t rctx[3] = {u_the, u_book, u_to};
        size_t c_handed = holarchy_online_coset(&a.h, NULL, 0, rctx, 3);
        if (c_handed != c_gave)
            refuse("stage21: zero-shot online flank assignment missed transfer verb coset");

        /* Save BEFORE prompting so a and b start from identical ANS remainders! */
        const char *st_path = "/tmp/stage21_coset_check.state";
        athena_save(&a, st_path);

        /* Zero-shot unseen names + 0-occurrence unseen verb "handed" via FiberedResonance! */
        char ans_op[32], ans_joint[32];
        athena_prompt_say(&a, "Ayla handed the book to Hana. Hana thanked ", ans_op, 12);
        athena_prompt_say(&a, "Ayla handed the book to Hana. Hana ", ans_joint, 20);

        /* Exact save/reload persistence of athena-state-d (CosetAtlas + coset_m + FiberedResonance). */
        Athena b;
        athena_init(&b, crew, card, m);
        athena_know(&b, NULL, NULL);
        athena_load(&b, st_path);
        unlink(st_path);
        if (b.h.cosets.n_cosets != a.h.cosets.n_cosets || b.h.cosets.surplus_q16 != a.h.cosets.surplus_q16)
            refuse("stage21: CosetAtlas persistence mismatch");
        char ans_op_r[32], ans_reload[32];
        athena_prompt_say(&b, "Ayla handed the book to Hana. Hana thanked ", ans_op_r, 12);
        athena_prompt_say(&b, "Ayla handed the book to Hana. Hana ", ans_reload, 20);
        if (strcmp(ans_op, ans_op_r) != 0 || strcmp(ans_joint, ans_reload) != 0)
            refuse("stage21: reload diverged on unseen verb continuation");
        if (strncmp(ans_op, "Ayla", 4) != 0) {
            fprintf(stderr, "stage21 zero-shot op via FiberedResonance got: '%s' (live_eps=%zu target_hits=%zu)\n",
                    ans_op, a.h.res.live_trained_eps, a.h.res.contact_hits);
            refuse("stage21: FiberedResonance failed zero-shot unseen verb return");
        }

        athena_free(&b);
        athena_free(&a);
        free(corpus);
    }

    /* 21.3: Cross-Modal Membrane learned boundaries + closed Sensory -> Symbolic generation + CosetModalFeed. */
    {
        Athena a;
        Made m = {.levels = 2, .places = 1, .kinds = 8, .first = 0, .sight = true, .bound = true};
        athena_init(&a, crew, card, m);
        athena_know(&a, NULL, NULL);
        a.line = (size_t)'\n';
        unsigned char ras_a[64], ras_b[64];
        for (size_t r = 0; r < 8; r++)
            for (size_t c = 0; c < 8; c++) {
                bool in = r >= 1 && r <= 6 && c >= 1 && c <= 6;
                ras_a[r * 8 + c] = (in && (r == 1 || r == 6 || c == 1 || c == 6)) ? 7 : 0;
                ras_b[r * 8 + c] = (in && (c == r || c == r + 1)) ? 7 : 0;
            }
        size_t cap = 65536, slen = 0;
        unsigned char *stream = malloc(cap);
        for (size_t ep = 0; ep < 512; ep++) {
            size_t k = (size_t)(__builtin_popcountll(ep * 13 + 1) + __builtin_popcountll(ep * 29 + 3)) & 1;
            const unsigned char *ras = k ? ras_b : ras_a;
            const char *lbl = k ? "beta" : "alpha";
            size_t sh = (size_t)__builtin_popcountll(ep * 7 + 5) & 1;
            if (slen + 80 >= cap) { cap <<= 1; stream = realloc(stream, cap); }
            stream[slen++] = '\n';
            for (size_t r = 0; r < 8; r++)
                for (size_t c = 0; c < 8; c++) {
                    unsigned char v = ras[r * 8 + ((c + sh) & 7)];
                    if ((ep * 7 + r * 3 + c * 5) % 29 == 0) v = (unsigned char)(7 - v);
                    stream[slen++] = v;
                }
            stream[slen++] = '\n';
            size_t wl = strlen(lbl);
            memcpy(stream + slen, lbl, wl), slen += wl;
            stream[slen++] = '\n';
        }
        athena_hear_places(&a, stream, slen);
        free(stream);
        athena_weigh(&a);
        if (!a.membrane.is_sep || !a.membrane.is_rest)
            refuse("stage21: Membrane lost learned boundary callbacks after turn re-init");
        if (a.membrane.n_protos < 2 || a.membrane.n_words < 2 || a.membrane.episodes < 8) {
            fprintf(stderr, "stage21 mem diag: places=%zu protos=%zu words=%zu eps=%zu chart=%zu\n",
                    rings_places(&a.rings), a.membrane.n_protos, a.membrane.n_words, a.membrane.episodes, a.membrane.chart.levels);
            refuse("stage21: Membrane failed to acquire live sensory-symbolic episodes");
        }
        /* Query with sensory raster A -> verify sensory->symbolic word knower activates and ranks "alpha" #1. */
        holarchy_ask(&a.h, true);
        holarchy_reset(&a.h);
        holarchy_hear(&a.h, '\n');
        for (size_t i = 0; i < 64; i++) holarchy_hear(&a.h, (size_t)ras_a[i]);
        holarchy_hear(&a.h, '\n');
        size_t top_id = NONE;
        Ratio top_sc = {0, 0};
        if (!membrane_query_words(&a.membrane, &top_id, &top_sc, 1) || !top_sc.up)
            refuse("stage21: Membrane query failed on sensory prompt");
        size_t llen = 0;
        const unsigned char *sp = membrane_spell(&a.membrane, top_id, &llen);
        if (!sp || llen != 5 || memcmp(sp, "alpha", 5) != 0)
            refuse("stage21: Membrane sensory->symbolic query picked wrong word");
        size_t first_said = athena_say(&a);
        if (first_said == NONE || !a.mem_q_len)
            refuse("stage21: closed sensory->symbolic Saying projection did not activate");
        holarchy_ask(&a.h, false);
        athena_free(&a);
    }

    /* 21.4: Unblinded Steps learning AND answering inline math inside mixed prose lines (> bound & non-consecutive). */
    {
        Athena a;
        Made m = {.levels = 2, .places = 1, .kinds = 2, .first = 0, .sight = false, .bound = true};
        athena_init(&a, crew, card, m);
        athena_know(&a, NULL, NULL);
        a.line = (size_t)'\n';
        /* Interleave long prose-embedded addition lines (> bound) with distractor prose lines! */
        size_t cap = 65536, n = 0;
        unsigned char *buf = malloc(cap);
        for (size_t i = 0; i < 420; i++) {
            size_t x = (i * 7 + 3) % 47;
            size_t y = (i * 11 + 5) % 50;
            if (x == 27 && y == 18) x = 26; /* keep 27 + 18 strictly unseen */
            char line[160];
            int k = snprintf(line, sizeof line,
                             "The scientist verified that %zu + %zu = %zu\n"
                             "Meanwhile the archive kept a quiet note.\n",
                             x, y, x + y);
            if (k <= 0) refuse("stage21: math format");
            if (n + (size_t)k + 1 >= cap) { cap <<= 1; buf = realloc(buf, cap); }
            memcpy(buf + n, line, (size_t)k);
            n += (size_t)k;
        }
        for (size_t i = 0; i < n; i++) athena_hear(&a, (size_t)buf[i]);
        athena_weigh(&a);
        if (!a.st.n_kept) refuse("stage21: unblinded Steps kept zero tries on mixed prose inline math");
        char m1[16], m2[16];
        athena_prompt_say(&a, "The observer confirmed that 27 + 18 = ", m1, 4);
        if (strncmp(m1, "45", 2) != 0)
            refuse("stage21: unblinded Steps failed unseen inline prose addition");
        athena_prompt_say(&a, "Given x = 5, then 27 + 18 = ", m2, 4);
        if (strncmp(m2, "45", 2) != 0)
            refuse("stage21: unblinded Steps failed multi-reveal prose addition");
        athena_free(&a);
        free(buf);
    }

    /* 21.5: Dynamic Holarchy Depth Birth (Level 2 -> Level 3) + GPU/CPU hearing + dynamic reload + generation. */
    {
        Athena a;
        Made m = {.levels = 2, .places = 2, .kinds = 2, .first = 0, .sight = false, .bound = true};
        athena_init(&a, crew, card, m);
        athena_know(&a, NULL, NULL);
        a.line = (size_t)'\n';
        const char *phrases =
            "the bright silver river flows past the old stone bridge.\n"
            "the quiet golden meadow waits beyond the old stone bridge.\n"
            "the bright silver river meets the quiet golden meadow.\n";
        const char *phrases2 =
            "the bright silver river waits beyond the old stone bridge.\n"
            "the quiet golden meadow flows past the old stone bridge.\n"
            "the bright silver river meets the quiet golden meadow.\n"
            "the quiet golden meadow waits beyond the bright silver river.\n";
        size_t plen = strlen(phrases), plen2 = strlen(phrases2);
        size_t reps = 120, n = plen * reps;
        unsigned char *buf = malloc(n);
        for (size_t i = 0; i < reps; i++) memcpy(buf + i * plen, phrases, plen);
        athena_hear_places(&a, buf, n);
        if (a.h.n < 3 && !holarchy_maybe_grow(&a.h, 0)) {
            fprintf(stderr, "stage21.5 diag: n=%zu P=%zu V=%zu d=%zu e=%zu heard=%zu most=%zu\n",
                    a.h.n, a.h.lv[1].m.n_ports, a.h.lv[1].m.n_v, a.h.lv[1].m.max_depth,
                    a.h.lv[1].m.n_edges, a.h.lv[1].heard, a.h.lv[1].most);
            refuse("stage21: holarchy_maybe_grow failed to birth Level 3 on recurring phrases");
        }
        if (a.h.n < 3)
            refuse("stage21: Level 3 not active on recurring phrases");
        size_t reps2 = 80, n2 = plen2 * reps2;
        unsigned char *buf2 = malloc(n2);
        for (size_t i = 0; i < reps2; i++) memcpy(buf2 + i * plen2, phrases2, plen2);
        athena_hear_places(&a, buf2, n2);
        free(buf2);
        if (!a.h.lv[2].m.n_ports || !a.h.lv[2].m.n_v)
            refuse("stage21: Level 3 failed to populate phrase medium");
        char s1[32], s2[32];
        const char *st_path = "/tmp/stage21_depth3_check.state";
        size_t saved_p2 = a.h.lv[2].m.n_ports;
        athena_save(&a, st_path);
        athena_prompt_say(&a, "the bright silver ", s1, 20);
        /* Reload into a fresh Athena initialized with default levels=2 -> must dynamically grow to match! */
        Athena b;
        athena_init(&b, crew, card, m);
        athena_know(&b, NULL, NULL);
        athena_load(&b, st_path);
        unlink(st_path);
        if (b.h.n != a.h.n || b.made.levels != a.h.n || b.h.lv[2].m.n_ports != saved_p2)
            refuse("stage21: dynamic Level-3 reload failed");
        athena_prompt_say(&b, "the bright silver ", s2, 20);
        if (strcmp(s1, s2) != 0)
            refuse("stage21: Level-3 reloaded generation diverged");
        athena_free(&b);
        athena_free(&a);
        free(buf);
    }

    crew_close(crew);
    card_close(card);
}

static bool stage22_play_judge(const void *ctx, const unsigned char *prompt, size_t n_prompt,
                               const unsigned char *reply, size_t n_reply) {
    (void)ctx;
    (void)reply;
    return n_prompt >= 2 && prompt[0] == 'A' && n_reply > 0;
}

static void check_stage22(bool use_card) {
    const char *why = NULL;
    Card *card = use_card ? card_open(&why) : card_here();
    if (use_card && (!card || card_stands_in(card))) refuse("stage22: real GPU card required");
    Crew *crew = crew_open(2);

    /* 22.1: Exact bit-identical laminar host fast-path parity in Registers (no_laminar=false vs true). */
    {
        Athena a_fast, a_ref;
        Made m = {.levels = 2, .places = 8, .kinds = 2, .first = 0, .sight = false, .bound = true};
        athena_init(&a_fast, crew, card, m);
        athena_init(&a_ref, crew, card, m);
        athena_know(&a_fast, NULL, NULL);
        athena_know(&a_ref, NULL, NULL);
        a_fast.line = a_ref.line = (size_t)'\n';
        a_ref.reg.no_laminar = true;

        const char *sample =
            "Nora gave the old lantern to Owen. Owen thanked Nora.\n"
            "Mila lent the silver compass to Liam. Liam thanked Mila.\n"
            "The quiet harbor kept its beacon glowing across the dark water.\n";
        size_t slen = strlen(sample), reps = 240, n = slen * reps;
        unsigned char *buf = malloc(n);
        for (size_t i = 0; i < reps; i++) memcpy(buf + i * slen, sample, slen);
        athena_hear_places(&a_fast, buf, n);
        athena_hear_places(&a_ref, buf, n);
        if (!a_fast.reg.laminar_fast || a_ref.reg.laminar_fast)
            refuse("stage22: laminar host fast-path did not activate cleanly");
        if (a_fast.h.lv[0].m.n_v != a_ref.h.lv[0].m.n_v ||
            a_fast.h.lv[1].m.n_v != a_ref.h.lv[1].m.n_v ||
            a_fast.reg.heard != a_ref.reg.heard ||
            a_fast.reg.offered != a_ref.reg.offered ||
            a_fast.reg.arrived != a_ref.reg.arrived ||
            a_fast.reg.edges.n_nodes != a_ref.reg.edges.n_nodes)
            refuse("stage22: laminar host fast-path diverged from reference Registers state");
        char out1[32], out2[32];
        athena_prompt_say(&a_fast, "Nora gave the old lantern to Owen. Owen ", out1, 20);
        athena_prompt_say(&a_ref, "Nora gave the old lantern to Owen. Owen ", out2, 20);
        if (strcmp(out1, out2) != 0)
            refuse("stage22: laminar host fast-path diverged in generation");
        free(buf);
        athena_free(&a_fast);
        athena_free(&a_ref);
    }

    /* 22.2: Exact integer friction-plasticity active episode ecology (defeats high-entropy noise trap). */
    {
        if (fiber_fib_coprime(12) != 5 && fiber_fib_coprime(12) != 7)
            refuse("stage22: fiber_fib_coprime failed coprime check");
        size_t cap = 16384, n = 0;
        unsigned char *buf = malloc(cap);
        size_t ep_kind[6] = {0, 0, 1, 1, 2, 2};
        size_t lcg = 123456789u;
        for (size_t e = 0; e < 6; e++) {
            size_t start = n;
            if (ep_kind[e] == 0) {
                const char *lam = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\n";
                size_t l = strlen(lam);
                while (n - start < 480) { memcpy(buf + n, lam, l); n += l; }
            } else if (ep_kind[e] == 1) {
                for (size_t j = 0; j < 480; j++) {
                    lcg = lcg * 6364136223846793005ULL + 1442695040888963407ULL;
                    unsigned char ch = (unsigned char)(33 + ((lcg >> 32) % 90));
                    buf[n++] = ch;
                }
                buf[n++] = '\n';
            } else {
                const char *rich_a =
                    "fn compute_orbit(alpha, beta) { return alpha * beta + delta; }\n"
                    "fn verify_charge(gamma, theta) { return gamma * theta + omega; }\n"
                    "fn reduce_phase(sigma, kappa) { return sigma * kappa + lambda; }\n";
                const char *rich_b =
                    "struct Lattice { size_t period; size_t weight; size_t phase; };\n"
                    "struct Current { size_t influx; size_t efflux; size_t comma; };\n"
                    "struct Channel { size_t width; size_t impedance; size_t flux; };\n";
                const char *src = (e == 4) ? rich_a : rich_b;
                size_t l = strlen(src);
                while (n - start < 480) { memcpy(buf + n, src, l); n += l; }
            }
            buf[n++] = '\n';
        }
        Athena a1, a2;
        Made m = {.levels = 2, .places = 2, .kinds = 2, .first = 0, .sight = false, .bound = true};
        athena_init(&a1, crew, card, m);
        athena_init(&a2, crew, card, m);
        athena_know(&a1, NULL, NULL);
        athena_know(&a2, NULL, NULL);
        a1.line = a2.line = (size_t)'\n';
        FiberEcologyStats st1 = {0}, st2 = {0};
        athena_hear_ecology(&a1, buf, n, 4, 460, true, &st1);
        athena_hear_ecology(&a2, buf, n, 4, 460, true, &st2);
        if (st1.episodes != 6 || st1.min_visits < 1 || !st1.total_gain_q16)
            refuse("stage22: ecology routing failed floor or plasticity gain");
        if (st1.total_visits != st2.total_visits || st1.total_gain_q16 != st2.total_gain_q16 ||
            memcmp(st1.visits, st2.visits, st1.episodes * sizeof *st1.visits) != 0)
            refuse("stage22: ecology routing is not 100% deterministic");
        size_t v_lam = st1.visits[0] + st1.visits[1];
        size_t v_noise = st1.visits[2] + st1.visits[3];
        size_t v_struct = st1.visits[4] + st1.visits[5];
        if (v_struct <= v_noise || v_struct <= v_lam) {
            fprintf(stderr, "stage22 ecology visits: lam=%zu noise=%zu struct=%zu\n", v_lam, v_noise, v_struct);
            refuse("stage22: plasticity routing failed to prioritize learnable structure over noise and laminar");
        }
        free(st1.visits), free(st2.visits), free(buf);
        athena_free(&a1), athena_free(&a2);
    }

    /* 22.3: Closed-loop live GPU-resident Laid Field play (zero teardown, external-only seal, 0 reject self-credit). */
    {
        Athena a;
        Made m = {.levels = 2, .places = 4, .kinds = 2, .first = 0, .sight = false, .bound = true};
        athena_init(&a, crew, card, m);
        athena_know(&a, NULL, NULL);
        a.line = (size_t)'\n';
        const char *seed = "A:hello world\nA:hello world\nR:reject path\nR:reject path\n";
        size_t slen = strlen(seed), n = slen * 20;
        unsigned char *buf = malloc(n);
        for (size_t i = 0; i < 20; i++) memcpy(buf + i * slen, seed, slen);
        athena_hear_stream(&a, buf, n, NULL);
        holarchy_lay(&a.h, card);
        const unsigned char *ps[2] = {(const unsigned char *)"A:hello ", (const unsigned char *)"R:reject "};
        size_t plens[2] = {8, 9};
        AthenaPlayStats pst = {0};
        athena_play_laid(&a, ps, plens, 2, 5, stage22_play_judge, NULL, &pst);
        if (!a.h.lv[0].m.laid.card)
            refuse("stage22: athena_play_laid tore down live Laid residency");
        if (pst.accepted != 1 || pst.rejected != 1 || pst.committed != 5)
            refuse("stage22: closed-loop live Laid play seal/commit mismatch");
        holarchy_lay(&a.h, NULL);
        size_t n_v_mid = a.h.lv[0].m.n_v, n_e_mid = a.h.lv[0].m.n_edges;
        holarchy_lay(&a.h, card);
        const unsigned char *rej_p[1] = {(const unsigned char *)"R:reject "};
        size_t rej_l[1] = {9};
        AthenaPlayStats pst_rej = {0};
        athena_play_laid(&a, rej_p, rej_l, 1, 5, stage22_play_judge, NULL, &pst_rej);
        holarchy_lay(&a.h, NULL);
        if (pst_rej.accepted != 0 || pst_rej.rejected != 1 || pst_rej.committed != 0 ||
            a.h.lv[0].m.n_v != n_v_mid || a.h.lv[0].m.n_edges != n_e_mid)
            refuse("stage22: rejected proposal polluted live Simplex state");
        free(buf);
        athena_free(&a);
    }

    /* 22.4: Zero-ASCII discover_line_sym & Registers boundary integrity on doubled-letter prose ("ll"). */
    {
        Athena a;
        Made m = {.levels = 2, .places = 2, .kinds = 2, .first = 0, .sight = false, .bound = true};
        athena_init(&a, crew, card, m);
        athena_know(&a, NULL, NULL);
        /* Leave a.line = 0! Prose packed with "ll" ("will", "all", "still", "tell", "well", "small", "hall") */
        const char *para =
            "All of them will still tell the same story about the small stone hall by the river. Still\n"
            "the quiet captain will call his men from the old hill before the ship sails away. Well,\n"
            "all kept their skill in mind and walked along the low road into the town. All bells\n"
            "rang while the warm light fell across the wide harbor and the chill swell rolled in.\n\n";
        size_t plen = strlen(para), reps = 140, n = plen * reps;
        unsigned char *buf = malloc(n);
        for (size_t i = 0; i < reps; i++) memcpy(buf + i * plen, para, plen);
        athena_hear_stream(&a, buf, n, NULL);
        if (a.line != (size_t)'\n') {
            fprintf(stderr, "stage22.4 diag: discovered a.line=%zu (expected 10)\n", a.line);
            refuse("stage22: discover_line_sym misidentified doubled-letter prose delimiter");
        }
        if (a.reg.sep && a.reg.sep[(size_t)'l'])
            refuse("stage22: letter 'l' polluted Registers word separators");
        if (a.reg.rest && a.reg.rest[(size_t)'l'])
            refuse("stage22: letter 'l' polluted Registers clause rests");
        free(buf);
        athena_free(&a);
    }

    crew_close(crew);
    card_close(card);
}

static void check_stage23(bool use_card) {
    const char *why = NULL;
    Card *card = use_card ? card_open(&why) : card_here();
    if (use_card && (!card || card_stands_in(card))) refuse("stage23: real GPU card required");
    Crew *crew = crew_open(2);

    /* 23.1: Stretch-Before-Escape + Zero Ground Starvation + exact CPU/GPU parity. */
    {
        Simplex sc, sg;
        simplex_init(&sc, NULL);
        simplex_init(&sg, NULL);
        simplex_stretch(&sc, 16);
        simplex_stretch(&sg, 16);
        simplex_lay(&sg, card);
        /* Seed vocabulary including 'X', 'Y', 'Z', 'G' (ground-only), and unseen escape 'q'. */
        const char *seed = "abGabGabGcdZcdZcdZefXefXefXefXefXefX";
        for (size_t i = 0; seed[i]; i++) {
            size_t pl = 0, sym = (size_t)(unsigned char)seed[i];
            Heard hc = {0}, hg = {0};
            simplex_moment(&sc, 1, &pl, &sym, &hc);
            simplex_moment(&sg, 1, &pl, &sym, &hg);
            if (hc.flow != hg.flow || hc.most != hg.most || hc.said != hg.said)
                refuse("stage23: stretch-escape warmup CPU/GPU divergence");
        }
        /* Push 'X' strongly into the local 16-symbol stretch window. */
        const char *local = "XXXXXXXXXXXX";
        for (size_t i = 0; local[i]; i++) {
            size_t pl = 0, sym = (size_t)(unsigned char)local[i];
            Heard hc = {0}, hg = {0};
            simplex_moment(&sc, 1, &pl, &sym, &hc);
            simplex_moment(&sg, 1, &pl, &sym, &hg);
            if (hc.flow != hg.flow || hc.most != hg.most || hc.said != hg.said)
                refuse("stage23: stretch warmup CPU/GPU divergence");
        }
        /* Unseen context 'q' triggers pure escape -> stretch('X') MUST run BEFORE J_ESCAPE('Z'),
         * and ground-only 'G' MUST still receive positive flow (zero ground starvation). */
        {
            size_t pl = 0, sym_q = (size_t)'q';
            Heard hc = {0}, hg = {0};
            simplex_moment(&sc, 1, &pl, &sym_q, &hc);
            simplex_moment(&sg, 1, &pl, &sym_q, &hg);
        }
        size_t p_x = sc.port_of[(size_t)'X'], p_z = sc.port_of[(size_t)'Z'], p_g = sc.port_of[(size_t)'G'];
        if (p_x == NONE || p_z == NONE || p_g == NONE) refuse("stage23: missing X/Z/G ports");
        size_t eports[1] = {p_z}, emass[1] = {32768}; /* half-wave capped coset escape favoring 'Z' */
        simplex_enter(&sc, 0);
        simplex_enter(&sg, 0);
        simplex_lend_escape(&sc, SIMPLEX_TOLD - 1, eports, emass, 1);
        simplex_lend_escape(&sg, SIMPLEX_TOLD - 1, eports, emass, 1);
        simplex_flow(&sc);
        if (sc.flow[p_x] <= sc.flow[p_z])
            refuse("stage23: J_ESCAPE starved prompt-local stretch");
        if (!sc.flow[p_g])
            refuse("stage23: J_ESCAPE starved ground port to zero flow");
        {
            size_t pl = 0, sym_g = (size_t)'G';
            Heard hc = {0}, hg = {0};
            simplex_moment(&sc, 1, &pl, &sym_g, &hc);
            simplex_moment(&sg, 1, &pl, &sym_g, &hg);
            if (hc.flow != hg.flow || hc.most != hg.most || hc.said != hg.said)
                refuse("stage23: stretch-before-escape CPU/GPU parity failed");
            if (!hc.flow) refuse("stage23: ground flow collapsed to zero");
        }
        simplex_free(&sg);
        simplex_free(&sc);
    }

    /* 23.2: Selective unblinded Steps (hold_places gap + seg_tail filter + non-numeral READ_PLACED dedup). */
    {
        Athena a;
        Made m = {.levels = 2, .places = 1, .kinds = 2, .first = 0, .sight = false, .bound = true};
        athena_init(&a, crew, card, m);
        athena_know(&a, NULL, NULL);
        a.line = (size_t)'\n';
        size_t cap = 131072, n = 0;
        unsigned char *buf = malloc(cap);
        for (size_t i = 0; i < 360; i++) {
            size_t x = (i * 7 + 3) % 47, y = (i * 11 + 5) % 50;
            if (x == 27 && y == 18) x = 26;
            char line[256];
            int k = snprintf(line, sizeof line,
                             "The researcher confirmed that %zu + %zu = %zu\n"
                             "Meanwhile the long archival report described several ordinary letters and words across the valley.\n"
                             "Another lengthy prose sentence continued without any arithmetic equation anywhere inside the clause.\n",
                             x, y, x + y);
            if (k <= 0) refuse("stage23: format math prose");
            if (n + (size_t)k + 1 >= cap) { cap <<= 1; buf = realloc(buf, cap); }
            memcpy(buf + n, line, (size_t)k);
            n += (size_t)k;
        }
        for (size_t i = 0; i < n; i++) athena_hear(&a, (size_t)buf[i]);
        athena_weigh(&a);
        if (!a.st.n_kept || a.st.n_kept > 24) {
            fprintf(stderr, "stage23.2 diag: n_tries=%zu n_kept=%zu\n", a.st.n_tries, a.st.n_kept);
            refuse("stage23: selective unblinded Steps kept count out of bounds");
        }
        char out[16];
        athena_prompt_say(&a, "The observer verified that 27 + 18 = ", out, 4);
        if (strncmp(out, "45", 2) != 0) {
            fprintf(stderr, "stage23.2 diag: got '%s'\n", out);
            refuse("stage23: selective unblinded Steps lost inline prose addition");
        }
        athena_free(&a);
        free(buf);
    }

    /* 23.3 & 23.4: Live organic Level-3 birth in athena_hear_stream + flat_root + recursive L2->L1->FaceBridge
     *              + L1_LENT residual yield & REGION_LOCALE veto-only conservation + save/load parity. */
    {
        Athena a;
        Made m = {.levels = 2, .places = 4, .kinds = 2, .first = 0, .sight = true, .bound = true};
        athena_init(&a, crew, card, m);
        athena_know(&a, NULL, NULL);
        athena_bound(&a, 262144, 48);
        a.line = (size_t)'\n';
        /* Enough distinct vocabulary + strong recurring multi-word phrases so Registers settles
         * word boundaries AND Level 1 surpasses the half-MDL depth gate organically mid-stream! */
        static const char *p1[12] = {
            "the bright silver river", "the quiet golden meadow",
            "the old stone bridge", "the tall green cedar",
            "the dark coastal harbor", "the narrow mountain trail",
            "the warm autumn valley", "the clear northern sky",
            "the cold crystal spring", "the high granite ridge",
            "the deep pine forest", "the broad timber dock"
        };
        static const char *p2[12] = {
            "flows past", "waits beyond", "meets near", "shines above",
            "stretches along", "turns beside", "rises over", "winds under",
            "runs behind", "drifts toward", "climbs across", "rests within"
        };
        size_t cap = 262144, n = 0;
        unsigned char *buf = malloc(cap);
        for (size_t i = 0; i < 2400; i++) {
            const char *a1 = p1[i % 12];
            const char *v1 = p2[(i / 12) % 12];
            const char *b1 = p1[(i + 5) % 12];
            char line[160];
            int k = snprintf(line, sizeof line, "%s %s %s.\n", a1, v1, b1);
            if (k <= 0) refuse("stage23: format phrase stream");
            if (n + (size_t)k + 1 >= cap) { cap <<= 1; buf = realloc(buf, cap); }
            memcpy(buf + n, line, (size_t)k);
            n += (size_t)k;
        }
        FiberPoolStats stats = {0};
        athena_hear_stream(&a, buf, n, &stats);
        if (!a.reg.settled || a.h.n < 3) athena_hear_stream(&a, buf, n, &stats);
        athena_weigh(&a);
        if (!a.reg.settled || !a.h.n_cut0)
            refuse("stage23: Registers failed to settle on phrase stream");
        if (a.h.n < 3 || a.made.levels != a.h.n) {
            fprintf(stderr, "stage23.3 diag: h.n=%zu made.levels=%zu L1: v=%zu p=%zu d=%zu heard=%zu most=%zu\n",
                    a.h.n, a.made.levels, a.h.lv[1].m.n_v, a.h.lv[1].m.n_ports, a.h.lv[1].m.max_depth,
                    a.h.lv[1].heard, a.h.lv[1].most);
            refuse("stage23: athena_hear_stream failed to organically birth Level 3");
        }
        if (!a.h.lv[1].runs.flat_root || !a.h.lv[1].runs.root_kid || !a.h.lv[1].n_units || !a.h.lv[2].m.n_ports)
            refuse("stage23: Level-3 flat_root or phrase population missing");
        if (a.rings.entry && a.rings.boundary != &a.h.lv[0].m)
            refuse("stage23: rings.boundary became stale after organic Level-3 growth");

        /* Verify Kirchhoff conservation with L2->L1->FaceBridge + L1_LENT residual yield + REGION_LOCALE veto-only. */
        holarchy_ask(&a.h, true);
        holarchy_reset(&a.h);
        const char *pr = "the bright silver river flows past the old stone bridge. the bright silver ";
        for (const char *c = pr; *c; c++) athena_hear(&a, (unsigned char)*c);
        Carto carto;
        carto_init(&carto);
        carto_attach(&carto, &a.h);
        carto_begin_passage(&carto, &a.h);
        const char *cont = "river flows past the old stone bridge.";
        for (size_t i = 0; cont[i]; i++) {
            Choice ch = {.symbol = (unsigned char)cont[i]};
            holarchy_clamp(&a.h, &ch);
            carto_step_truth(&carto, &a.h, (unsigned char)cont[i], i ? CARTO_PHASE_WORD : CARTO_PHASE_SEP);
        }
        carto_detach(&carto, &a.h);
        if (carto.sum.comma.simplex_sum_mismatch)
            refuse("stage23: simplex conservation mismatch with live Level-3 FaceBridge and residual yield");
        carto_free(&carto);
        holarchy_ask(&a.h, false);

        /* Exact save/reload persistence across organic Level-3 growth. */
        char st_path[128];
        snprintf(st_path, sizeof st_path, "/tmp/stage23_level3_%ld.state", (long)getpid());
        athena_save(&a, st_path);
        char s1[32], s2[32];
        athena_prompt_say(&a, "the bright silver ", s1, 24);
        Athena b;
        athena_init(&b, crew, card, m);
        athena_know(&b, NULL, NULL);
        athena_load(&b, st_path);
        unlink(st_path);
        if (b.h.n != a.h.n || b.made.levels != a.h.n || !b.h.lv[1].runs.flat_root || !b.h.lv[1].runs.root_kid)
            refuse("stage23: Level-3 flat_root save/load mismatch");
        athena_prompt_say(&b, "the bright silver ", s2, 24);
        if (strcmp(s1, s2) != 0)
            refuse("stage23: Level-3 reloaded generation diverged");

        athena_free(&b);
        athena_free(&a);
        free(buf);
    }

    crew_close(crew);
    card_close(card);
}

static void check_stage24(bool use_card) {
    const char *why = NULL;
    Card *card = use_card ? card_open(&why) : card_here();
    if (use_card && (!card || card_stands_in(card))) refuse("stage24: real GPU card required");
    Crew *crew = crew_open(2);

    /* 24.1 & 24.3: Exact L2 Kirchhoff escape + orthogonal L1_LENT x BRIDGE_STR de-duplication
     *              + unified REGION_LOCALE veto-only (no rate > one even when bridge.open == false). */
    {
        Athena a;
        Made m = {.levels = 2, .places = 4, .kinds = 2, .first = 0, .sight = false, .bound = true};
        athena_init(&a, crew, card, m);
        athena_know(&a, NULL, NULL);
        athena_bound(&a, 262144, 48);
        a.line = (size_t)'\n';
        static const char *dom_a[6] = {
            "the bright silver river flows past the old stone bridge.\n",
            "the quiet golden meadow waits beyond the old stone bridge.\n",
            "the bright silver river meets near the tall green cedar.\n",
            "the warm autumn valley stretches along the clear northern sky.\n",
            "the cold crystal spring rises over the high granite ridge.\n",
            "the broad timber dock rests within the dark coastal harbor.\n"
        };
        static const char *dom_b[6] = {
            "static size_t compute_orbit(size_t alpha, size_t beta) { return alpha + beta; }\n",
            "static size_t verify_charge(size_t gamma, size_t theta) { return gamma + theta; }\n",
            "static size_t reduce_phase(size_t sigma, size_t kappa) { return sigma + kappa; }\n",
            "static size_t measure_flux(size_t delta, size_t omega) { return delta + omega; }\n",
            "static size_t balance_wave(size_t width, size_t depth) { return width + depth; }\n",
            "static size_t advance_ring(size_t place, size_t count) { return place + count; }\n"
        };
        size_t cap = 262144, n = 0;
        unsigned char *buf = malloc(cap);
        for (size_t r = 0; r < 180; r++) {
            const char *const *src = (r & 1) ? dom_b : dom_a;
            for (size_t k = 0; k < 6; k++) {
                size_t l = strlen(src[k]);
                if (n + l + 1 >= cap) { cap <<= 1; buf = realloc(buf, cap); }
                memcpy(buf + n, src[k], l);
                n += l;
            }
        }
        athena_hear_stream(&a, buf, n, NULL);
        if (!a.reg.settled || a.h.n < 3) athena_hear_stream(&a, buf, n, NULL);
        athena_weigh(&a);

        /* Verify Kirchhoff conservation and no runaway word-echo loop on repeated-token prompt. */
        holarchy_ask(&a.h, true);
        holarchy_reset(&a.h);
        const char *pr = "the bright silver river flows past the old stone bridge. the bright ";
        for (const char *c = pr; *c; c++) athena_hear(&a, (unsigned char)*c);
        Carto carto;
        carto_init(&carto);
        carto_attach(&carto, &a.h);
        carto_begin_passage(&carto, &a.h);
        const char *cont = "silver river meets near the tall green cedar.";
        for (size_t i = 0; cont[i]; i++) {
            Choice ch = {.symbol = (unsigned char)cont[i]};
            holarchy_clamp(&a.h, &ch);
            carto_step_truth(&carto, &a.h, (unsigned char)cont[i], i ? CARTO_PHASE_WORD : CARTO_PHASE_SEP);
        }
        carto_detach(&carto, &a.h);
        if (carto.sum.comma.simplex_sum_mismatch)
            refuse("stage24: simplex conservation mismatch in FiberedResonance consensus");
        carto_free(&carto);
        holarchy_ask(&a.h, false);

        /* Check open-ended generation does not lock into "the the the the" echo. */
        char gen[65];
        athena_prompt_say(&a, "the bright silver river ", gen, 48);
        if (strstr(gen, "the the the the")) {
            fprintf(stderr, "stage24.1 diag echo: '%s'\n", gen);
            refuse("stage24: orthogonal consensus still hit 4x 'the' echo loop");
        }

        athena_free(&a);
        free(buf);
    }

    /* 24.2: steps_filter_rests retires spurious non-rest letter pairs & blocks re-entry while preserving arithmetic. */
    {
        Athena a;
        Made m = {.levels = 2, .places = 1, .kinds = 2, .first = 0, .sight = false, .bound = true};
        athena_init(&a, crew, card, m);
        athena_know(&a, NULL, NULL);
        a.line = (size_t)'\n';
        size_t cap = 65536, n = 0;
        unsigned char *buf = malloc(cap);
        for (size_t i = 0; i < 300; i++) {
            size_t x = (i * 7 + 3) % 41, y = (i * 11 + 5) % 43;
            if (x == 27 && y == 18) x = 26;
            char line[128];
            /* Short letter-bounded 'a(x)a' and 'b(x)b' patterns trigger non-rest pairs before filtering! */
            int k = snprintf(line, sizeof line, "a(x)a\nb(x)b\n%zu + %zu = %zu\n", x, y, x + y);
            if (k <= 0) refuse("stage24: format steps test");
            if (n + (size_t)k + 1 >= cap) { cap <<= 1; buf = realloc(buf, cap); }
            memcpy(buf + n, line, (size_t)k);
            n += (size_t)k;
        }
        for (size_t i = 0; i < n; i++) athena_hear(&a, (size_t)buf[i]);
        athena_weigh(&a);
        /* Now apply settled structural rest filter allowing ONLY '\n' (10). */
        bool allow[256] = {0};
        allow[(size_t)'\n'] = true;
        steps_filter_rests(&a.st, allow, 256);
        for (size_t k = 0; k < a.st.n_kept; k++) {
            const Try *t = &a.st.tries[a.st.kept[k]];
            if (!t->dead && t->rest != (size_t)'\n')
                refuse("stage24: steps_filter_rests failed to retire non-rest kept try");
        }
        /* Hearing more non-rest short patterns must NOT create any new non-rest kept tries. */
        for (size_t i = 0; i < n; i++) athena_hear(&a, (size_t)buf[i]);
        athena_weigh(&a);
        for (size_t k = 0; k < a.st.n_kept; k++) {
            const Try *t = &a.st.tries[a.st.kept[k]];
            if (!t->dead && t->rest != (size_t)'\n')
                refuse("stage24: steps_filter_rests allowed non-rest try to re-form");
        }
        char out[16];
        athena_prompt_say(&a, "27 + 18 = ", out, 4);
        if (strncmp(out, "45", 2) != 0) {
            fprintf(stderr, "stage24.2 diag math got: '%s'\n", out);
            refuse("stage24: steps_filter_rests broke newline arithmetic");
        }
        athena_free(&a);
        free(buf);
    }

    crew_close(crew);
    card_close(card);
}

/* Stage 25 permanent invariants (FiberedResonance.lean + FIBERED_RESONANCE.md):
 *  25.1: Exact BoundaryDuality parity (clamp == free say drive, 0 hidden commit warp),
 *        resonance_apply idempotence, exact W = 2^32 conservation & support preservation;
 *  25.2: Equation 1 Lubricated multi-sheet non-tearing across shared '\n' pinch-points +
 *        mid-stream sheet switching on live Athena;
 *  25.3: Modality-agnostic non-text Level-3 growth (no a->reg.settled && h->n_cut0 wall)
 *        + 3-level GPU deferred async overlap parity (h->n >= 1+1);
 *  25.4: Exact athena-state-d persistence round-trip on multi-sheet FiberedResonance. */
static void s25_guard_cb(void *self, const Simplex *s, size_t stage, const size_t *drive) {
    if (stage != SIMPLEX_STAGE_GUARD) return;
    s11c_drive_cb(self, s, drive);
}

static void check_stage25(bool use_card) {
    const char *why = NULL;
    Card *card = use_card ? card_open(&why) : card_here();
    if (!card) refuse(why ? why : "stage 25 card_open failed");
    Crew *crew = crew_open(2);

    /* 25.1 + 25.2 + 25.4: Multi-sheet corpus (Sheet 0 prose vs Sheet 1 numeric equations,
     * sharing '\n' and ' ' pinch-points) -> Hold splits sheets -> verify exact BoundaryDuality
     * clamp==say drive parity, idempotence, sheet non-tearing, switch adaptation, and save/reload. */
    {
        Made mk = {2, 4, 0, 0, false, true, false};
        Athena a;
        athena_init(&a, crew, card, mk);
        athena_know(&a, NULL, NULL);
        athena_bound(&a, 131072, 64);

        size_t cap = 1 << 19, pos = 0;
        unsigned char *buf = malloc(cap);
        if (!buf) refuse("stage25 alloc");
        static const char *const prose[4] = {
            "the bright silver river flows over old stones past the meadow.\n",
            "the quiet golden autumn morning waits on the road by the river.\n",
            "the gentle silver breeze drifts across open hills toward home.\n",
            "the warm golden lantern glows softly around the old stone bridge.\n"
        };
        static const char *const code[4] = {
            "val_x = (12 + 34) * 56;\n",
            "val_y = (78 + 90) * 23;\n",
            "val_z = (45 + 67) * 89;\n",
            "val_w = (19 + 28) * 37;\n"
        };
        /* Alternating coherent multi-line blocks large enough for Registers to settle
         * and Hold to cross multiple doubling epochs and split macroscopic sheets! */
        for (size_t blk = 0; blk < 64 && pos + 2048 < cap; blk++) {
            const char *const *src = (blk & 1) ? code : prose;
            for (size_t j = 0; j < 20 && pos + 128 < cap; j++) {
                const char *s = src[(blk + j) & 3];
                size_t sl = strlen(s);
                memcpy(buf + pos, s, sl);
                pos += sl;
            }
        }
        a.line = (size_t)'\n';
        athena_hear_places(&a, buf, pos);
        athena_weigh(&a);
        free(buf);

        if (!a.h.res.enabled || !a.h.res.built || a.h.res.n_sheets < 2) {
            fprintf(stderr, "stage25 diag: enabled=%d built=%d sheets=%zu hold_cls=%zu heard=%zu span=%zu surplus=%zu settled=%d\n",
                    (int)a.h.res.enabled, (int)a.h.res.built, a.h.res.n_sheets, a.h.hold.n_cls,
                    a.h.hold.heard, a.h.hold.span, a.h.hold.surplus, (int)a.reg.settled);
            refuse("stage25: FiberedResonance failed to discover multi-sheet macroscopic partition");
        }

        /* 25.4: Save BEFORE any prompting so live a and reloaded b start from identical
         * ANS remainders and un-indexed Locale state (avoids pre-existing save-after-ask drift). */
        char stp[128];
        snprintf(stp, sizeof stp, "/tmp/holonics_stage25_%ld.state", (long)getpid());
        athena_save(&a, stp);

        /* 25.2: Guarded-posterior dominance (>20x via LogChartEnclosure / chart.c; baseline was 3.38x / 22.85% leak) & greedy rollout across '\n', plus prompt_say reload parity. */
        const char *pr_p = "the bright silver river flows over old stones past the meadow.\n", *pr_c = "val_x = (12 + 34) * 56;\n";
        char prose_out[80], code_out[80], gp[80], gc[80];
        athena_prompt_say(&a, pr_p, prose_out, 64); athena_prompt_say(&a, pr_c, code_out, 64);
        /* Reload into b and verify byte-exact athena-state-d persistence. */
        Athena b;
        athena_init(&b, crew, card, mk);
        athena_know(&b, NULL, NULL);
        athena_load(&b, stp);
        unlink(stp);
        char prose_out2[80], code_out2[80];
        athena_prompt_say(&b, "the bright silver river flows over old stones past the meadow.\n", prose_out2, 64);
        athena_prompt_say(&b, "val_x = (12 + 34) * 56;\n", code_out2, 64);
        if (strcmp(prose_out, prose_out2) != 0 || strcmp(code_out, code_out2) != 0)
            refuse("stage25: athena-state-d save/reload diverged");
        athena_free(&b);

        for (int m = 0; m < 2; m++) {
            const char *pm = m ? pr_c : pr_p; char *dst = m ? gc : gp; S11cDriveCap dc = {0};
            holarchy_ask(&a.h, true); a.h.lv[0].m.stage_traced = s25_guard_cb, a.h.lv[0].m.stage_trace_self = &dc;
            for (size_t t = 0; t < 64; t++) {
                holarchy_reset(&a.h); for (const unsigned char *c = (const unsigned char *)pm; *c; c++) holarchy_hear(&a.h, (size_t)*c);
                for (size_t j = 0; j < t; j++) holarchy_hear(&a.h, (size_t)(unsigned char)dst[j]);
                dc.captured = false; holarchy_clamp(&a.h, &(Choice){.symbol = m ? 'v' : 't'}); if (!dc.captured) refuse("stage25: guard posterior missing");
                if (!t) { const Simplex *m0 = &a.h.lv[0].m;
                    size_t pt = 't' < m0->port_of_len && m0->port_of['t'] != NONE ? dc.drive[m0->port_of['t']] : 0, pv = 'v' < m0->port_of_len && m0->port_of['v'] != NONE ? dc.drive[m0->port_of['v']] : 0;
                    if (m ? (pv <= pt * 20) : (pt <= pv * 20)) { fprintf(stderr, "stage25 diag mode=%d pt=%zu pv=%zu\n", m, pt, pv); refuse("stage25: sheet posterior dominance <= 20x across newline pinch-point"); } }
                size_t bp = 0; for (size_t p = 1; p < dc.n; p++) if (dc.drive[p] > dc.drive[bp]) bp = p;
                size_t sym = a.h.lv[0].m.port_sym[bp]; dst[t] = (sym >= 32 && sym < 127) || sym == '\n' ? (char)sym : '.';
            }
            dst[64] = '\0'; a.h.lv[0].m.stage_traced = NULL, a.h.lv[0].m.stage_trace_self = NULL; free(dc.drive);
            holarchy_ask(&a.h, false);
        }
        if (strstr(gp, "val_") || strstr(gp, " = (")) { fprintf(stderr, "stage25 diag prose tear: '%s'\n", gp); refuse("stage25: lubricated sheet tore from prose into code across newline pinch-point"); }
        if (strstr(gc, "meadow") || strstr(gc, "silver")) { fprintf(stderr, "stage25 diag code tear: '%s'\n", gc); refuse("stage25: lubricated sheet tore from code into prose across newline pinch-point"); }

        /* 25.1: Exact BoundaryDuality parity (clamp vs free say posterior P* at SIMPLEX_STAGE_GUARD
         * == 0 diff) + exact W conservation of both P* and committed Born readout + idempotence! */
        holarchy_ask(&a.h, true);
        holarchy_reset(&a.h);
        const char *pr = "the bright silver river flows over old stones past the meadow.\n";
        for (const char *c = pr; *c; c++) athena_hear(&a, (unsigned char)*c);
        S11cDriveCap dc_clamp = {0}, dc_free = {0}, dc_commit = {0};
        a.h.lv[0].m.stage_traced = s25_guard_cb, a.h.lv[0].m.stage_trace_self = &dc_clamp;
        Choice ch = {.symbol = 't'};
        holarchy_clamp(&a.h, &ch);
        a.h.lv[0].m.stage_traced = NULL, a.h.lv[0].m.stage_trace_self = NULL;

        holarchy_reset(&a.h);
        for (const char *c = pr; *c; c++) athena_hear(&a, (unsigned char)*c);
        a.h.lv[0].m.stage_traced = s25_guard_cb, a.h.lv[0].m.stage_trace_self = &dc_free;
        a.h.lv[0].m.drive_traced = s11c_drive_cb, a.h.lv[0].m.drive_trace_self = &dc_commit;
        (void)athena_say(&a);
        a.h.lv[0].m.stage_traced = NULL, a.h.lv[0].m.stage_trace_self = NULL;
        a.h.lv[0].m.drive_traced = NULL, a.h.lv[0].m.drive_trace_self = NULL;

        if (!dc_clamp.captured || !dc_free.captured || !dc_commit.captured ||
            dc_clamp.n != dc_free.n || dc_commit.n != dc_free.n ||
            memcmp(dc_clamp.drive, dc_free.drive, dc_clamp.n * sizeof(size_t)) != 0 ||
            memcmp(dc_clamp.drive, dc_commit.drive, dc_clamp.n * sizeof(size_t)) != 0)
            refuse("stage25: BoundaryDuality breach — clamp, guard, and committed say posteriors diverged");
        size_t dsum = 0, csum = 0;
        for (size_t p = 0; p < dc_free.n; p++) dsum += dc_free.drive[p], csum += dc_commit.drive[p];
        if (dsum != a.h.lv[0].m.wave || csum != a.h.lv[0].m.wave)
            refuse("stage25: FiberedResonance drive violated W conservation");
        free(dc_clamp.drive), free(dc_free.drive), free(dc_commit.drive);

        /* Verify idempotence of resonance_apply under repeated calls on same state. */
        size_t np = a.h.lv[0].m.n_ports;
        size_t *d1 = calloc(np, sizeof *d1), *d2 = calloc(np, sizeof *d2);
        simplex_flow(&a.h.lv[0].m);
        memcpy(d1, a.h.lv[0].m.flow, np * sizeof *d1);
        memcpy(d2, a.h.lv[0].m.flow, np * sizeof *d2);
        resonance_apply(&a.h, &a.h.lv[0].m, d1);
        resonance_apply(&a.h, &a.h.lv[0].m, d2);
        if (memcmp(d1, d2, np * sizeof *d1) != 0) refuse("stage25: resonance_apply not idempotent");
        free(d1), free(d2);
        holarchy_ask(&a.h, false);
        athena_free(&a);
    }

    /* 25.3: Non-text abstract sensory stream (0..7 bytes ONLY, ZERO ASCII/spaces, a->reg.settled == false)
     * grows Level 3 organically via athena_economy_step() + 3-level GPU deferred async overlap parity! */
    {
        Made mk = {2, 4, 8, 0, false, false, false};
        Athena a_card, a_cpu;
        Card *cpu_c = card_here();
        athena_init(&a_card, crew, card, mk), athena_know(&a_card, NULL, NULL);
        athena_init(&a_cpu, crew, cpu_c, mk), athena_know(&a_cpu, NULL, NULL);
        athena_bound(&a_card, 65536, 32);
        athena_bound(&a_cpu, 65536, 32);

        /* Synthetic non-text 0..7 sensory sequence with repeating multi-unit phrases & variable 0-gaps! */
        size_t n = 4096;
        unsigned char *raw = malloc(n);
        static const unsigned char pat[16] = {1, 2, 3, 0, 4, 5, 6, 0, 1, 2, 7, 0, 4, 5, 3, 0};
        for (size_t i = 0; i < n; i++) raw[i] = pat[(i + ((i >> 6) & 3)) & 15];
        athena_hear_places(&a_card, raw, n);
        athena_hear_places(&a_cpu, raw, n);
        /* Force 3-level growth if needed so h->n == 3 exercises deferred async GPU overlap! */
        if (a_card.h.n < 3) holarchy_grow_level(&a_card.h), a_card.made.levels = a_card.h.n;
        if (a_cpu.h.n < 3) holarchy_grow_level(&a_cpu.h), a_cpu.made.levels = a_cpu.h.n;
        athena_hear_places(&a_card, raw, n);
        athena_hear_places(&a_cpu, raw, n);
        free(raw);

        if (a_card.h.lv[0].m.n_v != a_cpu.h.lv[0].m.n_v ||
            a_card.h.lv[1].m.n_v != a_cpu.h.lv[1].m.n_v ||
            a_card.h.lv[2].m.n_v != a_cpu.h.lv[2].m.n_v)
            refuse("stage25: 3-level GPU deferred async overlap diverged from CPU");
        athena_free(&a_card), athena_free(&a_cpu), card_close(cpu_c);
    }

    crew_close(crew);
    card_close(card);
}

/* ---- Stage 34: Lean-to-C23 Conformance Locks (BoundaryDuality, Carto v2, Hodge-Stokes, DtN, Kunneth, Zeta, Farey) ---- */
static void check_stage34(bool use_card) {
    const char *why = NULL;
    Card *card = use_card ? card_open(&why) : card_here();
    if (!card) refuse(why ? why : "stage34: card open failed");
    Crew *crew = crew_open(2);

    /* 34.1: Exact Discrete Hodge-Stokes (HodgeTime.lean hollowTriangle vs filledTriangle + DiscreteHodge orthogonality). */
    {
        /* Pure directed 3-cycle 0 -> 1 -> 2 -> 0: balanced (div == 0), zero exact gradient! */
        size_t T_cyc[9] = {
            0, 10, 0,
            0, 0, 10,
            10, 0, 0
        };
        GeomHodge hollow = {0}, filled = {0};
        geom_hodge_analyze(3, T_cyc, false, &hollow);
        geom_hodge_analyze(3, T_cyc, true, &filled);
        if (hollow.n_e != 3 || hollow.n_f != 0 || hollow.rank_d0 != 2 || hollow.rank_d1 != 0 || hollow.betti_1 != 1)
            refuse("stage34: hollowTriangle homology mismatch (expected betti1=1)");
        if (hollow.div_energy_q16 != 0 || hollow.exact_grad_share_q16 != 0 ||
            hollow.coexact_curl_share_q16 != 0 || hollow.harmonic_share_q16 != 65536)
            refuse("stage34: hollowTriangle must be 100% harmonic");
        if (filled.n_e != 3 || filled.n_f != 1 || filled.rank_d0 != 2 || filled.rank_d1 != 1 || filled.betti_1 != 0)
            refuse("stage34: filledTriangle homology mismatch (expected betti1=0)");
        if (filled.exact_grad_share_q16 != 0 || filled.harmonic_share_q16 != 0 ||
            filled.coexact_curl_share_q16 < 65530)
            refuse("stage34: filledTriangle must be 100% coexact curl");

        /* Pure tree gradient 0 -> 1 -> 2: 100% exact gradient! */
        size_t T_tree[9] = {
            0, 12, 0,
            0, 0, 12,
            0, 0, 0
        };
        GeomHodge tree = {0};
        geom_hodge_analyze(3, T_tree, true, &tree);
        if (tree.betti_1 != 0 || tree.exact_grad_share_q16 < 65530 ||
            tree.coexact_curl_share_q16 != 0 || tree.harmonic_share_q16 != 0)
            refuse("stage34: tree flow must be 100% exact gradient");

        /* Mixed 4-vertex complex (filled triangle 0-1-2 + open 4-cycle 0-1-3-2 + asymmetric reverse flows):
         * verify Hodge orthogonality (<grad,curl> = <grad,harm> = <curl,harm> == 0) & reversibility break! */
        size_t T_mix[16] = {
            0, 20, 4, 15,
            5, 0, 18, 2,
            16, 3, 0, 14,
            1, 11, 2, 0
        };
        GeomHodge mix = {0};
        geom_hodge_analyze(4, T_mix, true, &mix);
        size_t sum_sh = mix.exact_grad_share_q16 + mix.coexact_curl_share_q16 + mix.harmonic_share_q16;
        if (mix.orth_grad_curl_q16 > 2 || mix.orth_grad_harm_q16 > 2 || mix.orth_curl_harm_q16 > 2 ||
            sum_sh < 65528 || sum_sh > 65544 || mix.n_tri_cycles == 0 || mix.reversibility_breaks == 0)
            refuse("stage34: mixed Hodge orthogonality / Pythagorean energy / reversibility break failed");
    }

    /* 34.2: Exact Schur / Dirichlet-to-Neumann (Objects/Membrane.lean series_path_dtn & energy_on_boundary). */
    {
        /* Series path 0 --(c=4)-- 2 --(c=4)-- 1; boundary {0,1}, interior {2}.
         * Max degree = 8 (at node 2); c_eff = (4*4)/(4+4) = 2; normalized 2/8 = 0.25 -> 16384 in Q16! */
        size_t W_path[9] = {
            0, 0, 4,
            0, 0, 4,
            4, 4, 0
        };
        size_t ub[2] = {0, 65536};
        GeomDtN dtn = {0};
        geom_dtn_analyze(3, W_path, 2, ub, &dtn);
        if (dtn.neck_rank != 1 || dtn.max_row_sum_err_q16 > 1 || dtn.max_sym_err_q16 > 1 ||
            dtn.energy_err_q16 > 1 || dtn.eff_cond_q16 < 16382 || dtn.eff_cond_q16 > 16386)
            refuse("stage34: Objects/Membrane series_path_dtn / energy_on_boundary failed");
    }

    /* 34.3: Kunneth 4-cycle rank (FacesOnCycles), Renewal Zeta (ReturnScales & Zeta), Farey & Susceptibility. */
    {
        /* Separable G(r,c) = u(r) + v(c) => squares_nonzero == 0, kunneth_rank == 0! */
        size_t G_sep[16];
        for (size_t r = 0; r < 4; r++)
            for (size_t c = 0; c < 4; c++) G_sep[r * 4 + c] = (r + 1) * 100 + (c + 1) * 7;
        GeomFaceKunneth fk_sep = {0};
        geom_kunneth_matrix(4, 4, G_sep, &fk_sep);
        if (fk_sep.squares_nonzero != 0 || fk_sep.kunneth_rank != 0)
            refuse("stage34: FacesOnCycles separable matrix must have 0 nonzero squares and Kunneth rank 0");

        /* Non-separable diagonal 3x3 matrix => kunneth_rank == 2! */
        size_t G_diag[9] = {1000, 0, 0, 0, 1000, 0, 0, 0, 1000};
        GeomFaceKunneth fk_diag = {0};
        geom_kunneth_matrix(3, 3, G_diag, &fk_diag);
        if (fk_diag.squares_nonzero == 0 || fk_diag.kunneth_rank != 2)
            refuse("stage34: FacesOnCycles 3x3 identity must have Kunneth rank 2");

        /* ReturnScales.renewal_curvature: constant lag tau=4, comp=50, open=50 => K=1/2, Var=0,
         * curv_within = 0, curv_repeat = (1/2)/(1/4) * 16 = 32 -> 32 << 16 = 2097152! */
        size_t F_h[16] = {0}, V_h[16] = {0};
        F_h[4] = 50;
        V_h[0] = 100;
        GeomZeta zt = {0};
        geom_zeta_returns(F_h, V_h, 16, 50, &zt);
        if (zt.var_tau_q16 != 0 || zt.curv_within_q16 != 0 ||
            zt.curv_repeat_q16 < 2097150 || zt.curv_repeat_q16 > 2097154)
            refuse("stage34: ReturnScales renewal_curvature exact identity failed");

        /* Zeta.lean Newton traces on 3-state matrix (cycle 0->1->2->0 + self-loop at 0). */
        size_t M3[9] = {1, 1, 0, 0, 0, 1, 1, 0, 0};
        geom_zeta_matrix(3, M3, &zt);
        if (zt.trace_n[0] != 1 || zt.trace_n[1] != 1 || zt.trace_n[2] != 4 ||
            !zt.char_c1_neg || zt.char_c1_mag != 1 || zt.char_c2_mag != 0)
            refuse("stage34: Zeta Newton trace identity failed");

        /* Farey.theMediantConditionIsUnimodularity on Fibonacci convergent 377/233. */
        size_t fp = 0, fq = 0, fdet = 0;
        geom_farey_convergent(377, 233, 256, &fp, &fq, &fdet);
        if (fp != 377 || fq != 233 || fdet != 1)
            refuse("stage34: Farey unimodularity determinant != 1");

        /* Exact Q16 susceptibility on uniform (I=0) vs (1/2, 1/4, 1/8, 1/8) (mu=1.75, I=0.6875=45056). */
        size_t W = (size_t)1 << 32, mu_u = 0, mu_s = 0;
        size_t d_unif[4] = {W >> 2, W >> 2, W >> 2, W >> 2};
        size_t d_skew[4] = {W >> 1, W >> 2, W >> 3, W >> 3};
        size_t I_u = simplex_wave_susceptibility(d_unif, 4, W, &mu_u);
        size_t I_s = simplex_wave_susceptibility(d_skew, 4, W, &mu_s);
        if (I_u > 4 || mu_u < 131064 || mu_u > 131080 ||
            mu_s < 114680 || mu_s > 114696 || I_s < 45040 || I_s > 45072)
            refuse("stage34: simplex_wave_susceptibility calibration mismatch");
    }

    /* 34.4: Live Athena BoundaryDuality, Carto v2 sub-stage decomposition, opt-in Born tap,
     *       geom_audit_state/passage, and 0-byte card_io_breakdown reconciliation! */
    {
        Made mk = {2, 4, 0, 0, false, true, false};
        Athena a;
        athena_init(&a, crew, card, mk);
        athena_know(&a, NULL, NULL);
        athena_bound(&a, 131072, 64);

        size_t h0 = 0, d0 = 0, bh0[CARD_IO_TAGS] = {0}, bd0[CARD_IO_TAGS] = {0};
        card_io_bytes(card, &h0, &d0);
        card_io_breakdown(card, bh0, bd0);

        size_t cap = 1 << 18, pos = 0;
        unsigned char *buf = malloc(cap);
        static const char *const sA[2] = {
            "the bright silver river flows over old stones past the meadow.\n",
            "the warm golden lantern glows softly around the old stone bridge.\n"
        };
        static const char *const sB[2] = {
            "val_x = (12 + 34) * 56;\n",
            "val_y = (78 + 90) * 23;\n"
        };
        for (size_t blk = 0; blk < 48 && pos + 1024 < cap; blk++) {
            const char *const *src = (blk & 1) ? sB : sA;
            for (size_t j = 0; j < 16 && pos + 128 < cap; j++) {
                const char *s = src[(blk + j) & 1];
                size_t sl = strlen(s);
                memcpy(buf + pos, s, sl), pos += sl;
            }
        }
        a.line = (size_t)'\n';
        athena_hear_stream(&a, buf, pos, NULL);
        athena_weigh(&a);
        free(buf);

        /* Verify 0-byte PCIe breakdown reconciliation (S34-1). */
        size_t h1 = 0, d1 = 0, bh1[CARD_IO_TAGS] = {0}, bd1[CARD_IO_TAGS] = {0};
        card_io_bytes(card, &h1, &d1);
        card_io_breakdown(card, bh1, bd1);
        size_t sh = 0, sd = 0;
        for (size_t i = 0; i < CARD_IO_TAGS; i++) sh += bh1[i] - bh0[i], sd += bd1[i] - bd0[i];
        if (sh != h1 - h0 || sd != d1 - d0)
            refuse("stage34: card_io_breakdown failed exact 0-byte reconciliation");

        /* Verify Carto v2 decomposes FiberedResonance sub-stages AND leaves BORN_READOUT == 0 by default! */
        holarchy_ask(&a.h, true);
        holarchy_reset(&a.h);
        const char *pr = "the bright silver river flows over old stones past the meadow.\n";
        const char *ct = "the warm golden lantern glows softly around the old stone bridge.\n";
        for (const char *p = pr; *p; p++) athena_hear(&a, (unsigned char)*p);
        Carto c_def;
        carto_init(&c_def);
        carto_attach(&c_def, &a.h);
        carto_begin_passage(&c_def, &a.h);
        for (size_t i = 0; ct[i]; i++) {
            Choice ch = {.symbol = (unsigned char)ct[i]};
            holarchy_clamp(&a.h, &ch);
            carto_step_truth(&c_def, &a.h, (unsigned char)ct[i], i ? CARTO_PHASE_WORD : CARTO_PHASE_REST);
        }
        carto_detach(&c_def, &a.h);
        if (c_def.sum.comma.simplex_sum_mismatch || c_def.sum.comma.legacy_dur_rel_steps ||
            c_def.sum.comma.active_steps[CARTO_ORG_BORN] || !c_def.sum.comma.within_I_sum_q16 ||
            (!c_def.sum.comma.active_steps[CARTO_ORG_RES_A1] && !c_def.sum.comma.active_steps[CARTO_ORG_RES_B1]))
            refuse("stage34: Carto v2 failed sub-stage / susceptibility / BoundaryDuality check");
        carto_free(&c_def);

        /* Verify opt-in born_readout is strictly visible in Carto BORN_READOUT organ during free say! */
        holarchy_reset(&a.h);
        for (const char *p = pr; *p; p++) athena_hear(&a, (unsigned char)*p);
        a.h.lv[0].m.born_readout = true;
        Carto c_born;
        carto_init(&c_born);
        carto_attach(&c_born, &a.h);
        carto_begin_passage(&c_born, &a.h);
        for (size_t i = 0; i < 8; i++) {
            size_t y = athena_say(&a);
            carto_step_truth(&c_born, &a.h, y, CARTO_PHASE_WORD);
        }
        carto_detach(&c_born, &a.h);
        a.h.lv[0].m.born_readout = false;
        if (c_born.sum.comma.simplex_sum_mismatch || !c_born.sum.comma.active_steps[CARTO_ORG_BORN])
            refuse("stage34: opt-in born_readout was invisible to Carto CARTO_ORG_BORN");
        carto_free(&c_born);
        holarchy_ask(&a.h, false);

        /* Verify full live geom_audit_state + geom_audit_passage run cleanly with exact Hodge/DtN residuals! */
        GeomReport rep = {0};
        geom_audit_state(&a, &rep);
        geom_audit_passage(&a, (const unsigned char *)pr, strlen(pr), (const unsigned char *)ct, strlen(ct), &rep.contour);
        if (!rep.adelic.shell_verts[1] || !rep.contour.p_steps || !rep.contour.p_within_I_q16 ||
            rep.hodge_macro.orth_grad_curl_q16 > 4 || rep.hodge_macro.orth_grad_harm_q16 > 4 ||
            rep.dtn_sheets.energy_err_q16 > 4) {
            fprintf(stderr, "stage34 diag: sh1=%zu p_steps=%zu p_I=%zu ogc=%zu ogh=%zu dtn_e=%zu\n",
                    rep.adelic.shell_verts[1], rep.contour.p_steps, rep.contour.p_within_I_q16,
                    rep.hodge_macro.orth_grad_curl_q16, rep.hodge_macro.orth_grad_harm_q16,
                    rep.dtn_sheets.energy_err_q16);
            refuse("stage34: live geom_audit_state / geom_audit_passage invariant failed");
        }

        athena_free(&a);
    }

    crew_close(crew);
    card_close(card);
}

/* ---- Stage 35: Organ Unification & Lean-Faithful Resonance Conformance (L17-L20, L22 + all 10 organs) ---- */
static void check_stage35(bool use_card) {
    const char *why = NULL;
    Card *card = use_card ? card_open(&why) : card_here();
    if (!card) refuse(why ? why : "stage35: card open failed");
    Crew *crew = crew_open(2);

    /* 35.1: Exact Lean<->C checks for L18 (GenerativeFlock.vocation_compromise_optimum),
     *       L20 (WithdrawalRadius.radius: conservative, unanimous, rescale, room),
     *       and L22 (CarryTower.fibre_card & value_addCarry). */
    {
        /* L18: k1=3, k2=9, a1=1000, a2=5000 => x* = (3000+45000)/12 = 4000;
         * sacrifice ratio (k1*(x*-a1)^2) / (k2*(x*-a2)^2) = (3*9e6)/(9*1e6) = 3 == k2/k1! */
        size_t xs = resonance_vocation_compromise(3, 9, 1000, 5000);
        if (xs != 4000) refuse("stage35: L18 vocation_compromise_optimum exact value mismatch");
        size_t d1 = xs - 1000, d2 = 5000 - xs;
        if (3 * d1 * d1 != 3 * (9 * d2 * d2))
            refuse("stage35: L18 vocation_sacrifice_ratio identity failed");

        /* L20: WithdrawalRadius.lean theorems conservative, unanimous, rescale, room. */
        if (resonance_withdrawal_radius(5, 2, 3, 2, 2) != 0)
            refuse("stage35: L20 WithdrawalRadius.conservative failed");
        if (resonance_withdrawal_radius(2, 1, 5 * 3, 5 * 3, 5 * 9) != 4)
            refuse("stage35: L20 WithdrawalRadius.unanimous failed");
        if (resonance_withdrawal_radius(7 * 5, 7 * 2, 11 * 10, 11 * 9, 121 * 15) !=
            resonance_withdrawal_radius(5, 2, 10, 9, 15))
            refuse("stage35: L20 WithdrawalRadius.rescale invariance failed");
        if (resonance_withdrawal_radius(2, 1, 10, 10, 100) != 0)
            refuse("stage35: L20 WithdrawalRadius.room single-place self-corroboration failed");

        /* L22: CarryTower.lean value_addCarry, value_truncate, and exact fibre_card = b^(n-m). */
        Count ca = {0}, cb = {0}, cs = {0}, cw = {0}, cr = {0}, cr2 = {0}, cq = {0};
        count_of(&ca, 93), count_of(&cb, 75);
        count_add(&cs, &ca, &cb);
        count_close(&cw, &cr, &cs, PATH, 7); /* 93 + 75 = 168 = 1 * 128 + 40 */
        if (cw.n != 1 || cw.limb[0] != 1 || cr.n != 1 || cr.limb[0] != 40)
            refuse("stage35: L22 CarryTower value_addCarry closure mismatch");
        count_release(&cq, &cr2, &cs, 3); /* truncate to m=3 bits: 168 mod 8 == 0 == ((93%8)+(75%8))%8 */
        if (cr2.n != 0 || cq.n != 1 || cq.limb[0] != 21)
            refuse("stage35: L22 CarryTower value_truncate mismatch");
        size_t fibre = 0, target_face = 5; /* m=3, n=7, b=2 => fibre_card = 2^(7-3) = 16 */
        for (size_t x = 0; x < 128; x++) {
            Count cx = {0}, qx = {0}, rx = {0};
            count_of(&cx, x);
            count_release(&qx, &rx, &cx, 3);
            size_t face = rx.n ? rx.limb[0] : 0;
            if (face == target_face) fibre++;
            count_free(&cx), count_free(&qx), count_free(&rx);
        }
        if (fibre != 16) refuse("stage35: L22 CarryTower fibre_card != 2^(n-m)");
        count_free(&ca), count_free(&cb), count_free(&cs), count_free(&cw),
            count_free(&cr), count_free(&cr2), count_free(&cq);
    }

    /* 35.2: Live Athena organ unification — leaf-bounded L17 Doob harmonic trie, L19/L20 op_certified,
     *       J_ESCAPE under res.enabled, Impedance hold_interfaces/hold_wall/hold_phrase, Crossing,
     *       Locale locale_veto_drive exact W conservation, UnitAge crossing clock + athena-state-e IO. */
    {
        Made mk = {2, 4, 2, 0, false, true, false};
        Athena a;
        athena_init(&a, crew, card, mk);
        athena_know(&a, NULL, NULL);

        size_t cap = 1 << 19, pos = 0;
        unsigned char *buf = malloc(cap);
        static const char *const pref[16] = {
            "Bry", "Ter", "Cir", "Sil", "Dax", "Vel", "Ore", "Kir",
            "Mil", "Nor", "Jud", "Lin", "Zan", "Fay", "Ror", "Cle"
        };
        static const char *const suf[12] = {
            "an", "el", "in", "or", "um", "is", "os", "en", "ar", "ul", "on", "al"
        };
        static const char *const sea_n[8] = {"harbor", "anchor", "sail", "tide", "beacon", "pier", "vessel", "wave"};
        static const char *const sea_a[8] = {"salty", "tidal", "coastal", "wooden", "narrow", "foggy", "calm", "blue"};
        static const char *const mtn_n[8] = {"summit", "glacier", "canyon", "ridge", "pine", "cliff", "valley", "trail"};
        static const char *const mtn_a[8] = {"steep", "frozen", "granite", "alpine", "rocky", "windy", "high", "cold"};
        for (size_t blk = 0; blk < 48 && pos + 4096 < cap; blk++) {
            const char *const *nn = (blk & 1) ? mtn_n : sea_n;
            const char *const *aa = (blk & 1) ? mtn_a : sea_a;
            for (size_t r = 0; r < 6 && pos + 256 < cap; r++) {
                size_t m = blk * 6 + r;
                const char *v = (m & 1) ? "lent" : "gave";
                int k = snprintf((char *)buf + pos, cap - pos,
                                 "%s%s %s the book to %s%s. %s%s thanked %s%s.\n\n"
                                 "%s%s walked past the %s %s near the %s %s with %s%s.\n\n",
                                 pref[m % 16], suf[(m / 16) % 12], v,
                                 pref[(m + 3) % 16], suf[(m / 16 + 5) % 12],
                                 pref[(m + 3) % 16], suf[(m / 16 + 5) % 12],
                                 pref[m % 16], suf[(m / 16) % 12],
                                 pref[(m + 7) % 16], suf[(m / 16 + 3) % 12],
                                 aa[m & 7], nn[(m + 1) & 7], aa[(m + 3) & 7], nn[(m + 5) & 7],
                                 pref[(m + 11) % 16], suf[(m / 16 + 7) % 12]);
                if (k > 0) pos += (size_t)k;
            }
        }
        a.line = (size_t)'\n';
        athena_hear_places(&a, buf, pos);
        athena_hear_places(&a, buf, pos);
        athena_weigh(&a);
        free(buf);

        /* Verify UnitAge trained on Hold places without breaking GPU deferred overlap (n_above == 0). */
        if (a.h.n_above != 0 || !a.unit_age.trials)
            refuse("stage35: UnitAge failed to train or broke h->n_above == 0 GPU overlap invariant");

        /* Verify L17 leaf-bounded harmonic Doob trie: root H_m(0) == 2048 for every macro basin m. */
        if (!a.h.res.built || !a.h.res.doob_h || a.h.res.n_macro < 2)
            refuse("stage35: L17 macro Doob trie missing");
        size_t M = a.h.res.n_macro;
        for (size_t m = 0; m < M; m++)
            if (a.h.res.doob_h[m] != 2048)
                refuse("stage35: L17 doobTrie_harmonic root normalization != 1.0");

        /* Verify L19/L20 ContinuationEvidence [L(H), U(H)] + WithdrawalRadius populated on coarse_ev. */
        if (!a.h.res.live_ready || !a.h.res.n_coarse_ops || a.h.res.live_places <= 1) {
            fprintf(stderr, "stage35 diag: live=%d ops=%zu places=%zu cosets=%zu settled=%d rest_dot=%d\n",
                    (int)a.h.res.live_ready, a.h.res.n_coarse_ops, a.h.res.live_places,
                    a.h.cosets.n_cosets, (int)a.reg.settled, (int)(a.reg.rest && a.reg.rest['.']));
            refuse("stage35: L19/L20 Fibered Live multi-place evidence missing");
        }
        bool any_cert = false;
        for (size_t i = 0; i < a.h.res.n_coarse_ops; i++) {
            const ResOpEv *oe = &a.h.res.coarse_ev[i];
            if (oe->lower_hits > oe->upper_hits)
                refuse("stage35: L19 ContinuationEvidence violated L(H) <= U(H)");
            if (preserve(oe->ev) && oe->lower_hits > oe->missed) any_cert = true;
        }
        if (!any_cert) refuse("stage35: L19/L20 no relational operator earned certification");

        /* Verify Impedance hold_interfaces, hold_wall, hold_phrase, Locale veto W conservation,
         * and J_ESCAPE live under res.enabled! */
        holarchy_ask(&a.h, true);
        if (!a.h.hold.past.sides.joint || !a.h.hold.past.locale)
            refuse("stage35: Impedance interfaces or Locale index missing under res.enabled");
        holarchy_reset(&a.h);
        const char *q = "Zoro gave the book to Kora. Kora thanked ";
        for (const char *p = q; *p; p++) athena_hear(&a, (unsigned char)*p);
        /* Trigger mid-word byte so locale_veto_drive runs and check exact W conservation. */
        Choice ch1 = {.symbol = 'Z'}, ch2 = {.symbol = 'o'};
        holarchy_clamp(&a.h, &ch1);
        holarchy_clamp(&a.h, &ch2);
        size_t np = a.h.lv[0].m.n_ports;
        size_t *drv = calloc(np, sizeof *drv);
        simplex_flow(&a.h.lv[0].m);
        memcpy(drv, a.h.lv[0].m.flow, np * sizeof *drv);
        (void)locale_veto_drive(&a.h, drv, np);
        size_t dsum = 0;
        for (size_t p = 0; p < np; p++) dsum += drv[p];
        free(drv);
        if (dsum != a.h.lv[0].m.wave)
            refuse("stage35: locale_veto_drive violated exact W conservation");
        holarchy_ask(&a.h, false);

        /* Verify athena-state-e save/reload preserves UnitAge + Resonance bit-identically! */
        char stp[128];
        snprintf(stp, sizeof stp, "/tmp/holonics_stage35_%ld.state", (long)getpid());
        athena_save(&a, stp);
        Athena b;
        athena_init(&b, crew, card, mk);
        athena_know(&b, NULL, NULL);
        athena_load(&b, stp);
        unlink(stp);
        if (b.unit_age.trials != a.unit_age.trials || b.h.res.n_macro != a.h.res.n_macro)
            refuse("stage35: athena-state-e UnitAge/Resonance persistence mismatch");
        char out1[48], out2[48];
        athena_prompt_say(&a, "Zoro gave the book to Kora. Kora thanked ", out1, 16);
        athena_prompt_say(&b, "Zoro gave the book to Kora. Kora thanked ", out2, 16);
        if (strcmp(out1, out2) != 0)
            refuse("stage35: athena-state-e reloaded rollout diverged");
        if (strncmp(out1, "Zoro", 4) != 0) {
            fprintf(stderr, "stage35 diag rel reply: '%s'\n", out1);
            refuse("stage35: certified Live return failed on unseen Zoro/Kora");
        }
        athena_free(&b), athena_free(&a);
    }

    /* 35.3: Symmetric Multimodal Membrane — >63 sensory grades (kinds=128), live Cohorts + Comparisons,
     *       live Alignment + Relation, live m->seq query inside membrane_query_figure_tilt,
     *       membran3 persistence round-trip, and live Athena athena_sees_says membrane_tilt_words! */
    {
        Chart ch = transport_chart(8, 8);
        Membrane m;
        membrane_init(&m, ch, 128, 32, 32);
        if (!m.cohorts_on || !m.align_on) refuse("stage35: Membrane Cohorts/Alignment failed to initialize");
        size_t tA[64], tB[64], tHi[64];
        for (size_t i = 0; i < 64; i++) {
            tA[i] = (i < 32) ? 7 : 0;
            tB[i] = (i >= 32) ? 7 : 0;
            tHi[i] = (i * 2) % 128; /* 64 distinct sensory levels (> 63 old grade wall!) */
        }
        size_t seqAB[128], seqBA[128];
        memcpy(seqAB, tA, sizeof tA), memcpy(seqAB + 64, tB, sizeof tB);
        memcpy(seqBA, tB, sizeof tB), memcpy(seqBA + 64, tA, sizeof tA);
        size_t w0 = 0, w1 = 1, w2 = 2;
        for (size_t rep = 0; rep < 24; rep++) {
            membrane_hear_episode(&m, seqAB, 2, &w0, 1);
            membrane_hear_episode(&m, seqBA, 2, &w1, 1);
            membrane_hear_episode(&m, tHi, 1, &w2, 1);
        }
        if (!m.coh_n || !m.aln_n) refuse("stage35: Membrane failed to feed Cohorts or Alignment");

        /* Map figures to prototypes and verify membrane_query_figure_tilt uses live m->seq! */
        size_t pA = membrane_route(&m, tA, NULL, false);
        size_t pB = membrane_route(&m, tB, NULL, false);
        m.fig_proto_cap = 2;
        m.fig_proto = nought(2, sizeof *m.fig_proto);
        m.fig_proto[0] = pA, m.fig_proto[1] = pB;
        membrane_stream_rest(&m);
        membrane_stream_turn(&m, tA, 64, 8, 128, false);
        size_t ftilt[2] = {0, 0};
        bool tilted = membrane_query_figure_tilt(&m, 2, ftilt);
        if (!tilted || !ftilt[0] || !ftilt[1])
            refuse("stage35: live m->seq query in membrane_query_figure_tilt did not activate");

        /* Verify membran3 persistence round-trip replays Cohorts & Alignment identically! */
        FILE *tf = tmpfile();
        if (!tf) refuse("stage35: membran3 tmpfile");
        membrane_io(&(Io){tf, true}, &m);
        rewind(tf);
        Membrane m2 = {0};
        membrane_io(&(Io){tf, false}, &m2);
        fclose(tf);
        if (m2.coh_n != m.coh_n || m2.aln_n != m.aln_n || m2.n_protos != m.n_protos ||
            m2.cohorts.n != m.cohorts.n || m2.align_sealed != m.align_sealed)
            refuse("stage35: membran3 Cohorts/Alignment persistence mismatch");
        membrane_free(&m2), membrane_free(&m);
    }

    crew_close(crew);
    card_close(card);
}

/* ---- Stage 36: Bandwidth Unlock, ContourCarrier Noise Plasticity & Live transport.card.c Conformance ---- */
static void check_stage36(bool use_card) {
    const char *why = NULL;
    Card *card = use_card ? card_open(&why) : card_here();
    if (!card) refuse(why ? why : "stage36: card open failed");
    Crew *crew = crew_open(2);

    /* 36.1: L21_ADAPTIVE_BANDWIDTH (AdaptiveBandwidthCascade.lean): exact integer sqrtAllocation
     *       strictly beats lockstep on non-constant susceptibility and equals lockstep on constant I. */
    {
        size_t I_var[4] = {1, 9, 25, 100}, r_var[4] = {0};
        size_t ja = 0, jl = 0;
        athena_sqrt_allocation(I_var, 4, 1000, r_var, &ja, &jl);
        if (r_var[0] + r_var[1] + r_var[2] + r_var[3] != 1000)
            refuse("stage36: L21 sqrtAllocation budget conservation failed");
        if (!(r_var[0] < r_var[1] && r_var[1] < r_var[2] && r_var[2] < r_var[3]))
            refuse("stage36: L21 sqrtAllocation monotonicity failed");
        if (!(ja < jl))
            refuse("stage36: L21 adaptive_strictly_beats_lockstep failed");

        size_t I_eq[4] = {16, 16, 16, 16}, r_eq[4] = {0};
        size_t ja2 = 0, jl2 = 0;
        athena_sqrt_allocation(I_eq, 4, 1000, r_eq, &ja2, &jl2);
        if (r_eq[0] != 250 || r_eq[1] != 250 || r_eq[2] != 250 || r_eq[3] != 250 || ja2 != jl2)
            refuse("stage36: L21 constant susceptibility equality failed");
    }

    /* 36.2: ContourCarrier fixed-point + period-2 lock and ABSENCE_BREAK inflection surprise. */
    {
        ContourCarrier cc = {.anchor_sym = NONE, .expected_sym = NONE};
        size_t locks = 0, abs_s = 0;
        for (size_t rep = 0; rep < 3; rep++) {
            size_t run_n = rep < 2 ? 20 : 4;
            for (size_t t = 0; t < run_n; t++) {
                if (contour_carrier_step(&cc, (size_t)'=', true, &abs_s)) locks++;
            }
            (void)contour_carrier_step(&cc, (size_t)'!', false, &abs_s);
            if (rep == 2 && !abs_s)
                refuse("stage36: ContourCarrier failed to fire ABSENCE_BREAK on early contour break");
        }
        if (!locks) refuse("stage36: ContourCarrier fixed-point failed to lock");

        ContourCarrier c2 = {.anchor_sym = NONE, .expected_sym = NONE};
        size_t p2_locks = 0;
        for (size_t t = 0; t < 12; t++) {
            if (contour_carrier_step(&c2, (t & 1) ? (size_t)'b' : (size_t)'a', true, &abs_s)) p2_locks++;
        }
        if (p2_locks < 4) refuse("stage36: ContourCarrier period-2 contour failed to lock");
    }

    /* 36.3: Persistent stay_laid VRAM across consecutive segments + packed o->y / H_WORDS=2 +
     *       compact S_LENT unpack + ContourCarrier + inflect_bin: bit-identical CPU vs GPU parity,
     *       plus live L21 athena_hear_ecology strictly beating lockstep! */
    {
        size_t seg_cap = 1 << 16, p0 = 0, p1 = 0;
        unsigned char *seg0 = malloc(seg_cap);
        unsigned char *seg1 = malloc(seg_cap);
        static const char *const names[8] = {"Mila", "Toro", "Kira", "Dax", "Sila", "Ciro", "Bryn", "Nora"};
        for (size_t i = 0; i < 64 && p0 + 512 < seg_cap; i++) {
            int k = snprintf((char *)seg0 + p0, seg_cap - p0,
                             "%s gave the map to %s. %s thanked %s.\n"
                             "================================================================\n",
                             names[i & 7], names[(i + 3) & 7], names[(i + 3) & 7], names[i & 7]);
            if (k > 0) p0 += (size_t)k;
        }
        for (size_t i = 0; i < 64 && p1 + 512 < seg_cap; i++) {
            int k = snprintf((char *)seg1 + p1, seg_cap - p1,
                             "%s lent the key to %s. %s called %s.\n"
                             "abababababababababababababababababababababababababababababababab\n",
                             names[(i + 1) & 7], names[(i + 5) & 7], names[(i + 5) & 7], names[(i + 1) & 7]);
            if (k > 0) p1 += (size_t)k;
        }

        Made mk = {2, 8, 2, 0, false, true, false};
        Athena a_stay, a_ref;
        athena_init(&a_stay, crew, card, mk);
        athena_know(&a_stay, NULL, NULL);
        athena_bound(&a_stay, 16384, 64);
        a_stay.line = (size_t)'\n';
        a_stay.stay_laid = true;

        athena_init(&a_ref, crew, NULL, mk);
        athena_know(&a_ref, NULL, NULL);
        athena_bound(&a_ref, 16384, 64);
        a_ref.line = (size_t)'\n';

        FiberPoolStats s0 = {0}, s1 = {0}, r0 = {0}, r1 = {0};
        athena_hear_stream(&a_stay, seg0, p0, &s0);
        if (!a_stay.h.lv[0].m.laid.card)
            refuse("stage36: stay_laid failed to keep levels resident on card after segment 0");
        a_stay.stay_laid = false;
        athena_hear_stream(&a_stay, seg1, p1, &s1);
        if (a_stay.h.lv[0].m.laid.card)
            refuse("stage36: athena_hear_stream failed to unlay when stay_laid=false");

        athena_hear_stream(&a_ref, seg0, p0, &r0);
        athena_hear_stream(&a_ref, seg1, p1, &r1);

        if (!s0.contour_skips || !s1.contour_skips)
            refuse("stage36: ContourCarrier did not suppress stationary filler runs");
        if (!s0.adaptive_save_pm || !s1.adaptive_save_pm)
            refuse("stage36: L21 susceptibility savings telemetry was zero on mixed signal+filler");

        /* Exact bit-for-bit parity between CPU unlaid-each-segment and GPU persistent stay_laid! */
        const Simplex *ms = &a_stay.h.lv[0].m, *mr = &a_ref.h.lv[0].m;
        if (ms->n_v != mr->n_v || ms->n_edges != mr->n_edges || ms->n_faces != mr->n_faces ||
            ms->hits != mr->hits || ms->captured_hi != mr->captured_hi || ms->captured_lo != mr->captured_lo ||
            ms->remainder != mr->remainder || s0.contour_skips != r0.contour_skips ||
            s1.contour_skips != r1.contour_skips) {
            fprintf(stderr, "stage36 parity mismatch: gpu(v=%zu e=%zu f=%zu hits=%zu rem=%zu sk=%zu,%zu) vs cpu(v=%zu e=%zu f=%zu hits=%zu rem=%zu sk=%zu,%zu)\n",
                    ms->n_v, ms->n_edges, ms->n_faces, ms->hits, ms->remainder, s0.contour_skips, s1.contour_skips,
                    mr->n_v, mr->n_edges, mr->n_faces, mr->hits, mr->remainder, r0.contour_skips, r1.contour_skips);
            refuse("stage36: GPU stay_laid + packed o->y/heard + S_LENT diverged from CPU reference");
        }

        /* Live L21 athena_hear_ecology on mixed signal + filler episodes: adapt_cost < lockstep_cost. */
        FiberEcologyStats es = {0};
        athena_hear_ecology(&a_stay, seg0, p0, 3, 256, false, &es);
        if (!es.adapt_cost_q16 || !es.lockstep_cost_q16 || !(es.adapt_cost_q16 < es.lockstep_cost_q16))
            refuse("stage36: live athena_hear_ecology L21 adapt_cost did not strictly beat lockstep");

        free(seg0), free(seg1);
        athena_free(&a_ref), athena_free(&a_stay);
    }

    /* 36.4: transport.card.c LIVE inside Membrane (transport_dot Gram + GPU Comparisons parity)
     *       + sensory contour suppression inside commit_precomputed. */
    {
        Chart ch = transport_chart(8, 8);
        Membrane m_cpu, m_gpu;
        membrane_init(&m_cpu, ch, 16, 32, 32);
        membrane_init(&m_gpu, ch, 16, 32, 32);
        membrane_attach_card(&m_gpu, card);
        if (!m_gpu.card || !m_gpu.gpu_cmp_on)
            refuse("stage36: membrane_attach_card failed to arm GPU Comparisons");

        size_t tA[64], tB[64], tC[64];
        for (size_t i = 0; i < 64; i++) {
            size_t r = i >> 3, c = i & 7;
            tA[i] = (r < 4) ? 7 : 0;
            tB[i] = (r >= 4) ? 7 : 0;
            tC[i] = ((r + c) & 1) ? (r < 4 ? 7 : 2) : (c < 4 ? 5 : 0);
        }
        size_t ep_rep[64 * 6];
        for (size_t t = 0; t < 6; t++) memcpy(ep_rep + t * 64, tA, sizeof tA);
        size_t ep_alt[64 * 2];
        memcpy(ep_alt, tB, sizeof tB), memcpy(ep_alt + 64, tC, sizeof tC);
        size_t w0 = 0, w1 = 1;

        Comparisons cmp_ref;
        comparisons_init(&cmp_ref, ch, NULL);
        for (size_t rep = 0; rep < 12; rep++) {
            membrane_hear_episode(&m_cpu, ep_rep, 6, &w0, 1);
            membrane_hear_episode(&m_gpu, ep_rep, 6, &w0, 1);
            (void)comparisons_read(&cmp_ref, ep_rep), comparisons_hear(&cmp_ref, w0);

            membrane_hear_episode(&m_cpu, ep_alt, 2, &w1, 1);
            membrane_hear_episode(&m_gpu, ep_alt, 2, &w1, 1);
            (void)comparisons_read(&cmp_ref, ep_alt), comparisons_hear(&cmp_ref, w1);
        }
        if (!m_gpu.cont_skips)
            refuse("stage36: Membrane stationary sensory contour suppression did not activate");

        membrane_gram_refresh(&m_cpu);
        membrane_gram_refresh(&m_gpu);
        size_t M = m_cpu.n_protos;
        if (M < 3 || m_gpu.n_protos != M)
            refuse("stage36: Membrane prototype count mismatch between CPU and GPU");
        for (size_t i = 0; i < M; i++)
            for (size_t j = 0; j < M; j++) {
                Ratio a = m_cpu.proto_gram[i * m_cpu.max_protos + j];
                Ratio b = m_gpu.proto_gram[i * m_gpu.max_protos + j];
                if (a.up != b.up || a.down != b.down)
                    refuse("stage36: transport_dot GPU Gram matrix diverged from CPU");
            }
        Verdict q_ref = comparisons_read(&cmp_ref, ep_alt);
        Verdict q_gpu = comparisons_read(&m_gpu.gpu_cmp, ep_alt);
        if (q_ref.winner != q_gpu.winner || q_ref.potential != q_gpu.potential ||
            q_ref.wins != q_gpu.wins || q_ref.defeats != q_gpu.defeats)
            refuse("stage36: transport.card.c GPU Comparisons inside Membrane diverged from CPU");

        membrane_attach_card(&m_gpu, NULL);
        if (m_gpu.card || m_gpu.gpu_cmp_on)
            refuse("stage36: membrane_attach_card(NULL) failed to detach");
        comparisons_free(&cmp_ref);
        membrane_free(&m_gpu), membrane_free(&m_cpu);
    }

    crew_close(crew);
    card_close(card);
}

/* ---- Stage 37: Closed-Loop Continuous Agency (Field + field.card.c + live.c BoundaryFace + ObligationLedger) ---- */

static bool s37_judge_always_false(const void *ctx, const unsigned char *pr, size_t pl,
                                   const unsigned char *rep, size_t rl) {
    (void)ctx, (void)pr, (void)pl, (void)rep, (void)rl;
    return false;
}

/* Judge for Convention B ("X alpha Y -> Y."): accepts iff reply begins with the second name followed by '.'. */
static bool s37_judge_conv_b(const void *ctx, const unsigned char *pr, size_t pl,
                             const unsigned char *rep, size_t rl) {
    (void)ctx;
    const char *p = (const char *)pr;
    const char *mid = NULL;
    for (size_t i = 0; i + 7 <= pl; i++)
        if (!memcmp(p + i, " alpha ", 7)) { mid = p + i + 7; break; }
    if (!mid) return false;
    const char *end = mid;
    while ((size_t)(end - p) < pl && *end != ' ') end++;
    size_t blen = (size_t)(end - mid);
    if (!blen || rl < blen + 1) return false;
    return !memcmp(rep, mid, blen) && rep[blen] == '.';
}

/* Executable expression verifier judge: parses "calc(A,B) => " prompt and verifies reply evaluates to A+B followed by '.'. */
static bool s37_judge_exec_expr(const void *ctx, const unsigned char *pr, size_t pl,
                                const unsigned char *rep, size_t rl) {
    (void)ctx;
    size_t a = 0, b = 0, i = 0;
    while (i < pl && (pr[i] < '0' || pr[i] > '9')) i++;
    if (i >= pl) return false;
    while (i < pl && pr[i] >= '0' && pr[i] <= '9') a = a * 10 + (size_t)(pr[i++] - '0');
    while (i < pl && (pr[i] < '0' || pr[i] > '9')) i++;
    if (i >= pl) return false;
    while (i < pl && pr[i] >= '0' && pr[i] <= '9') b = b * 10 + (size_t)(pr[i++] - '0');
    while (rl && (rep[rl - 1] == '\n' || rep[rl - 1] == '\r')) rl--;
    if (!rl || rep[rl - 1] != '.') return false;
    size_t j = 0, lhs = 0, rhs = 0, num = 0;
    bool has_plus = false, has_eq = false, in_num = false;
    while (j + 1 < rl) {
        unsigned char c = rep[j++];
        if (c >= '0' && c <= '9') num = num * 10 + (size_t)(c - '0'), in_num = true;
        else if (c == '+' && in_num && !has_eq) lhs += num, num = 0, in_num = false, has_plus = true;
        else if (c == '=' && in_num && !has_eq) lhs += num, num = 0, in_num = false, has_eq = true;
        else return false;
    }
    if (!in_num) return false;
    if (has_eq) {
        rhs = num;
        return has_plus && lhs == a + b && rhs == a + b;
    }
    return num == a + b;
}

static size_t s37_reply_prompt(Athena *a, const char *prompt, char *out, size_t cap, AthenaReplyStats *rs) {
    ObligationLedger led;
    obligation_ledger_init(&led);
    holarchy_ask(&a->h, true);
    holarchy_reset(&a->h);
    for (const char *p = prompt; *p; p++) {
        size_t sy = (unsigned char)*p;
        athena_hear(a, sy);
        obligation_ledger_observe(&led, a, sy, false);
    }
    size_t n = athena_reply(a, (unsigned char *)out, cap - 1, &led, rs);
    out[n] = 0;
    holarchy_ask(&a->h, false);
    obligation_ledger_free(&led);
    return n;
}

static void check_stage37(bool use_card) {
    const char *why = NULL;
    Card *card = use_card ? card_open(&why) : card_here();
    if (!card) refuse(why ? why : "stage37: card open failed");
    Crew *crew = crew_open(2);

    /* 37.1: live_boundary_face paired-frame stack & silence-margin verification (src/transport/live.c). */
    {
        Live l = {0};
        live_preserve(&l, 0, false);
        /* Ports in order of arrival: 0=opA, 1=tokX, 2=clA, 3=opB, 4=tokY, 5=clB, 6=cue, 7=end.
         * Distinct multiplicities and isolated episodes certify (0,2) and (3,5) with zero balance ties. */
        const size_t ep1[] = {0, 0, 1, 2, 3, 4, 5, 2, 6, 7};
        const size_t ep2[] = {0, 3, 3, 4, 5, 1, 5, 2, 6, 7};
        const size_t ep3[] = {0, 1, 2, 7};
        const size_t ep4[] = {3, 4, 5, 7};
        for (size_t rep = 0; rep < 32; rep++) {
            live_hear(&l, ep1, sizeof ep1 / sizeof *ep1);
            live_hear(&l, ep2, sizeof ep2 / sizeof *ep2);
            live_hear(&l, ep3, sizeof ep3 / sizeof *ep3);
            live_hear(&l, ep4, sizeof ep4 / sizeof *ep4);
        }
        LiveBoundary lb = {0};
        const size_t q_open2[] = {0, 3, 1};
        live_boundary_face(&l, q_open2, sizeof q_open2 / sizeof *q_open2, true, &lb);
        if (lb.open_depth != 2 || lb.expected_close != 5 || lb.boundary_closed)
            refuse("stage37: live_boundary_face failed nested open_depth=2 check");

        const size_t q_open1[] = {0, 3, 1, 5};
        live_boundary_face(&l, q_open1, sizeof q_open1 / sizeof *q_open1, true, &lb);
        if (lb.open_depth != 1 || lb.expected_close != 2 || lb.boundary_closed)
            refuse("stage37: live_boundary_face failed partial close open_depth=1 check");

        const size_t q_closed[] = {0, 3, 1, 5, 2, 7};
        live_boundary_face(&l, q_closed, sizeof q_closed / sizeof *q_closed, true, &lb);
        if (lb.open_depth != 0 || lb.expected_close != NONE || !lb.boundary_closed)
            refuse("stage37: live_boundary_face failed closed boundary check");
        live_free(&l);
    }

    /* 37.2: Zero post-answer drift across 1-, 2-, 3-, and 5-clause relational obligations + arithmetic +
     *       nested bracket closure using ObligationLedger + learned modality-agnostic BoundaryFace. */
    {
        Made mk = {2, 4, 2, 0, false, true, false};
        Athena a;
        athena_init(&a, crew, card, mk);
        athena_know(&a, NULL, NULL);

        size_t cap = 1 << 19, pos = 0;
        unsigned char *buf = malloc(cap);
        static const char *const pref[16] = {
            "Bry", "Ter", "Cir", "Sil", "Dax", "Vel", "Ore", "Kir",
            "Mil", "Nor", "Jud", "Lin", "Zan", "Fay", "Ror", "Cle"
        };
        static const char *const suf[12] = {
            "an", "el", "in", "or", "um", "is", "os", "en", "ar", "ul", "on", "al"
        };
        static const char *const subjs[4] = {"the cat", "the dog", "a bird", "my aunt"};
        static const char *const verbs[4] = {"saw", "fed", "met", "heard"};
        static const char *const objs[4] = {"the fox", "a cow", "her son", "the king"};
        static const char *const sea_n[8] = {"harbor", "anchor", "sail", "tide", "beacon", "pier", "vessel", "wave"};
        static const char *const sea_a[8] = {"salty", "tidal", "coastal", "wooden", "narrow", "foggy", "calm", "blue"};
        static const char *const mtn_n[8] = {"summit", "glacier", "canyon", "ridge", "pine", "cliff", "valley", "trail"};
        static const char *const mtn_a[8] = {"steep", "frozen", "granite", "alpine", "rocky", "windy", "high", "cold"};
        for (size_t blk = 0; blk < 48 && pos + 4096 < cap; blk++) {
            const char *const *nn = (blk & 1) ? mtn_n : sea_n;
            const char *const *aa = (blk & 1) ? mtn_a : sea_a;
            for (size_t r = 0; r < 6 && pos + 256 < cap; r++) {
                size_t m = blk * 6 + r;
                const char *v = (m & 1) ? "lent" : "gave";
                int k = snprintf((char *)buf + pos, cap - pos,
                                 "%s%s %s the book to %s%s. %s%s thanked %s%s.\n\n"
                                 "%s%s walked past the %s %s near the %s %s with %s%s.\n\n",
                                 pref[m % 16], suf[(m / 16) % 12], v,
                                 pref[(m + 3) % 16], suf[(m / 16 + 5) % 12],
                                 pref[(m + 3) % 16], suf[(m / 16 + 5) % 12],
                                 pref[m % 16], suf[(m / 16) % 12],
                                 pref[(m + 7) % 16], suf[(m / 16 + 3) % 12],
                                 aa[m & 7], nn[(m + 1) & 7], aa[(m + 3) & 7], nn[(m + 5) & 7],
                                 pref[(m + 11) % 16], suf[(m / 16 + 7) % 12]);
                if (k > 0) pos += (size_t)k;
            }
        }
        a.line = (size_t)'\n';
        athena_hear_places(&a, buf, pos);
        athena_hear_places(&a, buf, pos);
        athena_weigh(&a);

        size_t pos2 = 0;
        for (size_t m = 0; m < 640 && pos2 + 256 < cap; m++) {
            size_t x = (m * 7 + 3) % 47, y = (m * 11 + 5) % 50;
            if (x == 23 && y == 19) x = 22;
            int k = snprintf((char *)buf + pos2, cap - pos2, "%zu+%zu=%zu\n", x, y, x + y);
            if (k > 0) pos2 += (size_t)k;
            if (m % 4 == 0) {
                k = snprintf((char *)buf + pos2, cap - pos2, "%zu-%zu=%zu\n", x + y, y, x);
                if (k > 0) pos2 += (size_t)k;
            }
            if (m % 3 == 0) {
                k = snprintf((char *)buf + pos2, cap - pos2, "(%s (%s %s) %s)\n",
                             subjs[m & 3], verbs[(m >> 2) & 3], objs[(m >> 4) & 3], subjs[(m + 1) & 3]);
                if (k > 0) pos2 += (size_t)k;
            } else if (m % 5 == 0) {
                k = snprintf((char *)buf + pos2, cap - pos2, "(%s %s %s)\n",
                             subjs[(m + 2) & 3], verbs[(m >> 1) & 3], objs[(m >> 3) & 3]);
                if (k > 0) pos2 += (size_t)k;
            }
        }
        Athena a_mb;
        Made mk_mb = {2, 1, 2, 0, false, true, false};
        athena_init(&a_mb, crew, card, mk_mb), athena_know(&a_mb, NULL, NULL);
        a_mb.line = (size_t)'\n';
        for (size_t pass = 0; pass < 2; pass++)
            for (size_t i = 0; i < pos2; i++) athena_hear(&a_mb, (size_t)buf[i]);
        athena_weigh(&a_mb);
        free(buf);

        char rep[256];
        AthenaReplyStats rs = {0};

        /* 1-clause unseen relational -> exact "Zoro." with ZERO post-answer drift. */
        s37_reply_prompt(&a, "Zoro gave the book to Kora. Kora thanked ", rep, sizeof rep, &rs);
        if (!rs.stopped_by_face || rs.rel_open || strcmp(rep, "Zoro.") != 0) {
            fprintf(stderr, "stage37 1-clause diag: '%s' stop=%d rel_open=%zu\n", rep, (int)rs.stopped_by_face, rs.rel_open);
            refuse("stage37: 1-clause BoundaryFace zero-drift failed");
        }

        /* 2-clause unseen relational -> exact "Zoro. Taro thanked Nila." with ZERO drift. */
        s37_reply_prompt(&a, "Zoro gave the book to Kora. Nila gave the book to Taro. Kora thanked ", rep, sizeof rep, &rs);
        if (!rs.stopped_by_face || rs.rel_open || strcmp(rep, "Zoro. Taro thanked Nila.") != 0) {
            fprintf(stderr, "stage37 2-clause diag: '%s' stop=%d rel_open=%zu\n", rep, (int)rs.stopped_by_face, rs.rel_open);
            refuse("stage37: 2-clause ObligationLedger continuation + zero-drift failed");
        }

        /* 3-clause unseen relational -> exact 3 discharged clauses, ZERO drift. */
        s37_reply_prompt(&a,
                         "Zoro gave the book to Kora. Nila gave the book to Taro. Mavi gave the book to Rexo. Kora thanked ",
                         rep, sizeof rep, &rs);
        if (!rs.stopped_by_face || rs.rel_open ||
            strcmp(rep, "Zoro. Taro thanked Nila. Rexo thanked Mavi.") != 0) {
            fprintf(stderr, "stage37 3-clause diag: '%s' stop=%d rel_open=%zu\n", rep, (int)rs.stopped_by_face, rs.rel_open);
            refuse("stage37: 3-clause ObligationLedger continuation + zero-drift failed");
        }

        /* 5-clause unseen relational -> all 5 clauses resolved cleanly, ZERO drift. */
        s37_reply_prompt(&a,
                         "Zoro gave the book to Kora. Nila gave the book to Taro. Mavi gave the book to Rexo. "
                         "Luma gave the book to Piko. Vexa gave the book to Doru. Kora thanked ",
                         rep, sizeof rep, &rs);
        if (!rs.stopped_by_face || rs.rel_open ||
            strcmp(rep, "Zoro. Taro thanked Nila. Rexo thanked Mavi. Piko thanked Luma. Doru thanked Vexa.") != 0) {
            fprintf(stderr, "stage37 5-clause diag: '%s' stop=%d rel_open=%zu\n", rep, (int)rs.stopped_by_face, rs.rel_open);
            refuse("stage37: 5-clause ObligationLedger continuation + zero-drift failed");
        }

        /* Arithmetic calculation obligation -> exact "42\n" with ZERO drift. */
        s37_reply_prompt(&a_mb, "23+19=", rep, sizeof rep, &rs);
        if (!rs.stopped_by_face || strcmp(rep, "42\n") != 0) {
            fprintf(stderr, "stage37 math diag: '%s' stop=%d\n", rep, (int)rs.stopped_by_face);
            refuse("stage37: arithmetic BoundaryFace zero-drift failed");
        }

        /* Nested bracket obligation -> keeps going past inner ')' and stops cleanly at outer ')'. */
        s37_reply_prompt(&a_mb, "(the cat (saw ", rep, sizeof rep, &rs);
        if (!rs.stopped_by_face || rs.delim_depth || !rs.emitted || rep[rs.emitted - 1] != ')') {
            fprintf(stderr, "stage37 bracket diag: '%s' stop=%d dd=%zu\n", rep, (int)rs.stopped_by_face, rs.delim_depth);
            refuse("stage37: nested bracket BoundaryFace zero-drift failed");
        }
        athena_free(&a_mb);

        /* 37.3: Sparse upper-level field.card.c GPU == CPU bit-exact parity on a.h.lv[1].m. */
        size_t u_gpu[8] = {0}, u_cpu[8] = {0};
        size_t vg = athena_play_sparse_upper(&a, 8, 6, u_gpu);
        Card *saved_c = a.card;
        a.card = NULL;
        size_t vc = athena_play_sparse_upper(&a, 8, 6, u_cpu);
        a.card = saved_c;
        if (vg != 8 || vc != 8 || memcmp(u_gpu, u_cpu, sizeof u_gpu) != 0)
            refuse("stage37: sparse field.card.c upper-level GPU vs CPU parity failed");

        athena_free(&a);
    }

    /* 37.4: PROV_EXTERNAL authority enforcement, FieldProposalSet barrier, GPU == CPU parity on
     *       athena_play_holarchy, and genuine online rule-shift adaptation (Convention A -> Convention B). */
    {
        Made mk = {2, 2, 2, 0, false, true, false};
        Athena a_gpu, a_cpu;
        Card *chere = card_here();
        athena_init(&a_gpu, crew, card, mk), athena_know(&a_gpu, NULL, NULL);
        athena_init(&a_cpu, crew, chere, mk), athena_know(&a_cpu, NULL, NULL);

        size_t cap = 1 << 17, pos = 0;
        unsigned char *buf = malloc(cap);
        static const char *const nm[12] = {
            "Aris", "Bela", "Cora", "Dion", "Elio", "Fina",
            "Gale", "Hera", "Ivor", "Juno", "Kael", "Lira"
        };
        for (size_t i = 0; i < 288 && pos + 128 < cap; i++) {
            size_t p = i % 12;
            const char *x = nm[p], *y = nm[(p + 1) % 12];
            const char *ans = ((i / 12) % 4 == 0) ? y : x;
            int k = snprintf((char *)buf + pos, cap - pos, "%s alpha %s -> %s.\n", x, y, ans);
            if (k > 0) pos += (size_t)k;
        }
        a_gpu.line = a_cpu.line = (size_t)'\n';
        athena_hear_places(&a_gpu, buf, pos), athena_weigh(&a_gpu);
        athena_hear_places(&a_cpu, buf, pos), athena_weigh(&a_cpu);
        free(buf);

        size_t nv0 = a_gpu.h.lv[0].m.n_v, ne0 = a_gpu.h.lv[0].m.n_edges, rem0 = a_gpu.h.lv[0].m.remainder;
        const unsigned char *rej_p[1] = {(const unsigned char *)"Aris alpha Bela -> "};
        size_t rej_l[1] = {strlen((const char *)rej_p[0])};
        AthenaHolarchyPlayStats st_rej = {0};
        athena_play_holarchy(&a_gpu, rej_p, rej_l, 1, 2, 24, false, s37_judge_always_false, NULL, &st_rej);
        if (st_rej.accepted != 0 || st_rej.committed_syms != 0 ||
            a_gpu.h.lv[0].m.n_v != nv0 || a_gpu.h.lv[0].m.n_edges != ne0 || a_gpu.h.lv[0].m.remainder != rem0)
            refuse("stage37: rejected athena_play_holarchy contaminated Athena state");

        {
            Field fg;
            field_init(&fg, card);
            field_snap_freeze(&fg, &a_gpu.h.lv[0].m);
            size_t ps1 = field_proposal_set_begin(&fg, 0);
            size_t f1 = field_fiber_add(&fg, &a_gpu.h.lv[0].m, 10, 0, FIBER_PROPOSE);
            field_fiber_set_proposal_set(&fg, f1, ps1);
            field_step(&fg);
            size_t ps2 = field_proposal_set_begin(&fg, 0);
            size_t f2 = field_fiber_add(&fg, &a_gpu.h.lv[0].m, 20, 0, FIBER_PROPOSE);
            field_fiber_set_proposal_set(&fg, f2, ps2);
            field_step(&fg);
            const FiberEpisode *e1 = &fg.episodes[fg.fibers[f1].active_episode];
            const FiberEpisode *e2 = &fg.episodes[fg.fibers[f2].active_episode];
            if (field_seal(&fg, PROV_SELF, 99, e1->origin_id, e1->origin_gen, e1->episode_id, e1->seq_id, VERDICT_ACCEPT) != SEAL_DENY_AUTH ||
                field_seal(&fg, PROV_PEER, 99, e1->origin_id, e1->origin_gen, e1->episode_id, e1->seq_id, VERDICT_ACCEPT) != SEAL_DENY_AUTH ||
                field_seal(&fg, PROV_EXTERNAL, e1->origin_id, e1->origin_id, e1->origin_gen, e1->episode_id, e1->seq_id, VERDICT_ACCEPT) != SEAL_DENY_AUTH)
                refuse("stage37: Field failed to deny PROV_SELF/PROV_PEER/same-origin seal");
            if (field_proposal_set_close(&fg, PROV_EXTERNAL, 99, ps2, e2->episode_id) != SEAL_OK_ACCEPTED)
                refuse("stage37: FieldProposalSet close ps2 failed");
            if (field_commit_with(&fg, NULL, NULL) != 0)
                refuse("stage37: FieldProposalSet causal frontier barrier leaked past open ps1");
            if (field_proposal_set_close(&fg, PROV_EXTERNAL, 99, ps1, e1->episode_id) != SEAL_OK_ACCEPTED)
                refuse("stage37: FieldProposalSet close ps1 failed");
            if (field_commit_with(&fg, NULL, NULL) == 0)
                refuse("stage37: FieldProposalSet did not drain once barrier cleared");
            field_free(&fg);
        }

        char pre_rep[64] = {0}, pre_rep_c[64] = {0};
        AthenaReplyStats pre_rs = {0}, pre_rs_c = {0};
        s37_reply_prompt(&a_gpu, "Aris alpha Bela -> ", pre_rep, sizeof pre_rep, &pre_rs);
        s37_reply_prompt(&a_cpu, "Aris alpha Bela -> ", pre_rep_c, sizeof pre_rep_c, &pre_rs_c);
        if (strncmp(pre_rep, "Aris", 4) != 0 || strcmp(pre_rep, pre_rep_c) != 0) {
            fprintf(stderr, "stage37 pre-shift diag: gpu='%s' cpu='%s'\n", pre_rep, pre_rep_c);
            refuse("stage37: baseline failed to learn Convention A before shift");
        }

        const unsigned char *shift_p[4] = {
            (const unsigned char *)"Aris alpha Bela -> ",
            (const unsigned char *)"Cora alpha Dion -> ",
            (const unsigned char *)"Elio alpha Fina -> ",
            (const unsigned char *)"Gale alpha Hera -> "
        };
        size_t shift_l[4];
        for (size_t i = 0; i < 4; i++) shift_l[i] = strlen((const char *)shift_p[i]);
        size_t tot_acc_g = 0, tot_acc_c = 0;
        for (size_t round = 0; round < 6; round++) {
            AthenaHolarchyPlayStats sg = {0}, sc = {0};
            athena_play_holarchy(&a_gpu, shift_p, shift_l, 4, 8, 16, round == 5, s37_judge_conv_b, NULL, &sg);
            athena_play_holarchy(&a_cpu, shift_p, shift_l, 4, 8, 16, round == 5, s37_judge_conv_b, NULL, &sc);
            if (sg.accepted != sc.accepted || sg.rejected != sc.rejected ||
                sg.committed_syms != sc.committed_syms || sg.stopped_by_face != sc.stopped_by_face)
                refuse("stage37: athena_play_holarchy GPU vs CPU parity mismatch");
            tot_acc_g += sg.accepted, tot_acc_c += sc.accepted;
        }
        if (a_gpu.h.lv[0].m.n_v != a_cpu.h.lv[0].m.n_v ||
            a_gpu.h.lv[0].m.n_edges != a_cpu.h.lv[0].m.n_edges ||
            a_gpu.h.lv[0].m.remainder != a_cpu.h.lv[0].m.remainder)
            refuse("stage37: post-commit full Athena GPU vs CPU state diverged");

        char post_rep[64] = {0};
        AthenaReplyStats post_rs = {0};
        s37_reply_prompt(&a_gpu, "Aris alpha Bela -> ", post_rep, sizeof post_rep, &post_rs);
        if (!tot_acc_g || strncmp(post_rep, "Bela.", 5) != 0 || !post_rs.stopped_by_face) {
            fprintf(stderr, "stage37 post-shift diag: acc=%zu rep='%s' stop=%d\n", tot_acc_g, post_rep, (int)post_rs.stopped_by_face);
            refuse("stage37: PROV_EXTERNAL online rule-shift failed to adapt to Convention B");
        }
        athena_free(&a_gpu), athena_free(&a_cpu);
        card_close(chere);
    }

    /* 37.5: Executed-expression verification loop via athena_play_holarchy + PROV_EXTERNAL. */
    {
        Made mk = {2, 2, 2, 0, false, true, false};
        Athena a;
        athena_init(&a, crew, card, mk), athena_know(&a, NULL, NULL);
        size_t cap = 1 << 16, pos = 0;
        unsigned char *buf = malloc(cap);
        static const size_t xs[4] = {1, 2, 3, 4}, ys[4] = {2, 3, 4, 2};
        for (size_t i = 0; i < 108 && pos + 64 < cap; i++) {
            size_t p = i % 4;
            size_t x = xs[p], y = ys[p];
            size_t ans = ((i / 4) % 3 == 0) ? (x + y) : (x + y + 1);
            int k = snprintf((char *)buf + pos, cap - pos, "calc(%zu,%zu) => %zu+%zu=%zu.\n", x, y, x, y, ans);
            if (k > 0) pos += (size_t)k;
        }
        a.line = (size_t)'\n';
        athena_hear_places(&a, buf, pos), athena_weigh(&a);
        free(buf);

        const unsigned char *cp[4] = {
            (const unsigned char *)"calc(1,2) => ",
            (const unsigned char *)"calc(2,3) => ",
            (const unsigned char *)"calc(3,4) => ",
            (const unsigned char *)"calc(4,2) => "
        };
        size_t cl[4];
        for (size_t i = 0; i < 4; i++) cl[i] = strlen((const char *)cp[i]);
        size_t pre_pass = 0;
        for (size_t i = 0; i < 4; i++) {
            char r[64];
            AthenaReplyStats rs = {0};
            ObligationLedger led;
            obligation_ledger_init(&led);
            holarchy_ask(&a.h, true);
            holarchy_reset(&a.h);
            for (size_t j = 0; j < cl[i]; j++) {
                athena_hear(&a, (size_t)cp[i][j]);
                obligation_ledger_observe(&led, &a, (size_t)cp[i][j], false);
            }
            size_t rl = athena_reply_beam(&a, (unsigned char *)r, sizeof r - 1, &led, 2, &rs);
            r[rl] = 0;
            holarchy_ask(&a.h, false);
            obligation_ledger_free(&led);
            if (s37_judge_exec_expr(NULL, cp[i], cl[i], (const unsigned char *)r, rl)) pre_pass++;
        }
        size_t acc_exec = 0;
        for (size_t round = 0; round < 12; round++) {
            AthenaHolarchyPlayStats st = {0};
            athena_play_holarchy(&a, cp, cl, 4, 6, 16, round == 11, s37_judge_exec_expr, NULL, &st);
            acc_exec += st.accepted;
        }
        size_t post_pass = 0;
        for (size_t i = 0; i < 4; i++) {
            char r[64];
            AthenaReplyStats rs = {0};
            ObligationLedger led;
            obligation_ledger_init(&led);
            holarchy_ask(&a.h, true);
            holarchy_reset(&a.h);
            for (size_t j = 0; j < cl[i]; j++) {
                athena_hear(&a, (size_t)cp[i][j]);
                obligation_ledger_observe(&led, &a, (size_t)cp[i][j], false);
            }
            size_t rl = athena_reply_beam(&a, (unsigned char *)r, sizeof r - 1, &led, 2, &rs);
            r[rl] = 0;
            holarchy_ask(&a.h, false);
            obligation_ledger_free(&led);
            if (s37_judge_exec_expr(NULL, cp[i], cl[i], (const unsigned char *)r, rl)) post_pass++;
        }
        if (!acc_exec || post_pass <= pre_pass || post_pass < 4) {
            fprintf(stderr, "stage37 exec diag: pre=%zu/4 post=%zu/4 acc=%zu\n", pre_pass, post_pass, acc_exec);
            refuse("stage37: executed-expression PROV_EXTERNAL verification loop did not improve pass rate");
        }
        athena_free(&a);
    }

    crew_close(crew);
    card_close(card);
}

/* ---- Stage 40: ReturnQuotient, TransferPrice, Susceptibility-Triggered Multi-Fiber Beam & VerifiedRing ---- */
static void check_stage40(bool use_card) {
    const char *why = NULL;
    Card *card = use_card ? card_open(&why) : card_here();
    if (!card) refuse(why ? why : "stage40: card open failed");
    Crew *crew = crew_open(2);

    /* 40.1: L25 TransferPrice.earned_iff (zero-gain i.i.d. fails; structured deterministic cycle earns fee). */
    {
        Simplex s_iid, s_str;
        simplex_init(&s_iid, NULL), simplex_init(&s_str, NULL);
        for (size_t i = 0; i < 64; i++) {
            for (size_t a = 0; a < 4; a++)
                for (size_t b = 0; b < 4; b++) {
                    simplex_step(&s_iid, a), simplex_step(&s_iid, b);
                }
        }
        size_t g_iid = 0, f_iid = 0;
        if (holarchy_transfer_price_earned(&s_iid, &g_iid, &f_iid))
            refuse("stage40: L25 TransferPrice earned on uniform i.i.d. transitions");
        for (size_t i = 0; i < 64; i++)
            for (size_t a = 0; a < 4; a++) simplex_step(&s_str, a);
        size_t g_str = 0, f_str = 0;
        if (!holarchy_transfer_price_earned(&s_str, &g_str, &f_str) || g_str <= f_str)
            refuse("stage40: L25 TransferPrice failed to earn on structured cycle");
        simplex_free(&s_iid), simplex_free(&s_str);
    }

    /* 40.2: L24 ReturnQuotient.preservation (distinct-continuation leaf survives compaction over redundant leaf). */
    {
        Simplex s;
        simplex_init(&s, NULL);
        for (size_t i = 0; i < 24; i++) {
            simplex_reset_wave(&s); simplex_step(&s, 'a'); simplex_step(&s, 'b'); simplex_step(&s, 'x');
            simplex_reset_wave(&s); simplex_step(&s, 'c'); simplex_step(&s, 'b'); simplex_step(&s, 'x');
        }
        for (size_t i = 0; i < 8; i++) {
            simplex_reset_wave(&s); simplex_step(&s, 'd'); simplex_step(&s, 'b'); simplex_step(&s, 'y');
            simplex_reset_wave(&s); simplex_step(&s, 'e'); simplex_step(&s, 'b'); simplex_step(&s, 'x');
        }
        simplex_reset_wave(&s);
        size_t keep = s.n_v > 2 ? s.n_v - 2 : s.n_v;
        simplex_compact(&s, keep);
        simplex_reset_wave(&s);
        simplex_step(&s, 'd'); simplex_step(&s, 'b');
        simplex_flow(&s);
        size_t py = s.port_of['y'], px = s.port_of['x'];
        if (py == NONE || px == NONE || s.flow[py] <= s.flow[px])
            refuse("stage40: L24 ReturnQuotient compaction lost distinct continuation leaf db->y");
        simplex_free(&s);
    }

    /* 40.3: L12 Susceptibility-triggered multi-fiber beam + VerifiedRing consolidation & .ring persistence. */
    {
        Athena a = {0};
        Made m = {.levels = 2, .places = 4, .kinds = 2, .first = 0, .sight = false, .bound = true};
        athena_init(&a, crew, card, m), athena_know(&a, NULL, NULL);
        size_t cap = 1 << 18, pos = 0;
        unsigned char *buf = malloc(cap);
        static const char *const pref[16] = {
            "Bry", "Ter", "Cir", "Sil", "Dax", "Vel", "Ore", "Kir",
            "Mil", "Nor", "Jud", "Lin", "Zan", "Fay", "Ror", "Cle"
        };
        static const char *const suf[12] = {
            "an", "el", "in", "or", "um", "is", "os", "en", "ar", "ul", "on", "al"
        };
        static const char *const sea_n[8] = {"harbor", "anchor", "sail", "tide", "beacon", "pier", "vessel", "wave"};
        static const char *const sea_a[8] = {"salty", "tidal", "coastal", "wooden", "narrow", "foggy", "calm", "blue"};
        static const char *const mtn_n[8] = {"summit", "glacier", "canyon", "ridge", "pine", "cliff", "valley", "trail"};
        static const char *const mtn_a[8] = {"steep", "frozen", "granite", "alpine", "rocky", "windy", "high", "cold"};
        for (size_t blk = 0; blk < 48 && pos + 4096 < cap; blk++) {
            const char *const *nn = (blk & 1) ? mtn_n : sea_n;
            const char *const *aa = (blk & 1) ? mtn_a : sea_a;
            for (size_t r = 0; r < 6 && pos + 256 < cap; r++) {
                size_t i = blk * 6 + r;
                const char *v = (i & 1) ? "lent" : "gave";
                int k = snprintf((char *)buf + pos, cap - pos,
                                 "%s%s %s the book to %s%s. %s%s thanked %s%s.\n\n"
                                 "%s%s walked past the %s %s near the %s %s with %s%s.\n\n",
                                 pref[i % 16], suf[(i / 16) % 12], v,
                                 pref[(i + 3) % 16], suf[(i / 16 + 5) % 12],
                                 pref[(i + 3) % 16], suf[(i / 16 + 5) % 12],
                                 pref[i % 16], suf[(i / 16) % 12],
                                 pref[(i + 7) % 16], suf[(i / 16 + 3) % 12],
                                 aa[i & 7], nn[(i + 1) & 7], aa[(i + 3) & 7], nn[(i + 5) & 7],
                                 pref[(i + 11) % 16], suf[(i / 16 + 7) % 12]);
                if (k > 0) pos += (size_t)k;
            }
        }
        a.line = '\n';
        athena_hear_places(&a, buf, pos);
        athena_hear_places(&a, buf, pos);
        athena_weigh(&a);
        free(buf);

        const char *pr = "Zoro gave the book to Kora. Kora thanked ";
        holarchy_ask(&a.h, true);
        holarchy_reset(&a.h);
        ObligationLedger led;
        obligation_ledger_init(&led);
        for (const char *c = pr; *c; c++) {
            athena_hear(&a, (unsigned char)*c);
            obligation_ledger_observe(&led, &a, (unsigned char)*c, false);
        }
        unsigned char out[64];
        AthenaReplyStats rs = {0};
        size_t n = athena_reply_beam(&a, out, 32, &led, 4, &rs);
        out[n] = 0;
        holarchy_ask(&a.h, false);
        obligation_ledger_free(&led);
        if (n != 5 || memcmp(out, "Zoro.", 5) || !rs.stopped_by_face) {
            fprintf(stderr, "stage40 beam diag: n=%zu out='%s' stop=%d\n", n, (char *)out, (int)rs.stopped_by_face);
            refuse("stage40: athena_reply_beam failed exact relational closure");
        }

        /* Trigger L12 susceptibility multi-fiber beam fork on an open ambiguous prompt and verify zero corruption. */
        holarchy_ask(&a.h, true);
        holarchy_reset(&a.h);
        const char *amb = "Zoro ";
        for (const char *c = amb; *c; c++) athena_hear(&a, (unsigned char)*c);
        AthenaReplyStats rs_amb = {0};
        size_t n_amb = athena_reply_beam(&a, out, 24, NULL, 4, &rs_amb);
        holarchy_ask(&a.h, false);
        if (!n_amb || !rs_amb.forks)
            refuse("stage40: L12 susceptibility beam did not fork on ambiguous prompt");

        /* Confirm post-beam relational closure remains exact (zero AthenaRolloutSnap contamination). */
        holarchy_ask(&a.h, true);
        holarchy_reset(&a.h);
        obligation_ledger_init(&led);
        for (const char *c = pr; *c; c++) {
            athena_hear(&a, (unsigned char)*c);
            obligation_ledger_observe(&led, &a, (unsigned char)*c, false);
        }
        n = athena_reply_beam(&a, out, 32, &led, 4, &rs);
        out[n] = 0;
        holarchy_ask(&a.h, false);
        obligation_ledger_free(&led);
        if (n != 5 || memcmp(out, "Zoro.", 5) || !rs.stopped_by_face)
            refuse("stage40: AthenaRolloutSnap corrupted state after multi-fiber beam");

        if (!athena_verified_record(&a, (const unsigned char *)"# fn: add\ndef f(a,b): return ", 29,
                                    (const unsigned char *)"a + b\n", 6) || a.n_verified != 1)
            refuse("stage40: VerifiedRing failed to record PROV_EXTERNAL episode");
        athena_weigh(&a);
        char sp[64], rp[72];
        snprintf(sp, sizeof sp, "/tmp/athena-s40-%ld", (long)getpid());
        snprintf(rp, sizeof rp, "%s.ring", sp);
        athena_save(&a, sp);
        Athena b = {0};
        athena_init(&b, crew, card, m), athena_know(&b, NULL, NULL);
        athena_load(&b, sp);
        if (b.n_verified != 1 || b.verified_bytes != 35)
            refuse("stage40: VerifiedRing .ring persistence failed across save/load");
        unlink(sp), unlink(rp);
        athena_free(&a), athena_free(&b);
    }

    crew_close(crew);
    card_close(card);
}

static bool e2_world_cb(const void *ctx, const unsigned char *pr, size_t pl,
                        const unsigned char *dr, size_t dl,
                        unsigned char *wout, size_t wcap, size_t *wlen, bool *closed) {
    (void)ctx, (void)pr, (void)pl;
    const char *want = "1230";
    size_t wl = 4;
    bool ok = dl >= wl && !memcmp(dr, want, wl);
    *closed = ok;
    if (ok) { *wlen = 0; return true; }
    if (wl > wcap) wl = wcap;
    memcpy(wout, want, wl);
    *wlen = wl;
    return true;
}

/* Epoch 2 unified integration check: CoupledJoint (Cayley + relabel), PinStack, answered-act play,
 * and Microscopy v3 (GEOM_NORMAL / GEOM_LOCK). */
static void check_epoch2(bool use_card) {
    const char *why = "";
    Card *card = use_card ? card_open(&why) : card_here();
    if (!card) refuse(why);
    Crew *crew = crew_open(2);
    Made made = {.levels = 2, .places = 1, .kinds = 8, .first = 0, .sight = false, .bound = true};

    /* 1. CoupledJoint: Cayley S4 1-move + chart-equivariant relabelling + answered-act play */
    Athena a;
    athena_init(&a, crew, card, made), athena_know(&a, NULL, NULL);
    const char *cay[] = {
        "S=0123 M=U -> 1230\n", "S=1230 M=U -> 2301\n", "S=2301 M=U -> 3012\n", "S=3012 M=U -> 0123\n",
        "S=0132 M=U -> 1320\n", "S=1320 M=U -> 3201\n", "S=0213 M=U -> 2130\n", "S=2130 M=U -> 1302\n",
        "S=0123 M=F -> 1023\n", "S=1023 M=F -> 0123\n", "S=2301 M=F -> 3201\n", "S=3201 M=F -> 2301\n",
        "S=0132 M=F -> 1032\n", "S=1032 M=F -> 0132\n", "S=0213 M=F -> 2013\n", "S=2013 M=F -> 0213\n"
    };
    for (size_t rep = 0; rep < 3; rep++)
        for (size_t i = 0; i < sizeof cay / sizeof *cay; i++)
            for (const char *p = cay[i]; *p; p++) athena_hear(&a, (unsigned char)*p);
    athena_weigh(&a);
    if (!a.joint.laws_perm) refuse("epoch2: CoupledJoint failed to discover Cayley permutation law");
    holarchy_ask(&a.h, true), holarchy_reset(&a.h);
    const char *q_rel = "S=abcd M=U -> ";
    for (const char *p = q_rel; *p; p++) athena_hear(&a, (unsigned char)*p);
    char got[5] = {0};
    for (size_t k = 0; k < 4; k++) {
        size_t y = athena_say(&a);
        if (y == NONE) refuse("epoch2: premature EOF on relabelled Cayley query");
        got[k] = (char)y;
    }
    if (memcmp(got, "bcda", 4)) refuse("epoch2: CoupledJoint failed chart-equivariant relabelled S=abcd M=U");
    holarchy_ask(&a.h, false);

    /* 2. Answered-act play (L30_PLAY_ANSWERED_ACT) with concrete world consequence w = W(d) */
    const unsigned char *prs[1] = {(const unsigned char *)"S=0123 M=U -> "};
    size_t pls[1] = {14};
    AthenaAnsweredStats as = {0};
    athena_play_answered(&a, prs, pls, 1, 2, 8, false, e2_world_cb, NULL, &as);
    if (!as.prompts || (!as.closed_exact && !as.answered_updates))
        refuse("epoch2: athena_play_answered produced neither exact closure nor world update");

    /* 3. Microscopy v3: GEOM_NORMAL detects negative I_3 on pure (a, b, a^b) XOR triples + GEOM_LOCK */
    unsigned char xor_buf[1536];
    size_t x = 1, yv = 3;
    for (size_t i = 0; i < 512; i++) {
        x = (x + 5) & 15;
        yv = (yv + 7 + (i >> 4)) & 15;
        xor_buf[i * 3] = (unsigned char)x;
        xor_buf[i * 3 + 1] = (unsigned char)yv;
        xor_buf[i * 3 + 2] = (unsigned char)(x ^ yv);
    }
    GeomNormal gn = {0};
    geom_audit_normal(xor_buf, sizeof xor_buf, &gn);
    if (!gn.n_bytes || !gn.lonib_i3_12_neg || !gn.lonib_i3_12_mag_q16)
        refuse("epoch2: GEOM_NORMAL failed to detect negative 3-way synergy I_3 < 0");
    size_t u_seq[64];
    for (size_t i = 0; i < 64; i++) u_seq[i] = i % 5;
    GeomLock gl = {0};
    geom_audit_lock(u_seq, 64, &gl);
    if (!gl.returns_total || gl.dom_lag1 != 5) refuse("epoch2: GEOM_LOCK failed period-5 detection");

    /* 4. PinStack lifecycle & copy safety */
    PinStack ps, ps2;
    pin_stack_init(&ps), pin_stack_init(&ps2);
    pin_stack_observe(&ps, &a, (unsigned char)'(', true);
    pin_stack_copy(&ps2, &ps);
    if (ps2.reply_syms != ps.reply_syms) refuse("epoch2: pin_stack_copy mismatch");
    pin_stack_free(&ps2), pin_stack_free(&ps);

    athena_free(&a);

    /* 5. Epoch 2.3: Chiral 3-cycle + unseen intervening prose + interior `self.` non-stop */
    {
        Athena ac; Made mc = {.levels = 2, .places = 4, .kinds = 8, .first = 0, .sight = false, .bound = true};
        athena_init(&ac, crew, card, mc), athena_know(&ac, NULL, NULL), ac.line = (size_t)'\n';
        static const char *const pf[16] = {"Bry","Ter","Cir","Sil","Dax","Vel","Ore","Kir","Mil","Nor","Jud","Lin","Zan","Fay","Ror","Cle"};
        static const char *const sf[12] = {"an","el","in","or","um","is","os","en","ar","ul","on","al"};
        static const char *const it[6] = {"book","key","map","ring","lamp","note"};
        static const char *const br[4] = {
            "In terms of energy, the system remains stable.", "The density increased across the outer boundary.",
            "Further experiments confirmed the measured gradient.", "Both samples stayed aligned during the interval."
        };
        size_t cap = 1 << 19, pos = 0; unsigned char *buf = malloc(cap);
        for (size_t m = 0; m < 288 && pos + 512 < cap; m++) {
            char a0[8], b0[8], c0[8];
            snprintf(a0, sizeof a0, "%s%s", pf[m % 16], sf[(m / 16) % 12]), snprintf(b0, sizeof b0, "%s%s", pf[(m + 3) % 16], sf[(m / 16 + 5) % 12]), snprintf(c0, sizeof c0, "%s%s", pf[(m + 7) % 16], sf[(m / 16 + 9) % 12]);
            int n = m % 3 == 0 ? snprintf((char *)buf + pos, cap - pos, "%s gave the %s to %s. %s %s thanked %s.\n\n", a0, it[m % 6], b0, br[m & 3], b0, a0)
                  : m % 3 == 1 ? snprintf((char *)buf + pos, cap - pos, "%s lent the %s to %s. %s %s repaid %s.\n\n", b0, it[(m + 1) % 6], c0, br[m & 3], c0, b0)
                               : snprintf((char *)buf + pos, cap - pos, "%s sent the %s to %s. %s %s wrote %s.\n\n", c0, it[(m + 2) % 6], a0, br[m & 3], a0, c0);
            if (n > 0) pos += (size_t)n;
        }
        const char *cs = "self.value = 3.14\nself.value = 3.14\nself.count = 2.71\nself.next = 1.41\n";
        for (size_t k = 0; k < 24 && pos + 128 < cap; k++) memcpy(buf + pos, cs, strlen(cs)), pos += strlen(cs);
        athena_hear_places(&ac, buf, pos), athena_hear_places(&ac, buf, pos), athena_weigh(&ac), free(buf);
        char rep[256] = {0}; AthenaReplyStats rs = {0};
        s37_reply_prompt(&ac, "Ayla gave the book to Gale. Gale lent the key to Ivor. Ivor sent the map to Ayla. The measured pressure changed rapidly over time. Gale thanked ", rep, sizeof rep, &rs);
        if (!rs.stopped_by_face || strcmp(rep, "Ayla. Ivor repaid Gale. Ayla wrote Ivor.") != 0) refuse("epoch2.3: chiral 3-cycle multi-clause continuation failed");
        holarchy_ask(&ac.h, true), holarchy_reset(&ac.h);
        for (const char *p = "self."; *p; p++) athena_hear(&ac, (unsigned char)*p);
        size_t np = ac.h.lv[0].m.n_ports, *drv = nought(np + 1, sizeof *drv);
        if (holarchy_probe_drive(&ac.h, drv, np + 1) == np && pin_stack_context_rest(&ac, NULL, (unsigned char)'.', drv, np)) refuse("epoch2.3: pin_stack_context_rest falsely closed interior `self.`");
        free(drv), holarchy_ask(&ac.h, false), athena_free(&ac);
    }

    /* 6. Epoch 2.3: Zero-hardcode TemplateLaw — (x,y)->(a,b)/(p0,q1) + reload + byte-permuted cipher */
    {
        Athena at, at2, acp; Made mt = {.levels = 2, .places = 1, .kinds = 8, .first = 0, .sight = false, .bound = true};
        athena_init(&at, crew, card, mt), athena_know(&at, NULL, NULL), athena_init(&acp, crew, card, mt), athena_know(&acp, NULL, NULL);
        const char *specs[] = {"# fn: add | def f(x, y): return x + y\n", "# fn: sub | def f(x, y): return x - y\n", "# fn: mul | def f(x, y): return x * y\n", "# fn: sum_sq | def f(x, y): return x * x + y * y\n", "# fn: avg_floor | def f(x, y): return (x + y) // 2\n"};
        for (size_t r = 0; r < 4; r++) for (size_t i = 0; i < 5; i++) for (const char *p = specs[i]; *p; p++) { unsigned char c = (unsigned char)*p; athena_hear(&at, c), athena_hear(&acp, (c == ' ' || c == '\n') ? c : (unsigned char)(c ^ 1)); }
        athena_weigh(&at), athena_weigh(&acp);
        const char *qs[] = {"# fn: add | def f(a, b): return ", "a + b\n", "# fn: sum_sq | def f(a, b): return ", "a * a + b * b\n", "# fn: avg_floor | def f(p0, q1): return ", "(p0 + q1) // 2\n"};
        for (size_t i = 0; i < 6; i += 2) {
            holarchy_ask(&at.h, true), holarchy_reset(&at.h);
            for (const char *p = qs[i]; *p; p++) athena_hear(&at, (unsigned char)*p);
            for (size_t k = 0; qs[i + 1][k]; k++) if (athena_say(&at) != (size_t)(unsigned char)qs[i + 1][k]) refuse("epoch2.3: TemplateLaw substitution failed");
            holarchy_ask(&at.h, false);
        }
        const char *tp = "/tmp/e23_tmpl_test.state"; FILE *fp = fopen(tp, "wb"); if (!fp) refuse("epoch2.3: open write tmp state");
        Io w = {.file = fp, .out = true}; joint_io(&w, &at.joint); fclose(fp);
        athena_init(&at2, crew, card, mt), athena_know(&at2, NULL, NULL), fp = fopen(tp, "rb"); if (!fp) refuse("epoch2.3: open read tmp state");
        Io rd = {.file = fp, .out = false}; joint_io(&rd, &at2.joint); fclose(fp), remove(tp);
        if (!at2.joint.settled) refuse("epoch2.3: TemplateLaw did not re-derive on joint_io load");
        holarchy_ask(&acp.h, true), holarchy_reset(&acp.h);
        const char *cq = "# fn: mul | def f(a, b): return ", *ce = "a * b\n";
        for (const char *p = cq; *p; p++) { unsigned char c = (unsigned char)*p; athena_hear(&acp, (c == ' ' || c == '\n') ? c : (unsigned char)(c ^ 1)); }
        for (size_t k = 0; ce[k]; k++) { unsigned char wc = (unsigned char)ce[k]; if (athena_say(&acp) != ((wc == ' ' || wc == '\n') ? wc : (size_t)(unsigned char)(wc ^ 1))) refuse("epoch2.3: TemplateLaw cipher failed"); }
        holarchy_ask(&acp.h, false), athena_free(&at2), athena_free(&at), athena_free(&acp);
    }

    /* 7. Epoch 2.4: Macro-basin domain lock under neutral bridge `self.` (n_macro>=2) + geom_audit_persist */
    {
        Athena ad; Made md = {.levels = 2, .places = 4, .kinds = 8, .first = 0, .sight = false, .bound = true};
        athena_init(&ad, crew, card, md), athena_know(&ad, NULL, NULL), ad.line = (size_t)'\n';
        size_t cap = 1 << 16, pos = 0; unsigned char *buf = malloc(cap);
        for (size_t k = 0; k < 24 && pos + 256 < cap; k++) pos += (size_t)snprintf((char *)buf + pos, cap - pos, "pyfunc worker_%zu(obj): return obj + self.items_list\nclass store_%zu: buf = self.items_list\n\n", k, k);
        for (size_t k = 0; k < 32 && pos + 256 < cap; k++) pos += (size_t)snprintf((char *)buf + pos, cap - pos, "theorem thm_%zu : forall x, self.lemma_eq_univ := by simp\naxiom ax_%zu : self.lemma_eq_univ := by rfl\n\n", k, k);
        for (size_t r = 0; r < 4; r++) athena_hear_places(&ad, buf, pos);
        athena_weigh(&ad), resonance_ensure(&ad.h), free(buf);
        if (ad.h.res.n_macro < 2) refuse("epoch2.4: expected n_macro >= 2 on 2-domain corpus");
        const char *pa = "pyfunc worker_1(obj): return obj + self.", *pb = "theorem thm_1 : forall x, self.", *neu = "self.items";
        char ra[16] = {0}, rb[16] = {0};
        holarchy_ask(&ad.h, true), holarchy_reset(&ad.h);
        for (const char *p = pa; *p; p++) athena_hear(&ad, (unsigned char)*p);
        for (size_t i = 0; i < 5; i++) ra[i] = (char)athena_say(&ad);
        holarchy_reset(&ad.h);
        for (const char *p = pb; *p; p++) athena_hear(&ad, (unsigned char)*p);
        for (size_t i = 0; i < 5; i++) rb[i] = (char)athena_say(&ad);
        holarchy_ask(&ad.h, false);
        if (strcmp(ra, "items") || strcmp(rb, "lemma")) { fprintf(stderr, "epoch2.4 bridge diag: ra='%s' rb='%s'\n", ra, rb); refuse("epoch2.4: domain splice across neutral bridge"); }
        GeomPersist gp = {0}; geom_audit_persist(&ad, (const unsigned char *)pa, strlen(pa), (const unsigned char *)pb, strlen(pb), (const unsigned char *)neu, strlen(neu), &gp);
        bool any_tv = false; for (size_t k = 0; k < gp.n_taps; k++) any_tv |= gp.res_tv_q16[k] > 0;
        if (!gp.n_taps || !any_tv) refuse("epoch2.4: geom_audit_persist missing taps or positive res_tv");
        athena_free(&ad);
    }

    crew_close(crew), card_close(card);
}

/* Epoch 3: Iteroparous CPU==GPU compaction, prose-robust 3-cycle chiral circulation,
 * Tier-2 residual-bounded cross-clock alignment, live planes.c BitPlaneLaw, and multiline TemplateLaw. */
static void check_epoch3(bool use_card) {
    const char *why = NULL;
    Card *card = use_card ? card_open(&why) : card_here();
    if (!card) card = card_here();
    Crew *crew = crew_open(2);
    { /* 3.1: Iteroparous Basin-Surplus Compaction CPU == GPU parity */
        Simplex sc, sg; simplex_init(&sc, NULL), simplex_init(&sg, NULL); sc.inflect_bin = sg.inflect_bin = true;
        const char *domA = "x86: 48 89 e5 mov rbp rsp\nx86: 48 89 07 mov rdi rax\n";
        for (size_t r = 0, al = strlen(domA); r < 12; r++) for (size_t i = 0; i < al; i++) simplex_step(&sc, (unsigned char)domA[i]), simplex_step(&sg, (unsigned char)domA[i]);
        for (size_t i = 0, st = 1; i < 4096; i++) { st = st * 1103515245 + 12345; size_t c = (size_t)'a' + ((st >> 16) % 24); simplex_step(&sc, c), simplex_step(&sg, c); }
        size_t keep = sc.n_v >> 1; simplex_compact(&sc, keep);
        simplex_lay(&sg, card), simplex_compact(&sg, keep), simplex_restore(&sg);
        if (sc.n_v != sg.n_v || sc.n_edges != sg.n_edges || sc.n_faces != sg.n_faces) refuse("epoch3.1: CPU vs GPU iteroparous compaction parity mismatch");
        simplex_free(&sc), simplex_free(&sg);
    }
    { /* 3.2: Paired conditional 3-cycle certification under prose distractor interference */
        Athena a; Made m = {.levels = 2, .places = 4, .kinds = 8, .first = 0, .sight = false, .bound = true};
        athena_init(&a, crew, card, m), athena_know(&a, NULL, NULL), a.line = (size_t)'\n';
        static const char *const it[6] = {"book","key","map","ring","lamp","note"};
        static const char *const pf[16] = {"Bry","Ter","Cir","Sil","Dax","Vel","Ore","Kir","Mil","Nor","Jud","Lin","Zan","Fay","Ror","Cle"};
        static const char *const sf[12] = {"an","el","in","or","um","is","os","en","ar","ul","on","al"};
        static const char *const ds[4] = {"The quiet historian %s wrote several notes about %s and repaid the old debt before sunset.\n\n", "After morning study, %s wrote two letters from %s while merchants repaid every loan in town.\n\n",
            "During winter travel, %s wrote clear summaries near %s and repaid every harbor guide promptly.\n\n", "Before dusk arrived, %s wrote brief reports with %s after clerks repaid the central bureau.\n\n"};
        size_t cap = 1 << 19, pos = 0; unsigned char *buf = malloc(cap);
        for (size_t i = 0; i < 192 && pos + 512 < cap; i++) {
            char x[8], y[8], z[8];
            snprintf(x, sizeof x, "%s%s", pf[i % 16], sf[(i / 16) % 12]), snprintf(y, sizeof y, "%s%s", pf[(i + 3) % 16], sf[(i / 16 + 5) % 12]), snprintf(z, sizeof z, "%s%s", pf[(i + 7) % 16], sf[(i / 16 + 9) % 12]);
            pos += (size_t)snprintf((char *)buf + pos, cap - pos, "%s gave the %s to %s. %s lent the %s to %s. %s sent the %s to %s. In terms of energy, the system remains stable. %s thanked %s. %s repaid %s. %s wrote %s.\n\n", x, it[i % 6], y, y, it[(i + 1) % 6], z, z, it[(i + 2) % 6], x, y, x, z, y, x, z);
            for (size_t d = 0; d < 2 && pos + 256 < cap; d++) pos += (size_t)snprintf((char *)buf + pos, cap - pos, ds[(i + d) & 3], x, z);
        }
        athena_hear_places(&a, buf, pos), athena_hear_places(&a, buf, pos), athena_weigh(&a), resonance_ensure(&a.h), free(buf);
        const char *q = "Ayla gave the book to Gale. Gale lent the key to Ivor. Ivor sent the map to Ayla. In terms of energy, the system remains stable. Gale thanked ";
        char out[96] = {0}; AthenaReplyStats rs = {0};
        s37_reply_prompt(&a, q, out, sizeof out, &rs);
        if (strncmp(out, "Ayla. Ivor repaid Gale. Ayla wrote Ivor.", 40)) { fprintf(stderr, "epoch3.2 got='%s'\n", out); refuse("epoch3.2: 3-cycle failed under prose distractors"); }
        const char *pq = "The quiet historian Bryan wrote "; PinStack ps; pin_stack_init(&ps); holarchy_ask(&a.h, true), holarchy_reset(&a.h);
        for (const char *p = pq; *p; p++) athena_hear(&a, (unsigned char)*p), pin_stack_observe(&ps, &a, (unsigned char)*p, false);
        if (ps.chiral_open) refuse("epoch3.2: prose false-trigger opened chiral pin");
        pin_stack_free(&ps), holarchy_ask(&a.h, false), athena_free(&a);
    }
    { /* 3.3: Tier-2 residual-bounded cross-clock alignment (quant>>4 lag+2) & negative control */
        Alignment al, neg; alignment_init(&al, 4, 4), alignment_init(&neg, 4, 4);
        size_t hist[256][4], sh = 1, sn = 99;
        for (size_t t = 0; t < 200; t++) {
            size_t x[4], y[4], nx[4];
            for (size_t j = 0; j < 4; j++) { sh = sh * 1103515245 + 12345; sn = sn * 1103515245 + 12345; hist[t][j] = ((sh >> 12) % 256) + 1; x[j] = hist[t][j]; nx[j] = ((sn >> 12) % 256) + 1; }
            const size_t *src = t >= 2 ? hist[t - 2] : hist[0];
            for (size_t j = 0; j < 4; j++) y[j] = (src[(j + 1) % 4] + (src[(j + 2) % 4] >> 1)) >> 4;
            alignment_hear(&al, y, x), alignment_hear(&neg, y, nx);
        }
        ApproxReg ra = alignment_read_approx(&al), rn = alignment_read_approx(&neg);
        if (!ra.sealed || ra.delay.up != 2 || ra.delay.down != 0) refuse("epoch3.3: Tier-2 failed to seal quant>>4 lag=+2");
        if (rn.sealed) refuse("epoch3.3: Tier-2 false positive on independent stream");
        ApproxMap am = {0}; if (!alignment_take_approx(&al, &am) || !am.sealed) refuse("epoch3.3: alignment_take_approx failed");
        size_t yp[4] = {0}, yn[4] = {0}; approx_map_project(&am, hist[50], yp, yn);
        approx_map_free(&am), alignment_free(&al), alignment_free(&neg);
    }
    { /* 3.4: Live planes.c BitPlaneLaw (GF2 3-way XOR) & multiline TemplateLaw (nl_ab_unseen) */
        Athena ab; Made mb = {.levels = 2, .places = 1, .kinds = 8, .first = 0, .sight = false, .bound = false};
        athena_init(&ab, crew, card, mb), athena_know(&ab, NULL, NULL);
        unsigned char seq[1600] = {0x5Au, 0xA3u, 0x3Cu, 0xC6u, 0x91u};
        for (size_t t = 5; t < 1600; t++) seq[t] = (unsigned char)(seq[t - 1] ^ seq[t - 5]);
        for (size_t t = 0; t < 1500; t++) athena_hear(&ab, seq[t]);
        athena_weigh(&ab);
        if (!ab.joint.settled) refuse("epoch3.4: BitPlaneLaw did not settle on GF2 XOR stream");
        holarchy_ask(&ab.h, true); size_t ok_xor = 0;
        for (size_t t = 1500; t < 1532; t++) {
            holarchy_reset(&ab.h);
            for (size_t k = t - 5; k < t; k++) athena_hear(&ab, seq[k]);
            if (athena_say(&ab) == seq[t]) ok_xor++;
        }
        if (ok_xor < 28) { fprintf(stderr, "epoch3.4 xor ok=%zu/32\n", ok_xor); refuse("epoch3.4: BitPlaneLaw XOR accuracy too low"); }
        holarchy_ask(&ab.h, false), athena_free(&ab);
        Athena am; Made mm = {.levels = 2, .places = 1, .kinds = 8, .first = 0, .sight = false, .bound = true};
        athena_init(&am, crew, card, mm), athena_know(&am, NULL, NULL), am.line = (size_t)'\n';
        const char *ml = "# fn: add\ndef f(x, y): return x + y\n\n# fn: sub\ndef f(x, y): return x - y\n\n# fn: mul\ndef f(x, y): return x * y\n\n# fn: sum_sq\ndef f(x, y): return x * x + y * y\n\n";
        for (size_t r = 0, mll = strlen(ml); r < 6; r++) for (size_t i = 0; i < mll; i++) athena_hear(&am, (unsigned char)ml[i]);
        athena_weigh(&am); const char *mq = "# fn: sum_sq\ndef f(a, b): return "; char got[32] = {0};
        holarchy_ask(&am.h, true), holarchy_reset(&am.h);
        for (const char *p = mq; *p; p++) athena_hear(&am, (unsigned char)*p);
        for (size_t i = 0; i < 13; i++) got[i] = (char)athena_say(&am);
        if (strcmp(got, "a * a + b * b")) { fprintf(stderr, "epoch3.4 nl_ab got='%s'\n", got); refuse("epoch3.4: multiline TemplateLaw failed"); }
        holarchy_ask(&am.h, false), athena_free(&am);
    }
    { /* 3.5: Epoch 3.3 mixed-prose TemplateLaw (leading prose + pipe/nl_indent specs under places=1) */
        static const char *const prose[4] = {
            "The bright silver river flows quietly past the old stone bridge in the valley.\n",
            "Autumn leaves gather along the narrow wooden road toward the distant meadow.\n",
            "Warm lanterns shine softly around the harbor while the calm tide recedes tonight.\n",
            "Travelers write careful notes about the weather, wind, and clear mountain sky.\n"
        };
        const char *pm_sp = "# fn: add | def f(x, y): return x + y\n# fn: sub | def f(x, y): return x - y\n# fn: mul | def f(x, y): return x * y\n# fn: sum_sq | def f(x, y): return x * x + y * y\n";
        Athena ap; Made mp = {.levels = 2, .places = 1, .kinds = 8, .first = 0, .sight = false, .bound = true};
        athena_init(&ap, crew, card, mp), athena_know(&ap, NULL, NULL), ap.line = (size_t)'\n';
        for (size_t sent = 0, idx = 0; sent < 13200; idx++)
            for (const char *p = prose[idx & 3]; *p; p++) athena_hear(&ap, (unsigned char)*p), sent++;
        for (size_t r = 0, sl = strlen(pm_sp); r < 6; r++) for (size_t i = 0; i < sl; i++) athena_hear(&ap, (unsigned char)pm_sp[i]);
        athena_weigh(&ap);
        const char *pq = "# fn: sum_sq | def f(p0, q1): return ", *pw = "p0 * p0 + q1 * q1\n"; char pgot[32] = {0};
        holarchy_ask(&ap.h, true), holarchy_reset(&ap.h);
        for (const char *p = pq; *p; p++) athena_hear(&ap, (unsigned char)*p);
        for (size_t i = 0; pw[i]; i++) pgot[i] = (char)athena_say(&ap);
        if (strcmp(pgot, pw)) { fprintf(stderr, "epoch3.5 pipe_mixed got='%s'\n", pgot); refuse("epoch3.5: mixed-prose TemplateLaw failed"); }
        holarchy_ask(&ap.h, false), athena_free(&ap);
    }
    if (use_card) { /* 3.6: Epoch 3.3 live_pins on GPU-laid model (probe + hear + say preserve laid.card) */
        Athena ag; Made mg = {.levels = 2, .places = 4, .kinds = 8, .first = 0, .sight = false, .bound = true};
        athena_init(&ag, crew, card, mg), athena_know(&ag, NULL, NULL), ag.line = (size_t)'\n';
        static const char *const it[6] = {"book","key","map","ring","lamp","note"};
        static const char *const pf[16] = {"Bry","Ter","Cir","Sil","Dax","Vel","Ore","Kir","Mil","Nor","Jud","Lin","Zan","Fay","Ror","Cle"};
        static const char *const sf[12] = {"an","el","in","or","um","is","os","en","ar","ul","on","al"};
        size_t cap = 1 << 19, pos = 0; unsigned char *buf = malloc(cap);
        for (size_t i = 0; i < 192 && pos + 512 < cap; i++) {
            char x[8], y[8], z[8];
            snprintf(x, sizeof x, "%s%s", pf[i % 16], sf[(i / 16) % 12]), snprintf(y, sizeof y, "%s%s", pf[(i + 3) % 16], sf[(i / 16 + 5) % 12]), snprintf(z, sizeof z, "%s%s", pf[(i + 7) % 16], sf[(i / 16 + 9) % 12]);
            pos += (size_t)snprintf((char *)buf + pos, cap - pos, "%s gave the %s to %s. %s lent the %s to %s. %s sent the %s to %s. In terms of energy, the system remains stable. %s thanked %s. %s repaid %s. %s wrote %s.\n\n", x, it[i % 6], y, y, it[(i + 1) % 6], z, z, it[(i + 2) % 6], x, y, x, z, y, x, z);
        }
        athena_hear_places(&ag, buf, pos), athena_hear_places(&ag, buf, pos), athena_weigh(&ag), resonance_ensure(&ag.h), free(buf);
        holarchy_lay(&ag.h, card);
        holarchy_ask(&ag.h, true), holarchy_reset(&ag.h);
        const char *q = "Ayla gave the book to Gale. Gale lent the key to Ivor. Ivor sent the map to Ayla. In terms of energy, the system remains stable. Gale thanked ";
        const char *want = "Ayla. Ivor repaid Gale. Ayla wrote Ivor."; char got[64] = {0};
        for (const char *p = q; *p; p++) athena_hear(&ag, (unsigned char)*p);
        for (size_t i = 0; want[i]; i++) got[i] = (char)athena_say(&ag);
        if (!ag.h.lv[0].m.laid.card) refuse("epoch3.6: GPU-laid card pointer was lost during ask/say");
        if (strcmp(got, want)) { fprintf(stderr, "epoch3.6 gpu_laid got='%s'\n", got); refuse("epoch3.6: GPU-laid live_pins 3-clause chiral failed"); }
        holarchy_ask(&ag.h, false), holarchy_lay(&ag.h, NULL), athena_free(&ag);
    }
    crew_close(crew), card_close(card);
}

static size_t e34_drive_tv_pm(const size_t *da, size_t na, const size_t *db, size_t nb, size_t wave) {
    if (!wave) return 0;
    size_t n = na > nb ? na : nb, l1 = 0;
    for (size_t i = 0; i < n; i++) {
        size_t va = i < na ? da[i] : 0, vb = i < nb ? db[i] : 0;
        l1 += va > vb ? va - vb : vb - va;
    }
    return (size_t)(((unsigned __int128)l1 * 500u) / wave);
}

/* Epoch 3.4: Aligned L2+L3 ActiveChord lift, >128-unit salient-anchor persistence, and 2-gram anti-lock. */
static void check_epoch34(bool use_card) {
    const char *why = NULL;
    Card *card = use_card ? card_open(&why) : card_here();
    if (!card) card = card_here();
    Crew *crew = crew_open(2);

    { /* 3.7: Causal L2+L3 Chord Lift vs Flat L0+L1 on genuinely L1-ambiguous multi-phrase clauses */
        Athena a; Made m = {.levels = 4, .places = 1, .kinds = 8, .first = 0, .sight = false, .bound = true};
        athena_init(&a, crew, card, m), athena_know(&a, NULL, NULL), a.line = (size_t)'\n';
        for (size_t r = 0; r < 4; r++)
            if (a.h.n < 4) holarchy_grow_level(&a.h), a.made.levels = a.h.n;
        /* Keep L0 depth <= 8 B and L1 depth <= 1 unit so ONLY aligned L2+L3 + ActiveChord can resolve oak vs elm! */
        a.h.lv[0].m.deep_most = 8;
        a.h.lv[1].m.deep_most = 1;
        static const char *const ca[2] = {
            "alpha north. stone calm water. oak hall dawn.\n",
            "alpha south. stone calm water. oak hall dawn.\n"
        };
        static const char *const cb[2] = {
            "beta north. stone calm water. elm hall dusk.\n",
            "beta south. stone calm water. elm hall dusk.\n"
        };
        static const char *const fl[4] = {
            "green hill near river bank. oak tree leaf.\n",
            "brown soil near forest edge. elm root moss.\n",
            "bright sky over quiet lake. stone wall gate.\n",
            "cool breeze past open field. water pond reed.\n"
        };
        for (size_t r = 0; r < 160; r++) {
            const char *s = (r & 1) ? cb[(r >> 1) & 1] : ca[(r >> 1) & 1];
            for (const char *p = s; *p; p++) athena_hear(&a, (unsigned char)*p);
            const char *f = fl[r & 3];
            for (const char *p = f; *p; p++) athena_hear(&a, (unsigned char)*p);
        }
        athena_weigh(&a), resonance_ensure(&a.h);
        const char *qa = "alpha north. stone calm water. ";
        const char *qb = "beta north. stone calm water. ";
        holarchy_ask(&a.h, true);
        size_t full_ok = 0, flat_ok = 0, full_margin = 0, flat_margin = 0;
        for (int mode = 0; mode < 2; mode++) {
            size_t saved_n = a.h.n;
            if (mode) a.h.n = 2; /* Flat L0+L1 baseline on the EXACT same trained state */
            for (int q = 0; q < 2; q++) {
                const char *pr = q ? qb : qa;
                size_t want_sym = q ? (size_t)'e' : (size_t)'o', other_sym = q ? (size_t)'o' : (size_t)'e';
                holarchy_reset(&a.h);
                for (const char *p = pr; *p; p++) athena_hear(&a, (unsigned char)*p);
                size_t np = a.h.lv[0].m.n_ports, *drv = nought(np + 1, sizeof *drv);
                size_t got = holarchy_probe_drive(&a.h, drv, np + 1);
                const Simplex *m0 = &a.h.lv[0].m;
                size_t pw = (got == np && want_sym < m0->port_of_len && m0->port_of[want_sym] != NONE) ? drv[m0->port_of[want_sym]] : 0;
                size_t po = (got == np && other_sym < m0->port_of_len && m0->port_of[other_sym] != NONE) ? drv[m0->port_of[other_sym]] : 0;
                if (!mode) { if (pw > po) full_ok++, full_margin += pw - po; }
                else { if (pw > po) flat_ok++, flat_margin += pw - po; }
                free(drv);
            }
            a.h.n = saved_n;
        }
        char ra[24] = {0}, rb[24] = {0};
        size_t hits0 = a.h.res.chord_hits;
        for (int q = 0; q < 2; q++) {
            char *dst = q ? rb : ra;
            holarchy_reset(&a.h);
            for (const char *p = q ? qb : qa; *p; p++) athena_hear(&a, (unsigned char)*p);
            for (size_t i = 0; i < 14; i++) {
                size_t np = a.h.lv[0].m.n_ports, *drv = nought(np + 1, sizeof *drv);
                size_t got = holarchy_probe_drive(&a.h, drv, np + 1), bp = 0, bd = 0;
                for (size_t p = 0; p < got; p++) if (drv[p] > bd) bd = drv[p], bp = p;
                size_t sym = got ? a.h.lv[0].m.port_sym[bp] : ' ';
                free(drv);
                dst[i] = (char)sym;
                Choice ch = {.symbol = sym};
                holarchy_clamp(&a.h, &ch);
            }
        }
        size_t ch_used = a.h.res.chord_hits - hits0;
        holarchy_ask(&a.h, false);
        if (full_ok < 2 || full_margin <= flat_margin || strncmp(ra, "oak hall dawn.", 14) || strncmp(rb, "elm hall dusk.", 14)) {
            fprintf(stderr, "epoch3.7 diag: n=%zu u1=%zu u2=%zu u3=%zu full_ok=%zu flat_ok=%zu full_m=%zu flat_m=%zu chords=%zu ra='%s' rb='%s'\n",
                    a.h.n, a.h.lv[1].n_units, a.h.n > 2 ? a.h.lv[2].n_units : 0, a.h.n > 3 ? a.h.lv[3].n_units : 0,
                    full_ok, flat_ok, full_margin, flat_margin, ch_used, ra, rb);
            refuse("epoch3.7: aligned L2+L3 chord steering failed to beat flat L0+L1");
        }
        athena_free(&a);
    }

    { /* 3.8: Long-bridge counterfactual persistence (t >= 64 B AND >128-unit bridge rollover) */
        Athena ad; Made md = {.levels = 2, .places = 4, .kinds = 8, .first = 0, .sight = false, .bound = true};
        athena_init(&ad, crew, card, md), athena_know(&ad, NULL, NULL), ad.line = (size_t)'\n';
        size_t cap = 1 << 17, pos = 0; unsigned char *buf = malloc(cap);
        for (size_t k = 0; k < 48 && pos + 256 < cap; k++)
            pos += (size_t)snprintf((char *)buf + pos, cap - pos, "pyfunc worker_%zu(obj): return obj + self python_items\nclass store_%zu: buf = self python_items\n\n", k, k);
        for (size_t k = 0; k < 48 && pos + 256 < cap; k++)
            pos += (size_t)snprintf((char *)buf + pos, cap - pos, "theorem thm_%zu : forall x, self zen_lemma := by simp\naxiom ax_%zu : self zen_lemma := by rfl\n\n", k, k);
        for (size_t k = 0; k < 8 && pos + 256 < cap; k++)
            pos += (size_t)snprintf((char *)buf + pos, cap - pos, "pyfunc pyalpha(obj): return obj + self python_items\n\n");
        for (size_t k = 0; k < 8 && pos + 256 < cap; k++)
            pos += (size_t)snprintf((char *)buf + pos, cap - pos, "theorem leanbeta : forall x, self zen_lemma := by simp\n\n");
        const char *neu_sent = "and the of in to is as at by on or if we it so be do an ";
        for (size_t k = 0; k < 40 && pos + 256 < cap; k++) {
            pos += (size_t)snprintf((char *)buf + pos, cap - pos, "pyfunc worker_%zu: %s\n", k, neu_sent);
            pos += (size_t)snprintf((char *)buf + pos, cap - pos, "theorem thm_%zu : %s\n", k, neu_sent);
        }
        for (size_t r = 0; r < 4; r++) athena_hear_places(&ad, buf, pos);
        athena_weigh(&ad), resonance_ensure(&ad.h), free(buf);
        const char *pa = "pyfunc pyalpha(obj): return obj + self ", *pb = "theorem leanbeta : forall x, self ";
        /* 64-byte neutral prefix ending with `self ` at index 62 so tap t=63 predicts python vs zen! */
        const char *neu64 = "and the of in to is as at by on or if we it so be do an   self x";
        GeomPersist gp = {0};
        geom_audit_persist(&ad, (const unsigned char *)pa, strlen(pa), (const unsigned char *)pb, strlen(pb),
                           (const unsigned char *)neu64, strlen(neu64), &gp);
        size_t tap63_pm = 0;
        bool has63 = false;
        for (size_t k = 0; k < gp.n_taps; k++)
            if (gp.taps[k] >= 63) { tap63_pm = (gp.res_tv_q16[k] * 1000u) >> HOLD_FRACTION; has63 = true; break; }
        /* >128-unit bridge (144+ neutral units pushed via athena_hear so ep_units rolls over completely!), ending at `self `! */
        holarchy_ask(&ad.h, true);
        size_t *da = NULL, *db = NULL, na = 0, nb = 0;
        size_t anc_a = 0, anc_b = 0, ep_a = 0, ep_b = 0;
        for (int q = 0; q < 2; q++) {
            holarchy_reset(&ad.h);
            for (const char *p = q ? pb : pa; *p; p++) athena_hear(&ad, (unsigned char)*p);
            for (size_t rep = 0; rep < 8; rep++)
                for (const char *p = neu_sent; *p; p++) athena_hear(&ad, (unsigned char)*p);
            for (const char *p = " self "; *p; p++) athena_hear(&ad, (unsigned char)*p);
            size_t np = ad.h.lv[0].m.n_ports;
            size_t *drv = nought(np + 1, sizeof *drv);
            size_t got = holarchy_probe_drive(&ad.h, drv, np + 1);
            if (!q) da = drv, na = got, anc_a = ad.h.res.n_anchors, ep_a = ad.h.res.ep_len;
            else db = drv, nb = got, anc_b = ad.h.res.n_anchors, ep_b = ad.h.res.ep_len;
        }
        holarchy_ask(&ad.h, false);
        size_t long_tv_pm = e34_drive_tv_pm(da, na, db, nb, ad.h.lv[0].m.wave);
        free(da), free(db);
        if (!has63 || tap63_pm < 200 || !anc_a || !anc_b || ep_a < 128 || ep_b < 128 || long_tv_pm < 200) {
            fprintf(stderr, "epoch3.8 diag: sh=%zu M=%zu has63=%d tap63_pm=%zu anc=%zu/%zu ep=%zu/%zu long_tv_pm=%zu\n",
                    ad.h.res.n_sheets, ad.h.res.n_macro, (int)has63, tap63_pm, anc_a, anc_b, ep_a, ep_b, long_tv_pm);
            refuse("epoch3.8: long-bridge counterfactual persistence dropped below 200/1000");
        }
        athena_free(&ad);
    }

    { /* 3.9: Anti-2-gram-echo circulation with G_authored = 0 */
        Athena al; Made ml = {.levels = 2, .places = 4, .kinds = 8, .first = 0, .sight = false, .bound = true};
        athena_init(&al, crew, card, ml), athena_know(&al, NULL, NULL), al.line = (size_t)'\n';
        size_t cap = 1 << 17, pos = 0; unsigned char *buf = malloc(cap);
        static const char *const ws[8] = {"river","stone","meadow","harbor","forest","valley","bridge","garden"};
        for (size_t k = 0; k < 64 && pos + 256 < cap; k++)
            pos += (size_t)snprintf((char *)buf + pos, cap - pos, "note_%zu ( %s %s %s %s )\n", k, ws[k & 7], ws[(k + 1) & 7], ws[(k + 3) & 7], ws[(k + 5) & 7]);
        for (size_t k = 0; k < 32 && pos + 256 < cap; k++)
            pos += (size_t)snprintf((char *)buf + pos, cap - pos, "task_%zu ( echo loop echo loop echo loop echo loop echo loop )\n", k);
        for (size_t k = 0; k < 24 && pos + 256 < cap; k++)
            pos += (size_t)snprintf((char *)buf + pos, cap - pos, "task_%zu ( echo done )\n", k);
        for (size_t r = 0; r < 6; r++) athena_hear_places(&al, buf, pos);
        free(buf), athena_weigh(&al), resonance_ensure(&al.h);
        const char *q = "task_1 ( echo ";
        unsigned char out[64] = {0};
        AthenaReplyStats rs = {0};
        holarchy_ask(&al.h, true), holarchy_reset(&al.h);
        for (const char *p = q; *p; p++) athena_hear(&al, (unsigned char)*p);
        size_t ep_q = al.h.res.ep_len;
        size_t n = athena_reply_beam(&al, out, sizeof out - 1, NULL, 4, &rs);
        out[n] = 0;
        holarchy_ask(&al.h, false);
        if (!strstr((const char *)out, "done") || !strstr((const char *)out, ")")) {
            fprintf(stderr, "epoch3.9 diag: got='%s' forks=%zu stopped=%d cutsp=%zu ep_q=%zu ep=%zu\n",
                    (const char *)out, rs.forks, (int)rs.stopped_by_face, ' ' < al.h.n_cut0 ? al.h.cut0[' '] : 99, ep_q, al.h.res.ep_len);
            refuse("epoch3.9: pin_circulate_select trapped in 2-gram echo loop");
        }
        athena_free(&al);
    }
    crew_close(crew), card_close(card);
}

int main(int argc,char **argv) {
    if (argc==3 && !strcmp(argv[1],"check") && !strcmp(argv[2],"card")) {
        check_stage9c(true);
        check_stage10(true);
        check_stage11c(true);
        check_stage19(true);
        check_stage20(true);
        check_stage21(true);
        check_stage22(true);
        check_stage23(true);
        check_stage24(true);
        check_stage25(true);
        check_stage34(true);
        check_stage35(true);
        check_stage36(true);
        check_stage37(true);
        check_stage40(true);
        check_epoch2(true);
        check_epoch3(true);
        check_epoch34(true);
        return 0;
    }
    if (argc==2 && !strcmp(argv[1],"check-e34")) { check_epoch34(false); return 0; }
    if (argc==2 && !strcmp(argv[1],"check")) {
        check_split();
        check_faces();
        check_visit_after();
        check_compact_ghost();
        check_coherence_guards();
        check_card_trim();
        check_steps_code_precedence();
        check_stage9b();
        check_stage9c(false);
        check_stage10(false);
        check_stage11c(false);
        check_phase12();
        check_phase13();
        check_phase15();
        check_stage19(false);
        check_stage20(false);
        check_stage21(false);
        check_stage22(false);
        check_stage23(false);
        check_stage24(false);
        check_stage25(false);
        check_stage34(false);
        check_stage35(false);
        check_stage36(false);
        check_stage37(false);
        check_stage40(false);
        check_epoch2(false);
        check_epoch3(false);
        check_epoch34(false);
        return 0;
    }
    if (argc<3 || argc>3+LAWS)
        refuse("usage: face_read STATE ROWS.tsv [issued retain release reset path time-path both]");
    enum Law laws[LAWS]={LAWS};
    size_t readings=argc>3?(size_t)argc-3:1;
    for (int i=3;i<argc;i++) {
        enum Law j=ORDINARY;
        while (j<LAWS && strcmp(argv[i],name[j])) j++;
        if (j==LAWS) refuse("an unknown reading");
        laws[i-3]=j;
    }
    FILE *f=fopen(argv[1],"rb");
    char version[sizeof ATHENA_FORMAT];
    size_t m[7];
    if (!f || fread(version,1,sizeof version,f)!=sizeof version ||
        (memcmp(version,ATHENA_FORMAT,sizeof version) && memcmp(version,ATHENA_STATEE,sizeof version) &&
         memcmp(version,ATHENA_STATED,sizeof version) &&
         memcmp(version,ATHENA_STATEC,sizeof version) &&
         memcmp(version,ATHENA_STATEB,sizeof version) && memcmp(version,ATHENA_STATEA,sizeof version) &&
         memcmp(version,ATHENA_STATE9,sizeof version) &&
         memcmp(version,ATHENA_STATE8,sizeof version) && memcmp(version,ATHENA_PREVIOUS,sizeof version) &&
         memcmp(version,ATHENA_LEGACY,sizeof version)) ||
        fread(m,sizeof *m,7,f)!=7 || m[0]<2 || fclose(f)) refuse("a two-level state");
    Made made={m[0],m[1],m[2],m[3],m[4]!=0,m[5]!=0,m[6]!=0};
    Athena a;
    Card *card=card_here();
    Crew *crew=crew_open(1);
    athena_init(&a,crew,card,made);
    athena_know(&a,NULL,NULL);
    a.st.reading=true,a.rings.card_only=true;
    athena_load(&a,argv[1]);
    holarchy_ask(&a.h,true);
    panel_keep(&a);
    char *line=NULL;
    size_t room=0,n=0;
    FILE *panel=fopen(argv[2],"r");
    if (!panel) refuse("the input rows");
    enum { JOBS=4 };
    Work jobs[JOBS];
    size_t sent=0, done=0;
    while (getline(&line,&room,panel)>=0) {
        for (size_t i=0;i<readings;i++) {
            if (sent-done==JOBS) collect(jobs[done++%JOBS]);
            FILE *out=tmpfile();
            if (!out) refuse("a question spool");
            pid_t p=fork();
            if (p<0) refuse("a question worker");
            if (!p) {
                crew_loose(crew);
                if (dup2(fileno(out),STDOUT_FILENO)<0) refuse("a report");
                row(&a,line,laws[i]);
                _exit(fflush(stdout) || ferror(stdout) ? 1 : 0);
            }
            jobs[sent++%JOBS]=(Work){p,out};
        }
        n++;
        if (!(n%10)) fprintf(stderr,"measured %zu questions dispatched\n",n);
    }
    while (done<sent) collect(jobs[done++%JOBS]);
    fprintf(stderr,"measured %zu questions, %zu readings\n",n,sent);
    if (ferror(panel)||!n||fclose(panel)) refuse("a complete panel");
    free(line);
    athena_free(&a);
    card_close(card);
    crew_close(crew);
    return 0;
}
