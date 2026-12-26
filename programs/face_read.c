/* A saved two-level learner, with either a prescribed continuation
 * (all readings on the same prefix) or independent free writings.
 * No new durable state. Every question starts from the same snapshot. */
#define _POSIX_C_SOURCE 200809L
#include "panel.h"
#include "athena/fiber_pool.h"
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

static void check_bridge(void) {
    /* Verify age-0 FaceBridge: idempotency under repeated simplex_drives(),
     * post-pool guard_closed() precedence, and exact reset isolation. */
    Holarchy h;
    holarchy_init(&h, 2);
    size_t cut[256] = {0};
    for (size_t i = 'a'; i <= 'z'; i++) cut[i] = CUT_WORD;
    cut[(unsigned char)' '] = CUT_SEP;
    cut[(unsigned char)'.'] = CUT_SEP;
    h.cut0 = cut, h.n_cut0 = 256;
    h.voiced = true;
    h.lv[0].m.resolved = true;
    h.lv[0].m.deep_most = 8;
    h.lv[1].m.deep_most = 8;
    const char *corpus =
        "the red cat sat on the mat. the blue dog ran on the hill. "
        "the red cat ran to the hill. the blue dog sat on the mat. ";
    for (size_t rep = 0; rep < 12; rep++)
        for (const char *c = corpus; *c; c++) holarchy_hear(&h, (unsigned char)*c);
    holarchy_ask(&h, true);
    /* Reset isolation: same prompt after two different histories gives identical replies */
    unsigned char out1[64], out2[64];
    const char *p1 = "the red ";
    const char *noise = "blue dog ran on the ";
    holarchy_reset(&h);
    for (const char *c = p1; *c; c++) holarchy_hear(&h, (unsigned char)*c);
    /* Check bridge_prepare opens at word start and simplex_drives is idempotent */
    bridge_prepare(&h);
    if (!h.bridge.open) refuse("bridge failed to open at word boundary");
    Simplex *m = &h.lv[0].m;
    simplex_flow(m);
    size_t d1[256], d2[256];
    m->bridge = bridge_apply, m->bridge_self = &h;
    simplex_drives(m, d1);
    simplex_drives(m, d2);
    if (memcmp(d1, d2, m->n_ports * sizeof *d1)) refuse("bridge_apply not idempotent");
    /* Check post-pool guard_closed() precedence: forbidding 'c' forces drive['c'] == 1 */
    size_t forbid[256];
    size_t one = (size_t)1 << (SPAN_PLACES >> 1 >> 1);
    for (size_t i = 0; i < 256; i++) forbid[i] = one;
    forbid[(unsigned char)'c'] = 0;
    m->forbid = forbid, m->n_forbid = 256;
    simplex_drives(m, d2);
    size_t pc = m->port_of[(unsigned char)'c'];
    if (pc != NONE && m->flow[pc] && d2[pc] != 1) refuse("bridge overrode guard_closed");
    m->forbid = NULL, m->n_forbid = 0;
    m->bridge = NULL, m->bridge_self = NULL;
    bridge_reset(&h.bridge);
    size_t rem0 = m->remainder, np0 = m->n_places;
    size_t rem1 = h.lv[1].m.remainder, np1 = h.lv[1].m.n_places;
    for (size_t i = 0; i < sizeof out1; i++) out1[i] = (unsigned char)holarchy_say(&h);

    holarchy_reset(&h);
    for (const char *c = noise; *c; c++) holarchy_hear(&h, (unsigned char)*c);
    for (size_t i = 0; i < 16; i++) (void)holarchy_say(&h);
    holarchy_reset(&h);
    m->remainder = rem0, m->n_places = np0;
    h.lv[1].m.remainder = rem1, h.lv[1].m.n_places = np1;
    for (const char *c = p1; *c; c++) holarchy_hear(&h, (unsigned char)*c);
    for (size_t i = 0; i < sizeof out2; i++) out2[i] = (unsigned char)holarchy_say(&h);
    if (memcmp(out1, out2, sizeof out1)) refuse("bridge leaked across holarchy_reset");
    h.cut0 = NULL, h.n_cut0 = 0;
    holarchy_free(&h);
}

static void check_causal(void) {
    /* Verify Level-2 CausalFaces:
     * 1. O(M) AdmissionGate exact right-censoring invariance (p == q leaves deficits & theta identical).
     * 2. Directed role-exchange on unseen entities (Vexa/Zorb swapped).
     * 3. Zero-shot Tier-2 head-op transfer (met -> greeted trained only on spoke to -> greeted).
     * 4. Immediate reunion discharge (resolved face never double-fires in the same clause).
     * 5. Deterministic causal_io save/load round-trip equality. */
    CausalGate g = {0};
    size_t one = (size_t)1 << HOLD_FRACTION;
    causal_gate_observe(&g, one >> 3, (one * 7) >> 3, one, false);
    CausalGate before = g;
    for (size_t i = 0; i < 64; i++) causal_gate_observe(&g, one >> 2, one >> 2, one, true);
    if (memcmp(g.deficit, before.deficit, sizeof g.deficit) ||
        causal_gate_theta(&g) != causal_gate_theta(&before))
        refuse("causal gate violated right-censoring invariance");

    Holarchy h;
    holarchy_init(&h, 2);
    Registers r;
    holarchy_registers_init(&r, &h);
    r.kinds = 256, r.any = true, r.space = ' ';
    bool sep[256] = {0}, rest[256] = {0};
    size_t said[256] = {0};
    sep[' '] = sep['.'] = sep[','] = sep['\n'] = sep['('] = sep[')'] = true;
    rest['.'] = rest['\n'] = true;
    said['('] = 1, said[')'] = 2;
    r.sep = sep, r.rest = rest, r.said = said;

    CausalFaces cf;
    causal_init(&cf, &h, &r);
    cf.enabled = true;
    char buf[256];
    /* Zipf-like training mix: 64 distinct entity pairs + varied filler clauses so
     * function glue ('the','to') has c*256>=N, verbs ('gave','thanked','spoke','greeted')
     * have c^3>=N & c*256<N, and entity names stay carriers (c*256<N). */
    for (size_t i = 0; i < 64; i++) {
        snprintf(buf, sizeof buf, "A%zu gave the book to B%zu. B%zu thanked A%zu.\n\n", i, i, i, i);
        for (const char *c = buf; *c; c++) causal_feed(&cf, (unsigned char)*c, true);
        snprintf(buf, sizeof buf, "The C%zu spoke to the D%zu. The D%zu greeted the C%zu.\n\n", i, i, i, i);
        for (const char *c = buf; *c; c++) causal_feed(&cf, (unsigned char)*c, true);
        snprintf(buf, sizeof buf, "def fn%zu(p%zu, q%zu):\n    return p%zu\n\n", i, i, i, i);
        for (const char *c = buf; *c; c++) causal_feed(&cf, (unsigned char)*c, true);
        snprintf(buf, sizeof buf, "if chk%zu(u%zu, v%zu):\n    pass\n\n", i, i, i);
        for (const char *c = buf; *c; c++) causal_feed(&cf, (unsigned char)*c, true);
        for (size_t f = 0; f < 32; f++) {
            snprintf(buf, sizeof buf, "The X%zu_%zu went to the Y%zu_%zu with Z%zu_%zu in the park.\n\n", i, f, i, f, i, f);
            for (const char *c = buf; *c; c++) causal_feed(&cf, (unsigned char)*c, true);
        }
    }
    /* One-shot singleton noise using recurring ops to verify causal_compact() evicts cold laws & lex */
    snprintf(buf, sizeof buf, "SoloA0 gave the park to SoloB0. SoloB0 spoke SoloA0.\n\n");
    for (const char *c = buf; *c; c++) causal_feed(&cf, (unsigned char)*c, true);
    size_t laws_before = cf.n_laws, lex_before = cf.n_lex;
    causal_compact(&cf);
    if (cf.n_laws >= laws_before || cf.n_lex >= lex_before)
        refuse("causal_compact failed to evict singleton laws or lex");
    /* Multi-argument clause-head conditioned binding on unseen identifiers */
    const unsigned char *sp = NULL;
    size_t slen = 0, conf = 0;
    causal_reset(&cf);
    for (const char *c = "def area(width, height):\n    return "; *c; c++) causal_feed(&cf, (unsigned char)*c, false);
    if (causal_query_here(&cf, &conf, &sp, &slen) == NONE || conf <= (one >> 1) || slen != 5 || memcmp(sp, "width", 5))
        refuse("causal failed multi-arg clause-head binding after compact");
    /* Role-exchange on brand-new unseen entities Vexa & Zorb */
    causal_reset(&cf);
    for (const char *c = "Vexa gave the orb to Zorb. Zorb thanked "; *c; c++) causal_feed(&cf, (unsigned char)*c, false);
    if (causal_query_here(&cf, &conf, &sp, &slen) == NONE || conf <= (one >> 1) || slen != 4 || memcmp(sp, "Vexa", 4))
        refuse("causal failed forward unseen-entity binding");
    causal_reset(&cf);
    for (const char *c = "Zorb gave the orb to Vexa. Vexa thanked "; *c; c++) causal_feed(&cf, (unsigned char)*c, false);
    if (causal_query_here(&cf, &conf, &sp, &slen) == NONE || conf <= (one >> 1) || slen != 4 || memcmp(sp, "Zorb", 4))
        refuse("causal failed role-swapped unseen-entity binding");
    /* Zero-shot Tier-3 transfer (unseen opening verb 'met') with exact query-span deferral:
     *  - 'greeted' was trained with 'the' -> abstains at 'greeted ', fires 'Orin' after 'greeted the ',
     *    followed by immediate reunion discharge once 'Orin' arrives. */
    causal_reset(&cf);
    for (const char *c = "Orin met Lyra. Lyra greeted "; *c; c++) causal_feed(&cf, (unsigned char)*c, false);
    if (causal_query_here(&cf, &conf, &sp, &slen) != NONE && conf > (one >> 1))
        refuse("causal prematurely skipped determiner on zero-shot transfer");
    for (const char *c = "the "; *c; c++) causal_feed(&cf, (unsigned char)*c, false);
    if (causal_query_here(&cf, &conf, &sp, &slen) == NONE || conf <= (one >> 1) || slen != 4 || memcmp(sp, "Orin", 4))
        refuse("causal failed zero-shot full-span transfer after 'the'");
    for (const char *c = "Orin "; *c; c++) causal_feed(&cf, (unsigned char)*c, false);
    if (causal_query_here(&cf, &conf, &sp, &slen) != NONE)
        refuse("causal failed immediate reunion discharge");
    /* 6. Pre-observation candidate pricing, exact mass conservation (sum == one),
     *    and exact learner-writer reconciliation on unseen novelty ("Nemo "). */
    causal_reset(&cf);
    for (const char *c = "Vexa gave the orb to Zorb. Zorb thanked "; *c; c++) causal_feed(&cf, (unsigned char)*c, false);
    size_t nc = cf.places[cf.here].n_regs;
    size_t rel[64] = {0}, pre[64] = {0}, mix[64] = {0}, best_d = NONE, conf_d = 0;
    if (!causal_dist_here(&cf, &best_d, &conf_d, rel, pre, mix, 64))
        refuse("causal_dist_here did not vote");
    size_t sum_r = 0, sum_q = 0, sum_m = 0;
    for (size_t i = 0; i <= nc; i++) {
        if (!rel[i] || !pre[i]) refuse("causal zero-mass outcome");
        sum_r += rel[i], sum_q += pre[i], sum_m += mix[i];
    }
    if (sum_r != one || sum_q != one || sum_m != one)
        refuse("causal candidate masses do not sum to one");
    if (best_d == NONE || conf_d != mix[best_d] || causal_query_here(&cf, &conf, &sp, &slen) != best_d || conf != conf_d)
        refuse("causal learner and writer probabilities diverged");
    CausalGate expected = cf.gate;
    causal_gate_observe(&expected, rel[nc], pre[nc], one, false);
    for (const char *c = "Nemo "; *c; c++) causal_feed(&cf, (unsigned char)*c, true);
    if (memcmp(cf.gate.deficit, expected.deficit, sizeof expected.deficit) || cf.gate.episodes != expected.episodes)
        refuse("causal gate did not price unseen novelty before interning");

    /* 7. Partition retirement across all allocated lanes + explicit right-censoring invariance,
     *    tested both uninterrupted and across save/load round-trip. */
    size_t laws_part = cf.n_laws;
    cf.here = 0;
    causal_reset(&cf);
    for (const char *c = "Vexa gave the orb to Zorb. Zorb thank"; *c; c++) causal_feed(&cf, (unsigned char)*c, false);
    cf.here = 1;
    for (const char *c = "Orin gave the orb to Lyra. Lyra thank"; *c; c++) causal_feed(&cf, (unsigned char)*c, false);
    if (!cf.places[0].word_len || !cf.places[0].n_open || !cf.places[1].word_len || !cf.places[1].n_open)
        refuse("partition fixture missing unfinished state");
    FILE *ptmp = tmpfile();
    if (!ptmp) refuse("partition tmpfile");
    causal_io(&(Io){ptmp, true}, &cf);
    rewind(ptmp);
    CausalFaces cf_reloaded;
    causal_init(&cf_reloaded, NULL, &r);
    causal_io(&(Io){ptmp, false}, &cf_reloaded);
    fclose(ptmp);

    size_t cens_before = cf.gate.censored;
    CausalGate gate_before = cf.gate;
    holarchy_partition(&h, 2);
    if (cf.n_laws != laws_part) refuse("causal_partition lost learned laws");
    if (cf.gate.censored != cens_before + 2) refuse("causal_partition missed censored exposures");
    if (memcmp(cf.gate.deficit, gate_before.deficit, sizeof gate_before.deficit))
        refuse("causal_partition violated right-censoring invariance");
    for (size_t k = 0; k < cf.n_places; k++) {
        if (cf.places[k].word_len || cf.places[k].n_regs || cf.places[k].n_clause || cf.places[k].n_open)
            refuse("causal_partition left stale lane state");
    }
    cf.here = 0;
    for (const char *c = "ed Zorb thanked "; *c; c++) causal_feed(&cf, (unsigned char)*c, false);
    if (causal_query_here(&cf, &conf, &sp, &slen) != NONE)
        refuse("causal answered old open role after partition");
    /* Same retirement check on reloaded copy */
    causal_partition(&cf_reloaded, true);
    if (cf_reloaded.gate.censored != cens_before + 2 || cf_reloaded.places[0].n_open || cf_reloaded.places[1].word_len)
        refuse("reloaded causal_partition failed");
    causal_free(&cf_reloaded);

    /* 8. ReturnQuotient pairing-exchange intervention: identical marginal delays (dt=1, dt=3)
     *    and identical marginal destinations (role_a vs role_b), pairing exchanged. */
    for (size_t mode = 0; mode < 2; mode++) {
        CausalFaces cfp;
        causal_init(&cfp, NULL, &r);
        cfp.enabled = true;
        for (size_t i = 0; i < 120; i++) {
            const char *fast_dst = mode == 0 ? "FA" : "FB", *slow_dst = mode == 0 ? "SB" : "SA";
            snprintf(buf, sizeof buf, "FA%zu gave orb to FB%zu. FB%zu echoed %s%zu.\n\n", i, i, i, fast_dst, i);
            for (const char *c = buf; *c; c++) causal_feed(&cfp, (unsigned char)*c, true);
            snprintf(buf, sizeof buf, "SA%zu gave orb to SB%zu. X%zu went Y%zu. U%zu went V%zu. SB%zu echoed %s%zu.\n\n",
                     i, i, i, i, i, i, i, slow_dst, i);
            for (const char *c = buf; *c; c++) causal_feed(&cfp, (unsigned char)*c, true);
        }
        causal_reset(&cfp);
        for (const char *c = "Vexa gave orb to Zorb. Zorb echoed "; *c; c++) causal_feed(&cfp, (unsigned char)*c, false);
        const char *want_fast = mode == 0 ? "Vexa" : "Zorb", *want_slow = mode == 0 ? "Zorb" : "Vexa";
        if (causal_query_here(&cfp, &conf, &sp, &slen) == NONE || slen != 4 || memcmp(sp, want_fast, 4))
            refuse("pairing-exchange fast delay predicted wrong destination");
        causal_reset(&cfp);
        for (const char *c = "Vexa gave orb to Zorb. Pq went Rs. Tu went Vw. Zorb echoed "; *c; c++)
            causal_feed(&cfp, (unsigned char)*c, false);
        if (causal_query_here(&cfp, &conf, &sp, &slen) == NONE || slen != 4 || memcmp(sp, want_slow, 4))
            refuse("pairing-exchange slow delay predicted wrong destination");
        causal_free(&cfp);
    }

    /* 9. Learned post-return boundary closure (CF_END_REST / CF_END_SPACE / CF_END_MARK)
     *    and multi-arg chained return on unseen identifiers + causa2 round-trip. */
    {
        Holarchy hb;
        holarchy_init(&hb, 2);
        hb.lv[0].m.resolved = true;
        Registers rb;
        holarchy_registers_init(&rb, &hb);
        rb.kinds = 256, rb.any = true, rb.space = ' ';
        rb.sep = sep, rb.rest = rest, rb.said = said;
        CausalFaces cfb;
        causal_init(&cfb, &hb, &rb);
        cfb.enabled = true;
        /* Teach lv[0] separator flows so ' ', '.', '\n' are all live ports with ' ' dominant */
        const char *seed =
            "the fox met the cat. the cat greeted the fox. "
            "def f(x):\n    return x\n"
            "def g(x, y):\n    return x + y\n"
            "Vexa is here and Zorb is there and price is high and width is wide and height is tall.\n";
        for (size_t rep = 0; rep < 8; rep++)
            for (const char *c = seed; *c; c++) simplex_learn(&hb.lv[0].m, (unsigned char)*c);
        for (size_t i = 0; i < 64; i++) {
            snprintf(buf, sizeof buf, "A%zu gave the book to B%zu. B%zu thanked A%zu.\n\n", i, i, i, i);
            for (const char *c = buf; *c; c++) causal_feed(&cfb, (unsigned char)*c, true);
            snprintf(buf, sizeof buf, "def fn%zu(p%zu):\n    return p%zu\n\n", i, i, i);
            for (const char *c = buf; *c; c++) causal_feed(&cfb, (unsigned char)*c, true);
            snprintf(buf, sizeof buf, "def sum%zu(u%zu, v%zu):\n    return u%zu + v%zu\n\n", i, i, i, i, i);
            for (const char *c = buf; *c; c++) causal_feed(&cfb, (unsigned char)*c, true);
            for (size_t f = 0; f < 16; f++) {
                snprintf(buf, sizeof buf, "The X%zu_%zu went to the Y%zu_%zu with Z%zu_%zu.\n\n", i, f, i, f, i, f);
                for (const char *c = buf; *c; c++) causal_feed(&cfb, (unsigned char)*c, true);
            }
        }
        /* Helper: feed prompt into cfb + lv[0], drive causal_says through the returned word + closing boundary */
        Knower ck = holarchy_causal(&cfb);
        size_t tilt[256], st = 0;
        hb.saying = true;
        /* Case A: prose clause closure -> '.' beats ' ' */
        causal_reset(&cfb);
        simplex_reset_wave(&hb.lv[0].m);
        const char *pa = "Vexa gave the book to Zorb. Zorb thanked ";
        for (const char *c = pa; *c; c++) causal_feed(&cfb, (unsigned char)*c, false), simplex_follow(&hb.lv[0].m, (unsigned char)*c);
        const char *wa = "Vexa";
        for (size_t k = 0; wa[k]; k++) {
            if (!ck.says(ck.self, tilt, 256, &st) || !tilt[(unsigned char)wa[k]]) refuse("causal_says missed prose return letter");
            causal_feed(&cfb, (unsigned char)wa[k], false), simplex_follow(&hb.lv[0].m, (unsigned char)wa[k]);
        }
        if (!ck.says(ck.self, tilt, 256, &st)) refuse("causal_says missed prose end closure");
        size_t sum_end = 0;
        for (size_t k = 0; k < 256; k++) sum_end += tilt[k];
        if (sum_end != cfb.places[cfb.here].remaining) refuse("causal_says end closure did not conserve remaining mass");
        if (tilt[(unsigned char)'.'] <= tilt[(unsigned char)' ']) refuse("causal_says failed to prefer clause rest '.' over space");
        /* Case B: 1-arg code return -> '\n' beats ' ' */
        causal_reset(&cfb);
        simplex_reset_wave(&hb.lv[0].m);
        const char *pb = "def total_cost(price):\n    return ";
        for (const char *c = pb; *c; c++) causal_feed(&cfb, (unsigned char)*c, false), simplex_follow(&hb.lv[0].m, (unsigned char)*c);
        const char *wb = "price";
        for (size_t k = 0; wb[k]; k++) {
            if (!ck.says(ck.self, tilt, 256, &st) || !tilt[(unsigned char)wb[k]]) refuse("causal_says missed 1-arg code return letter");
            causal_feed(&cfb, (unsigned char)wb[k], false), simplex_follow(&hb.lv[0].m, (unsigned char)wb[k]);
        }
        if (!ck.says(ck.self, tilt, 256, &st) || tilt[(unsigned char)'\n'] <= tilt[(unsigned char)' '])
            refuse("causal_says failed to close 1-arg return with newline");
        /* Case C: 2-arg code return -> arg0 ('width') prefers ' ', then chains into arg1 ('height') and closes with '\n' */
        causal_reset(&cfb);
        simplex_reset_wave(&hb.lv[0].m);
        const char *pc = "def area(width, height):\n    return ";
        for (const char *c = pc; *c; c++) causal_feed(&cfb, (unsigned char)*c, false), simplex_follow(&hb.lv[0].m, (unsigned char)*c);
        const char *wc1 = "width";
        for (size_t k = 0; wc1[k]; k++) {
            if (!ck.says(ck.self, tilt, 256, &st) || !tilt[(unsigned char)wc1[k]]) refuse("causal_says missed 2-arg first return letter");
            causal_feed(&cfb, (unsigned char)wc1[k], false), simplex_follow(&hb.lv[0].m, (unsigned char)wc1[k]);
        }
        if (!ck.says(ck.self, tilt, 256, &st) || tilt[(unsigned char)' '] <= tilt[(unsigned char)'\n'])
            refuse("causal_says closed 2-arg first parameter prematurely instead of space");
        for (const char *c = " + "; *c; c++) causal_feed(&cfb, (unsigned char)*c, false), simplex_follow(&hb.lv[0].m, (unsigned char)*c);
        const char *wc2 = "height";
        for (size_t k = 0; wc2[k]; k++) {
            if (!ck.says(ck.self, tilt, 256, &st) || !tilt[(unsigned char)wc2[k]]) refuse("causal_says failed chained 2-arg second return");
            causal_feed(&cfb, (unsigned char)wc2[k], false), simplex_follow(&hb.lv[0].m, (unsigned char)wc2[k]);
        }
        if (!ck.says(ck.self, tilt, 256, &st) || tilt[(unsigned char)'\n'] <= tilt[(unsigned char)' '])
            refuse("causal_says failed to close chained 2-arg second return with newline");
        hb.saying = false;
        /* Verify causa3 round-trip preserves end_counts & exit_counts identically */
        FILE *ctmp = tmpfile();
        if (!ctmp) refuse("causa3 tmpfile");
        causal_io(&(Io){ctmp, true}, &cfb);
        rewind(ctmp);
        CausalFaces cfb2;
        causal_init(&cfb2, &hb, &rb);
        causal_io(&(Io){ctmp, false}, &cfb2);
        fclose(ctmp);
        if (cfb2.n_laws != cfb.n_laws || memcmp(cfb2.laws, cfb.laws, cfb.n_laws * sizeof *cfb.laws))
            refuse("causa3 round-trip lost law counts");
        causal_free(&cfb2);
        causal_free(&cfb);
        rb.sep = NULL, rb.rest = NULL, rb.said = NULL;
        holarchy_registers_free(&rb);
        holarchy_free(&hb);
    }

    /* 10. Stage 9.A: learned boundary-prefix equivalence (mixed code + dialogue, unseen post-LF name,
     *     false-join Zara/ara & capital-T controls), unary opening-incidence swap separation across
     *     matched opposite conventions, post-rest exit witness, competing-risk survival telemetry,
     *     and causa3 persistence round-trip. */
    {
        bool sep_min[256] = {0}, rest_min[256] = {0};
        size_t said_min[256] = {0};
        sep_min[' '] = sep_min['.'] = true;
        rest_min['.'] = true;
        for (size_t world = 0; world < 2; world++) {
            Holarchy hw;
            holarchy_init(&hw, 2);
            hw.lv[0].m.resolved = true;
            Registers rw;
            holarchy_registers_init(&rw, &hw);
            rw.kinds = 256, rw.any = true, rw.space = ' ';
            rw.sep = sep_min, rw.rest = rest_min, rw.said = said_min;
            CausalFaces cfw;
            causal_init(&cfw, &hw, &rw);
            cfw.enabled = true;
            const char *seedw =
                "Eva gave the book to Liam. Liam thanked Eva.\n"
                "Bryn gave the book to Tera. Tera thanked Bryn.\n"
                "Ciro gave the book to Sila. Sila thanked Ciro.\n"
                "def add(x, y):\n    val = x + y\n    return val\n";
            for (size_t rep = 0; rep < 6; rep++)
                for (const char *c = seedw; *c; c++) simplex_learn(&hw.lv[0].m, (unsigned char)*c);
            const char *names[] = {"Ada", "Ben", "Cora", "Dan", "Eva", "Finn", "Gwen", "Hugo",
                                   "Iris", "Jack", "Kira", "Leo", "Mina", "Noah", "Olga", "Paul",
                                   "Quinn", "Rosa", "Sam", "Tara", "Uma", "Vera", "Will", "Yuki",
                                   "Zoe", "Omar", "Lina", "Owen", "Nora", "Milo", "Ruby", "Otto"};
            for (size_t i = 0; i < 64; i++) {
                const char *a = names[i % 32], *b = names[(i + 1) % 32];
                const char *c1 = names[(i + 2) % 32], *d1 = names[(i + 3) % 32];
                /* Recurring carrier pool + filler so names appear both mid-line and post-LF while c*256 < N */
                snprintf(buf, sizeof buf, "%s gave the book to %s. %s thanked %s.\n", a, b, b, a);
                for (const char *c = buf; *c; c++) causal_feed(&cfw, (unsigned char)*c, true);
                snprintf(buf, sizeof buf, "%s gave the book to %s. %s thanked %s.\n", c1, d1, c1, world ? d1 : c1);
                for (const char *c = buf; *c; c++) causal_feed(&cfw, (unsigned char)*c, true);
                for (size_t f = 0; f < 10; f++) {
                    snprintf(buf, sizeof buf, "In hall M%zu_%zu met N%zu_%zu by P%zu_%zu near Q%zu_%zu.\n",
                             i, f, i, f, i, f, i, f);
                    for (const char *c = buf; *c; c++) causal_feed(&cfw, (unsigned char)*c, true);
                }
                if (i % 8 == 0) {
                    /* Mixed code newlines + false-join controls (Zara/ara and capital-T English words) */
                    const char *mix =
                        "def f(x):\n    y = x\n    return y\n"
                        "The cat sat. he saw it.\nThis box opened. his hand moved.\n"
                        "That door shut. hat fell.\nThere stood rain. here came wind.\n"
                        "Zara gave the book to ara. ara thanked Zara.\n"
                        "ara gave the book to Zara. Zara thanked ara.\n";
                    for (const char *c = mix; *c; c++) causal_feed(&cfw, (unsigned char)*c, true);
                }
            }
            /* Verify '\n' certified despite mixed code, while 'Z' and 'T' are NOT falsely certified */
            if (!causal_is_boundary_prefix(&cfw, '\n'))
                refuse("stage 9a failed to certify newline boundary prefix under mixed code");
            if (causal_is_boundary_prefix(&cfw, 'T'))
                refuse("stage 9a falsely certified capital T as boundary prefix");
            if (causal_is_boundary_prefix(&cfw, 'Z'))
                refuse("stage 9a falsely certified Z as boundary prefix");
            /* Verify unseen post-LF name resolves without '\n' contamination */
            causal_reset(&cfw);
            for (const char *c = "Eva gave the book to Liam. Liam thanked Eva.\nVexa gave the book to Zorb. Zorb thanked "; *c; c++)
                causal_feed(&cfw, (unsigned char)*c, false);
            if (causal_query_here(&cfw, &conf, &sp, &slen) == NONE || slen != 4 || memcmp(sp, "Vexa", 4))
                refuse("stage 9a failed unseen post-LF boundary projection");
            /* Verify swapped two-pair opening incidence learns opposite conventions */
            causal_reset(&cfw);
            for (const char *c = "Bryn gave the book to Tera. Ciro gave the book to Sila. Bryn thanked "; *c; c++)
                causal_feed(&cfw, (unsigned char)*c, false);
            const char *want = world ? "Tera" : "Bryn";
            if (causal_query_here(&cfw, &conf, &sp, &slen) == NONE || conf <= (one >> 1) || slen != 4 || memcmp(sp, want, 4))
                refuse("stage 9a failed opening-incidence reversed-actor convention");
            /* Verify post-rest exit witness channels mass cleanly onto '\n' (killing glued letters) */
            if (world == 1) {
                Knower kw = holarchy_causal(&cfw);
                size_t tiltw[256], stw = 0;
                hw.saying = true;
                causal_reset(&cfw);
                simplex_reset_wave(&hw.lv[0].m);
                const char *pq = "Bryn gave the book to Tera. Ciro gave the book to Sila. Tera thanked ";
                for (const char *c = pq; *c; c++) causal_feed(&cfw, (unsigned char)*c, false), simplex_follow(&hw.lv[0].m, (unsigned char)*c);
                const char *wb = "Bryn";
                for (size_t k = 0; wb[k]; k++) {
                    if (!kw.says(kw.self, tiltw, 256, &stw) || !tiltw[(unsigned char)wb[k]])
                        refuse("stage 9a missed emitted return letter");
                    causal_feed(&cfw, (unsigned char)wb[k], false), simplex_follow(&hw.lv[0].m, (unsigned char)wb[k]);
                }
                if (!kw.says(kw.self, tiltw, 256, &stw) || tiltw[(unsigned char)'.'] <= tiltw[(unsigned char)' '])
                    refuse("stage 9a missed closing rest period");
                causal_feed(&cfw, (unsigned char)'.', false), simplex_follow(&hw.lv[0].m, (unsigned char)'.');
                if (!cfw.places[cfw.here].exit_armed) refuse("stage 9a failed to arm post-rest exit witness");
                if (!kw.says(kw.self, tiltw, 256, &stw)) refuse("stage 9a post-rest exit failed to speak");
                size_t sum_ex = 0;
                for (size_t k = 0; k < 256; k++) sum_ex += tiltw[k];
                if (sum_ex != cfw.places[cfw.here].remaining) refuse("stage 9a post-rest exit violated mass conservation");
                if (tiltw[(unsigned char)'\n'] <= tiltw[(unsigned char)'b'])
                    refuse("stage 9a post-rest exit failed to beat glued letter with newline");
                causal_feed(&cfw, (unsigned char)'\n', false), simplex_follow(&hw.lv[0].m, (unsigned char)'\n');
                if (cfw.places[cfw.here].exit_armed) refuse("stage 9a exit_armed did not clear after exit symbol");
                hw.saying = false;
                /* Verify competing-risk survival telemetry recorded returns and causa3 round-trips exactly */
                size_t tot_ret = 0;
                for (size_t b = 0; b < CF_DELAY_BINS; b++) tot_ret += cfw.surv_returned[b];
                if (!tot_ret) refuse("stage 9a competing-risk survival telemetry missed returns");
                FILE *wt = tmpfile();
                if (!wt) refuse("stage 9a tmpfile");
                causal_io(&(Io){wt, true}, &cfw);
                rewind(wt);
                CausalFaces cfw2;
                causal_init(&cfw2, &hw, &rw);
                causal_io(&(Io){wt, false}, &cfw2);
                fclose(wt);
                if (memcmp(cfw2.lead_hit, cfw.lead_hit, sizeof cfw.lead_hit) ||
                    memcmp(cfw2.surv_returned, cfw.surv_returned, sizeof cfw.surv_returned) ||
                    cfw2.n_laws != cfw.n_laws || memcmp(cfw2.laws, cfw.laws, cfw.n_laws * sizeof *cfw.laws))
                    refuse("stage 9a causa3 round-trip mismatch");
                causal_free(&cfw2);
            }
            causal_free(&cfw);
            rw.sep = NULL, rw.rest = NULL, rw.said = NULL;
            holarchy_registers_free(&rw);
            holarchy_free(&hw);
        }
    }

    /* Save/load round-trip equality */
    FILE *tmp = tmpfile();
    if (!tmp) refuse("causal tmpfile");
    causal_io(&(Io){tmp, true}, &cf);
    rewind(tmp);
    CausalFaces cf2;
    causal_init(&cf2, &h, &r);
    causal_io(&(Io){tmp, false}, &cf2);
    fclose(tmp);
    if (cf2.n_laws != cf.n_laws || cf2.n_frames != cf.n_frames || causal_gate_theta(&cf2.gate) != causal_gate_theta(&cf.gate))
        refuse("causal_io round-trip mismatch");
    causal_reset(&cf2);
    for (const char *c = "Vexa gave the orb to Zorb. Zorb thanked "; *c; c++) causal_feed(&cf2, (unsigned char)*c, false);
    if (causal_query_here(&cf2, &conf, &sp, &slen) == NONE || slen != 4 || memcmp(sp, "Vexa", 4))
        refuse("causal_io loaded query mismatch");
    causal_free(&cf2);
    causal_free(&cf);
    r.sep = NULL, r.rest = NULL, r.said = NULL;
    holarchy_registers_free(&r);
    holarchy_free(&h);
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
    /* Verify bridge ESS <= admitted mass. */
    bridge_prepare(&h);
    if (h.bridge.open && h.bridge.upper.n && h.bridge.upper.limb[0] > (size_t)h.bridge.admitted)
        refuse("bridge upper K exceeded admitted mass");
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

    /* 3. CausalFaces witness-indexed commuting arbitration: permuting p->open[] must preserve
     *    p_rel, q_pre, mix, best_reg, conf identically. */
    {
        bool sep[256] = {0}, rest[256] = {0};
        size_t said[256] = {0};
        sep[' '] = sep['.'] = sep['\n'] = true;
        rest['.'] = rest['\n'] = true;
        Registers r = {0};
        r.kinds = 256, r.any = true, r.space = ' ';
        r.sep = sep, r.rest = rest, r.said = said;
        CausalFaces cf;
        causal_init(&cf, NULL, &r);
        cf.enabled = true;
        char buf[256];
        for (size_t i = 0; i < 40; i++) {
            snprintf(buf, sizeof buf, "A%zu gave the book to B%zu. B%zu thanked A%zu.\n\n", i, i, i, i);
            for (const char *c = buf; *c; c++) causal_feed(&cf, (unsigned char)*c, true);
            for (size_t f = 0; f < 10; f++) {
                snprintf(buf, sizeof buf, "The X%zu_%zu met Y%zu_%zu with Z%zu_%zu.\n\n", i, f, i, f, i, f);
                for (const char *c = buf; *c; c++) causal_feed(&cf, (unsigned char)*c, true);
            }
        }
        causal_reset(&cf);
        for (const char *c = "Bryn gave the book to Tera. Ciro gave the book to Sila. Tera thanked "; *c; c++)
            causal_feed(&cf, (unsigned char)*c, false);
        CausalPlace *p = cf.places + cf.here;
        if (p->n_open < 4) refuse("stage 9b permutation fixture missing open faces");
        size_t rel0[32] = {0}, pre0[32] = {0}, mix0[32] = {0}, best0 = NONE, conf0 = 0;
        if (!causal_dist_here(&cf, &best0, &conf0, rel0, pre0, mix0, 32) || best0 == NONE)
            refuse("stage 9b permutation baseline failed to vote");
        /* Reverse p->open[] and rotate p->open[] — every distribution entry must be bit-identical */
        CausalFace saved_open[CF_MAX_OPEN];
        size_t n_op = p->n_open;
        memcpy(saved_open, p->open, n_op * sizeof *saved_open);
        for (size_t rot = 0; rot < n_op; rot++) {
            for (size_t i = 0; i < n_op; i++)
                p->open[i] = saved_open[(n_op - 1 - i + rot) % n_op];
            size_t rel1[32] = {0}, pre1[32] = {0}, mix1[32] = {0}, best1 = NONE, conf1 = 0;
            if (!causal_dist_here(&cf, &best1, &conf1, rel1, pre1, mix1, 32))
                refuse("stage 9b permuted open faces failed to vote");
            if (best1 != best0 || conf1 != conf0 ||
                memcmp(rel1, rel0, sizeof rel0) || memcmp(pre1, pre0, sizeof pre0) || memcmp(mix1, mix0, sizeof mix0))
                refuse("stage 9b arbitration was not invariant to open-face enumeration order");
        }
        memcpy(p->open, saved_open, n_op * sizeof *saved_open);
        causal_free(&cf);
    }

    /* 4. CausalCube 3-way binary contrast primitive: even-parity XOR vs odd-parity XNOR
     *    share identical 2x2 pairwise margins but disjoint joint support. */
    {
        CausalCube even = {0}, odd = {0};
        for (size_t rep = 0; rep < 5; rep++) {
            causal_cube_observe(&even, false, false, false);
            causal_cube_observe(&even, false, true, true);
            causal_cube_observe(&even, true, false, true);
            causal_cube_observe(&even, true, true, false);
            causal_cube_observe(&odd, false, false, true);
            causal_cube_observe(&odd, false, true, false);
            causal_cube_observe(&odd, true, false, false);
            causal_cube_observe(&odd, true, true, true);
        }
        if (memcmp(even.m_xy, odd.m_xy, sizeof even.m_xy) ||
            memcmp(even.m_xz, odd.m_xz, sizeof even.m_xz) ||
            memcmp(even.m_yz, odd.m_yz, sizeof even.m_yz))
            refuse("stage 9b cube fixture margins did not match");
        size_t ce[CF_CUBE_CELLS] = {0}, co[CF_CUBE_CELLS] = {0};
        if (!causal_cube_cells(&even, ce) || !causal_cube_cells(&odd, co))
            refuse("stage 9b cube failed exact cell reconstruction");
        if (ce[0] != 5 || ce[1] != 0 || co[0] != 0 || co[1] != 5)
            refuse("stage 9b cube reconstructed wrong parity cells");
        size_t me = 0, mo = 0;
        causal_cube_parity_range(&even, &me, &mo);
        if (me != 5 || mo != 0) refuse("stage 9b cube wrong even parity bounds");
        causal_cube_parity_range(&odd, &me, &mo);
        if (me != 0 || mo != 5) refuse("stage 9b cube wrong odd parity bounds");
        if (causal_cube_factorizable(&even) || causal_cube_factorizable(&odd))
            refuse("stage 9b cube falsely marked pure parity as pairwise-factorizable");
        size_t one = (size_t)1 << HOLD_FRACTION;
        if (causal_cube_predict_z(&even, false, false, one) != 0 ||
            causal_cube_predict_z(&odd, false, false, one) != one ||
            causal_cube_predict_z(&even, true, false, one) != one ||
            causal_cube_predict_z(&odd, true, false, one) != 0)
            refuse("stage 9b cube failed to separate opposite three-way parities");
        /* Uniform product cube must certify as pairwise-factorizable */
        CausalCube prod = {0};
        for (size_t x = 0; x < 2; x++)
            for (size_t y = 0; y < 2; y++)
                for (size_t z = 0; z < 2; z++)
                    causal_cube_observe(&prod, x != 0, y != 0, z != 0);
        if (!causal_cube_factorizable(&prod))
            refuse("stage 9b cube rejected uniform factorizable table");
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

static void s10_say_str(Athena *a, char *out, size_t n) {
    size_t k = 0;
    for (; k < n; k++) {
        size_t y = holarchy_say(&a->h);
        if (y == NONE) break;
        out[k] = (char)y;
    }
    out[k] = 0;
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

        /* 10.A.2: CausalCube join-closed support check across all 255 non-empty 0/1 subsets. */
        {
            size_t accepted = 0, closed = 0;
            for (size_t bits = 1; bits < 256; bits++) {
                CausalCube c = {0};
                for (size_t i = 0; i < 8; i++)
                    if (bits & ((size_t)1 << i))
                        causal_cube_observe(&c, (i >> 2) != 0, ((i >> 1) & 1) != 0, (i & 1) != 0);
                bool join = true;
                for (size_t i = 0; i < 8; i++) {
                    size_t x = i >> 2, y = (i >> 1) & 1, z = i & 1;
                    bool imp = c.m_xy[x][y] && c.m_xz[x][z] && c.m_yz[y][z];
                    if (imp != ((bits & ((size_t)1 << i)) != 0)) join = false;
                }
                bool fac = causal_cube_factorizable(&c);
                if (fac != join || causal_cube_support_closed(&c) != join)
                    refuse("stage 10a CausalCube join-closed mismatch");
                if (bits == (1U | (1U << 3) | (1U << 5)) && fac)
                    refuse("stage 10a CausalCube accepted non-join-closed 000,011,101");
                accepted += fac, closed += join;
            }
            if (accepted != 165 || closed != 165)
                refuse("stage 10a CausalCube join-closed census count wrong");
        }

        /* 10.A.3: Opening survival ledger conservation & literal-before-projection precedence. */
        {
            Registers r = {0};
            bool sep[256] = {0}, rest[256] = {0};
            r.sep = sep, r.rest = rest, r.kinds = 256, r.any = true, r.space = ' ';
            sep[' '] = true, sep['.'] = rest['.'] = true;
            CausalFaces cf;
            causal_init(&cf, NULL, &r);
            for (size_t i = 0; i < 1024; i++)
                for (const char *z = "item "; *z; z++) causal_feed(&cf, (unsigned char)*z, true);
            for (const char *z = "Zara ara ida eno kai .Zida .Zeno .Zkai . "; *z; z++)
                causal_feed(&cf, (unsigned char)*z, true);
            const CausalPlace *p = cf.places;
            if (!causal_is_boundary_prefix(&cf, 'Z'))
                refuse("stage 10a boundary prefix Z not learned");
            size_t lit_id = NONE;
            for (size_t i = 0; i < p->n_regs; i++)
                if (p->rlen[i] == 4 && !memcmp(p->rbytes + p->roff[i], "Zara", 4)) lit_id = i;
            if (lit_id == NONE) refuse("stage 10a literal Zara missing");
            for (const char *q = "Zara "; *q; q++) causal_feed(&cf, (unsigned char)*q, false);
            if (!p->n_clause || p->clause[0].reg_id != lit_id)
                refuse("stage 10a literal Zara was overwritten by projected ara");
            /* Verify exact opening survival conservation across unique open_ids. */
            size_t live_oids[CF_MAX_OPEN], n_live = 0;
            for (size_t i = 0; i < p->n_open; i++) {
                const CausalFace *f = p->open + i;
                if (!f->live || f->discharged) continue;
                bool dup = false;
                for (size_t k = 0; k < n_live; k++) if (live_oids[k] == f->open_id) { dup = true; break; }
                if (!dup && n_live < CF_MAX_OPEN) live_oids[n_live++] = f->open_id;
            }
            size_t closed_sum = 0;
            for (size_t b = 0; b < CF_DELAY_BINS; b++)
                closed_sum += cf.surv_returned[b] + cf.surv_displaced[b] + cf.surv_censored[b] + cf.surv_superseded[b];
            if (cf.surv_opened != n_live + closed_sum)
                refuse("stage 10a opening survival ledger violated conservation");
            causal_free(&cf);
        }

        /* 10.B: Autonomous joint continuation (FIFO vs LIFO, OFF ablation, actor swap, causa4 mid-roundtrip). */
        {
            static const char *tr[] = {
                "Emma","Liam","Finn","Olivia","Sara","Noah","Omar","Grace",
                "Lily","Ella","Ivan","Ivy","Rita","Ruby","Dan","Nora",
                "Nina","Lucy","Carl","Rosa","Eva","Iris","Hugh","Mia",
                "Ada","Clara","Theo","Lena","Leo","Maya","Owen","Zoe",
                "Max","Sam","Jack","Ben","Hugo","Paul","Felix","Victor",
                "Anna","Mark","Luka","Mina","Otto","Vera","Ezra","Lina",
                "Nils","Oona","Rolf","Sina","Timo","Ursa","Wren","Yara"
            };
            static const char *objs[] = {"book","key","map","cup","hat","pen"};
            static const char *ovbs[] = {"gave","handed","lent","sent","showed"};
            static const char *an[] = {"dog","fox","mole","wolf","duck","yak","frog","cow","bear","owl","crow","lamb"};
            static const char *rl[] = {"duke","duchess","monk","painter","sailor","miller","tailor","pilot","nurse","judge"};
            static const char *ct[] = {"Rome","Berlin","Warsaw","Madrid","Vienna","Lisbon","Kyiv","Dublin"};
            size_t cap = 1 << 18;
            char *buf = nought(cap, 1);
            for (size_t lifo = 0; lifo < 2; lifo++) {
                size_t len = 0;
                for (size_t i = 0; i < 180; i++) {
                    const char *na = tr[(i * 4 + 0) % 56], *nb = tr[(i * 4 + 1) % 56];
                    const char *nc = tr[(i * 4 + 2) % 56], *nd = tr[(i * 4 + 3) % 56];
                    const char *o1 = objs[i % 6], *o2 = objs[(i + 1) % 6], *ov = ovbs[i % 5];
                    const char *sep = (i & 1) ? "\n" : " ";
                    if (!lifo) {
                        len += (size_t)snprintf(buf + len, cap - len,
                            "%s %s the %s to %s. %s %s the %s to %s.%s%s thanked %s. %s thanked %s.\n"
                            "The %s chased the %s. The %s ran from the %s.\n"
                            "The %s spoke to the %s. The %s followed the %s.\n"
                            "%s is north of %s. %s is south of %s.\n",
                            na, ov, o1, nb, nc, ov, o2, nd, sep, nb, na, nd, nc,
                            an[i % 12], an[(i + 1) % 12], an[(i + 1) % 12], an[i % 12],
                            rl[i % 10], rl[(i + 1) % 10], rl[(i + 1) % 10], rl[i % 10],
                            ct[i % 8], ct[(i + 1) % 8], ct[(i + 1) % 8], ct[i % 8]);
                    } else {
                        len += (size_t)snprintf(buf + len, cap - len,
                            "%s %s the %s to %s. %s %s the %s to %s.%s%s thanked %s. %s thanked %s.\n"
                            "The %s chased the %s. The %s ran from the %s.\n"
                            "The %s spoke to the %s. The %s followed the %s.\n"
                            "%s is north of %s. %s is south of %s.\n",
                            na, ov, o1, nb, nc, ov, o2, nd, sep, nd, nc, nb, na,
                            an[i % 12], an[(i + 1) % 12], an[(i + 1) % 12], an[i % 12],
                            rl[i % 10], rl[(i + 1) % 10], rl[(i + 1) % 10], rl[i % 10],
                            ct[i % 8], ct[(i + 1) % 8], ct[(i + 1) % 8], ct[i % 8]);
                    }
                }
                Athena a;
                Card *hc = card_here();
                Crew *cr = crew_open(0);
                Made made = {.levels = 2, .places = 1, .kinds = 8, .first = 0, .sight = true, .bound = true};
                athena_init(&a, cr, hc, made);
                athena_know(&a, NULL, NULL);
                for (size_t i = 0; i < len; i++) athena_hear(&a, (unsigned char)buf[i]);
                athena_weigh(&a);
                holarchy_ask(&a.h, true);
                panel_keep(&a);

                char out[64];
                if (!lifo) {
                    const char *pr = "Abel gave the book to Devan. Zoia gave the key to Soren.\nDevan thanked ";
                    panel_afresh(&a); a.h.prompt_at = a.h.hold.n_seq; holarchy_reset(&a.h);
                    s10_hear_str(&a, pr);
                    s10_say_str(&a, out, 32);
                    if (strncmp(out, "Abel. Soren thanked Zoia.", 25) && strncmp(out, "Abel.\nSoren thanked Zoia.", 25))
                        refuse("stage 10b FIFO autonomous 2nd clause failed");

                    /* OFF ablation declines continuation while keeping 1st return intact. */
                    a.cf.cont_mode = CF_CONT_MODE_OFF;
                    panel_afresh(&a); a.h.prompt_at = a.h.hold.n_seq; holarchy_reset(&a.h);
                    s10_hear_str(&a, pr);
                    s10_say_str(&a, out, 20);
                    if (strncmp(out, "Abel.", 5) || !strncmp(out + 6, "Soren ", 6))
                        refuse("stage 10b OFF mode did not disable continuation cleanly");
                    a.cf.cont_mode = CF_CONT_MODE_JOINT;

                    /* Counterfactual actor swap reconditions operator & destination cleanly. */
                    panel_afresh(&a); a.h.prompt_at = a.h.hold.n_seq; holarchy_reset(&a.h);
                    s10_hear_str(&a, "Abel gave the book to Devan. Zoia gave the key to Soren.\nSoren thanked Zoia. Devan ");
                    s10_say_str(&a, out, 20);
                    if (strncmp(out, "thanked Abel.", 13))
                        refuse("stage 10b counterfactual actor swap failed");

                    /* Mid-continuation causa4 causal_io persistence round-trip. */
                    panel_afresh(&a); a.h.prompt_at = a.h.hold.n_seq; holarchy_reset(&a.h);
                    s10_hear_str(&a, pr);
                    s10_say_str(&a, out, 8);
                    FILE *cf_fp = tmpfile();
                    if (!cf_fp) refuse("stage 10b causal_io tmpfile");
                    Io io_w = {cf_fp, true};
                    causal_io(&io_w, &a.cf);
                    CausalFaces cf2;
                    causal_init(&cf2, NULL, NULL);
                    rewind(cf_fp);
                    Io io_r = {cf_fp, false};
                    causal_io(&io_r, &cf2);
                    fclose(cf_fp);
                    const CausalPlace *p1 = &a.cf.places[a.cf.here], *p2 = &cf2.places[cf2.here];
                    if (p1->cont_phase != CF_CONT_ACTOR || p2->cont_phase != p1->cont_phase ||
                        p2->cont_origin != p1->cont_origin || p2->cont_actor != p1->cont_actor ||
                        p2->cont_op != p1->cont_op || p2->cont_dest != p1->cont_dest ||
                        p2->active_pos != p1->active_pos || cf2.n_cont_fronts != a.cf.n_cont_fronts ||
                        cf2.n_cont_acts != a.cf.n_cont_acts || p2->cont_op_conf != p1->cont_op_conf ||
                        p2->cont_dest_conf != p1->cont_dest_conf)
                        refuse("stage 10b causa5 mid-continuation round-trip mismatch");
                    causal_free(&cf2);
                } else {
                    const char *pr = "Abel gave the book to Devan. Zoia gave the key to Soren.\nSoren thanked ";
                    panel_afresh(&a); a.h.prompt_at = a.h.hold.n_seq; holarchy_reset(&a.h);
                    s10_hear_str(&a, pr);
                    s10_say_str(&a, out, 32);
                    if (strncmp(out, "Zoia. Devan thanked Abel.", 25) && strncmp(out, "Zoia.\nDevan thanked Abel.", 25))
                        refuse("stage 10b LIFO autonomous 2nd clause failed");
                }
                holarchy_ask(&a.h, false);
                athena_free(&a), card_close(hc), crew_close(cr);
            }
            free(buf);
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

static void s11a_check_conservation(const CausalFaces *cf) {
    for (size_t i = 0; i < cf->n_cont_fronts; i++) {
        const CausalContFront *f = cf->cont_fronts + i;
        size_t s = f->outside + f->ambig_other;
        for (size_t k = 0; k < CF_CONT_SIDES; k++) s += f->lower_slot[k];
        for (size_t r = 0; r < CF_CONT_AMBIG; r++) s += f->ambig_cnt[r];
        if (s != f->obs) refuse("stage 11a frontier conservation violated");
    }
    for (size_t i = 0; i < cf->n_cont_acts; i++) {
        const CausalContAction *a = cf->cont_acts + i;
        size_t s = a->op_other;
        for (size_t k = 0; k < CF_CONT_OPS; k++)
            if (a->op_id[k] != NONE) s += a->op_cnt[k];
        if (s != a->hit) refuse("stage 11a action conservation violated");
    }
}

static void s11a_feed(CausalFaces *cf, const char *s, bool learn) {
    for (; *s; s++) causal_feed(cf, (unsigned char)*s, learn);
}

static void s11a_setup_reg(Registers *r, bool sep[256], bool rest[256], size_t said[256]) {
    memset(r, 0, sizeof *r);
    memset(sep, 0, 256);
    memset(rest, 0, 256);
    memset(said, 0, 256 * sizeof *said);
    sep[' '] = sep['.'] = sep['\n'] = true;
    rest['.'] = rest['\n'] = true;
    r->sep = sep, r->rest = rest, r->said = said;
    r->kinds = 256, r->any = true, r->space = ' ';
}

static void s11a_warm(CausalFaces *cf, size_t n) {
    for (size_t i = 0; i < n; i++)
        s11a_feed(cf, "the dog saw the book to the fox. the cat saw the key to the owl. ", true);
}

/* Stage 11.A permanent invariants (PHASE11.md + ContinuationEvidence.lean):
 *  1. Common exposure symmetry (AAAABBBB vs BBBBAAAA vs ABABABAB) and 100-outside + 4-hit rejection;
 *  2. Partial-identification delayed ownership (shared actor resolved by destination vs unresolved
 *     actor_before_origin projection, plus UNCERTAIN abstention on distinct actors);
 *  3. Cross-lane frozen pre-clause quote isolation;
 *  4. Tight-cap continuation compaction with retained rare verb, generation-checked pending exit remap,
 *     exact conservation, and causa5 persistence round-trip;
 *  5. Independent words_seen vs words_eligible denominators. */
static void check_stage11a(void) {
    bool sep[256], rest[256];
    size_t said[256];
    Registers r;
    s11a_setup_reg(&r, sep, rest, said);

    /* 1. Common exposure symmetry (AAAABBBB vs BBBBAAAA vs ABABABAB) & words_seen > words_eligible. */
    {
        size_t slots_a[3] = {0}, slots_b[3] = {0}, obs_v[3] = {0};
        for (size_t ord = 0; ord < 3; ord++) {
            CausalFaces cf;
            causal_init(&cf, NULL, &r);
            s11a_warm(&cf, 64);
            for (size_t i = 0; i < 8; i++) {
                size_t pick_b = ord == 2 ? (i & 1) : ((i >= 4) ^ ord);
                char line[160];
                snprintf(line, sizeof line, "..Pa%zu saw the book to Pb%zu. Pc%zu saw the book to Pd%zu. ", i, i, i, i);
                s11a_feed(&cf, line, true);
                snprintf(line, sizeof line, pick_b ? "Pd%zu saw Pc%zu. " : "Pb%zu saw Pa%zu. ", i, i);
                s11a_feed(&cf, line, true);
            }
            s11a_check_conservation(&cf);
            if (cf.words_seen <= cf.words_eligible || !cf.words_eligible)
                refuse("stage 11a words_seen and words_eligible not distinct");
            size_t found = 0;
            for (size_t i = 0; i < cf.n_cont_fronts; i++) {
                const CausalContFront *f = cf.cont_fronts + i;
                if (f->obs == 8 && f->lower_slot[1] == 4 && f->lower_slot[3] == 4 && !f->outside) {
                    slots_a[ord] = f->lower_slot[1], slots_b[ord] = f->lower_slot[3], obs_v[ord] = f->obs;
                    found = 1;
                    break;
                }
            }
            if (!found) refuse("stage 11a AAAABBBB/BBBBAAAA/ABABABAB symmetry failed");
            causal_free(&cf);
        }
        if (obs_v[0] != obs_v[1] || obs_v[0] != obs_v[2] ||
            slots_a[0] != slots_b[0] || slots_a[1] != slots_b[1] || slots_a[2] != slots_b[2])
            refuse("stage 11a order symmetry mismatch");
    }

    /* 2. 100 outside then 4 A: OUTSIDE must win (never erased by lazy birth). */
    {
        CausalFaces cf;
        causal_init(&cf, NULL, &r);
        s11a_warm(&cf, 80);
        for (size_t i = 0; i < 100; i++) {
            char line[160];
            snprintf(line, sizeof line, "..Oa%zu saw the book to Ob%zu. Oc%zu saw the book to Od%zu. Oe%zu saw Of%zu. ",
                     i, i, i, i, i, i);
            s11a_feed(&cf, line, true);
        }
        for (size_t i = 0; i < 4; i++) {
            char line[160];
            snprintf(line, sizeof line, "..Ha%zu saw the book to Hb%zu. Hc%zu saw the book to Hd%zu. Hb%zu saw Ha%zu. ",
                     i, i, i, i, i, i);
            s11a_feed(&cf, line, true);
        }
        s11a_check_conservation(&cf);
        bool saw_dom_outside = false;
        for (size_t i = 0; i < cf.n_cont_fronts; i++) {
            const CausalContFront *f = cf.cont_fronts + i;
            if (f->obs == 104 && f->outside == 100 && f->lower_slot[1] == 4) saw_dom_outside = true;
        }
        if (!saw_dom_outside) refuse("stage 11a 100-outside + 4-hit erased outside history");
        causal_free(&cf);
    }

    /* 3. Two owners of one actor: unresolved destination preserves L(actor) without inflating outside. */
    {
        CausalFaces cf;
        causal_init(&cf, NULL, &r);
        s11a_warm(&cf, 64);
        for (size_t i = 0; i < 16; i++) {
            char line[160];
            snprintf(line, sizeof line, "..Sa%zu saw the book to Sb%zu. Sc%zu saw the book to Sb%zu. Sb%zu saw the owl. ",
                     i, i, i, i, i);
            s11a_feed(&cf, line, true);
        }
        s11a_check_conservation(&cf);
        size_t want_mask = ((size_t)1 << 1) | ((size_t)1 << 3);
        bool saw_ambig = false;
        for (size_t i = 0; i < cf.n_cont_fronts; i++) {
            const CausalContFront *f = cf.cont_fronts + i;
            if (f->obs == 16 && !f->outside && !f->lower_slot[1] && !f->lower_slot[3] &&
                f->ambig_mask[0] == want_mask && f->ambig_cnt[0] == 16)
                saw_ambig = true;
        }
        if (!saw_ambig || cf.cont_learn_ambig < 16)
            refuse("stage 11a unresolved shared-actor mass not preserved cleanly");
        causal_free(&cf);
    }

    /* 4. Cross-lane frozen pre-clause quote isolation. */
    {
        CausalFaces cf;
        causal_init(&cf, NULL, &r);
        s11a_warm(&cf, 64);
        for (size_t i = 0; i < 10; i++) {
            char line[160];
            snprintf(line, sizeof line, "..La%zu saw the book to Lb%zu. Lc%zu saw the book to Ld%zu. Lb%zu saw La%zu. ",
                     i, i, i, i, i, i);
            s11a_feed(&cf, line, true);
        }
        /* Lane 0 starts a clause and freezes its quote at byte 0 ('D'). */
        cf.here = 0;
        s11a_feed(&cf, "..Abel saw the book to Devan. Zoia saw the book to Soren. D", true);
        if (!cf.places[0].snap_valid || !cf.places[0].snap_quoted || !cf.places[0].snap_voted)
            refuse("stage 11a lane 0 did not freeze quote at byte 0");
        size_t q_n = cf.places[0].snap_n_act;
        size_t q_pre[CF_CONT_SIDES];
        memcpy(q_pre, cf.places[0].snap_act_pre, q_n * sizeof *q_pre);
        /* Lane 1 mutates the table with 12 opposite-order episodes while Lane 0 is mid-clause. */
        cf.here = 1;
        for (size_t i = 0; i < 12; i++) {
            char line[160];
            snprintf(line, sizeof line, "..Ma%zu saw the book to Mb%zu. Mc%zu saw the book to Md%zu. Md%zu saw Mc%zu. ",
                     i, i, i, i, i, i);
            s11a_feed(&cf, line, true);
        }
        /* Lane 0's frozen pre-clause quote must remain untouched and drive its cont_gate update! */
        if (cf.places[0].snap_n_act != q_n ||
            memcmp(cf.places[0].snap_act_pre, q_pre, q_n * sizeof *q_pre))
            refuse("stage 11a lane 1 mutated lane 0 frozen quote");
        CausalGate expected_g = cf.cont_gate;
        size_t dev_reg = NONE;
        for (size_t i = 0; i < cf.places[0].n_regs; i++)
            if (cf.places[0].rlen[i] == 5 && !memcmp(cf.places[0].rbytes + cf.places[0].roff[i], "Devan", 5))
                dev_reg = i;
        size_t g_i = 0;
        while (g_i < cf.places[0].snap_n_act && cf.places[0].snap_act_reg[g_i] != dev_reg) g_i++;
        if (g_i >= cf.places[0].snap_n_act) refuse("stage 11a Devan missing from frozen quote");
        causal_gate_observe(&expected_g, cf.places[0].snap_act_rel[g_i], cf.places[0].snap_act_pre[g_i],
                            (size_t)1 << HOLD_FRACTION, false);
        cf.here = 0;
        s11a_feed(&cf, "evan saw Abel. ", true);
        if (memcmp(expected_g.deficit, cf.cont_gate.deficit, sizeof expected_g.deficit))
            refuse("stage 11a lane 0 cont_gate did not use frozen pre-clause quote");
        s11a_check_conservation(&cf);
        causal_free(&cf);
    }

    /* 5. Tight-cap continuation compaction + generation-checked exit remap + causa5 round-trip. */
    {
        CausalFaces cf;
        causal_init(&cf, NULL, &r);
        s11a_warm(&cf, 64);
        for (size_t i = 0; i < 12; i++) {
            char line[160];
            if (i < 10)
                snprintf(line, sizeof line, "..Ca%zu saw the book to Cb%zu. Cc%zu saw the key to Cd%zu. Cb%zu saw Ca%zu.",
                         i, i, i, i, i, i);
            else
                snprintf(line, sizeof line, "..Ca%zu saw the book to Cb%zu. Cc%zu saw the key to Cd%zu. Ce%zu saw the owl to Cf%zu. Cb%zu saw Ca%zu.",
                         i, i, i, i, i, i, i, i);
            s11a_feed(&cf, line, true);
        }
        size_t before_acts = cf.n_cont_acts;
        cf.max_laws = 8;
        size_t gen0 = cf.cont_gen;
        causal_compact(&cf);
        s11a_check_conservation(&cf);
        if (!cf.n_cont_acts || cf.n_cont_acts >= before_acts || cf.cont_gen != gen0 + 1 || cf.n_cont_acts > 8)
            refuse("stage 11a compaction did not compact cont_acts and advance cont_gen");
        for (size_t j = 0; j < cf.places[0].n_cont_exit; j++)
            if (cf.places[0].cont_exit_gen[j] != cf.cont_gen || cf.places[0].cont_exit_act[j] >= cf.n_cont_acts)
                refuse("stage 11a pending cont_exit not remapped with updated generation");
        FILE *tf = tmpfile();
        if (!tf) refuse("stage 11a tmpfile");
        causal_io(&(Io){tf, true}, &cf);
        rewind(tf);
        CausalFaces cf2;
        causal_init(&cf2, NULL, &r);
        causal_io(&(Io){tf, false}, &cf2);
        fclose(tf);
        s11a_check_conservation(&cf2);
        if (cf2.n_cont_fronts != cf.n_cont_fronts || cf2.n_cont_acts != cf.n_cont_acts ||
            cf2.cont_epoch != cf.cont_epoch || cf2.cont_gen != cf.cont_gen ||
            cf2.words_seen != cf.words_seen || cf2.words_eligible != cf.words_eligible)
            refuse("stage 11a causa5 round-trip mismatch");
        causal_free(&cf2), causal_free(&cf);
    }
}

/* Stage 11.B permanent invariants:
 *  1. Distinct rests (.\n) preserve live openings & registers while identical rests (\n\n, ..) reset;
 *  2. Standalone unary code bindings enter the continuation frontier without polluting binary pairs;
 *  3. Boundary-anchored RECENT/PREVOP frontier tiers generalize when live count m >= 8;
 *  4. Exact boundary-symbol conditioning (bnd_sym) separates '.' from '\n' and space without
 *     hardcoded ASCII rules, preventing glued continuations after bare '.'. */
static void check_stage11b(void) {
    bool sep[256], rest[256];
    size_t said[256];
    Registers r;
    s11a_setup_reg(&r, sep, rest, said);

    /* 1. Distinct rests (.\n) preserve memory while identical rests (\n\n) reset. */
    {
        CausalFaces cf;
        causal_init(&cf, NULL, &r);
        s11a_warm(&cf, 64);
        s11a_feed(&cf, "\n\nAbel saw the book to Devan.\n", true);
        if (!cf.places[0].n_open || !cf.places[0].n_regs)
            refuse("stage 11b distinct rest .\\n wiped openings or registers");
        s11a_feed(&cf, "\n", true);
        if (cf.places[0].n_open || cf.places[0].n_regs)
            refuse("stage 11b identical rest \\n\\n failed to reset passage");
        causal_free(&cf);
    }

    /* 2. Standalone unary code binding + boundary-symbol conditioning ('.' vs '\n') + causa6 IO. */
    {
        CausalFaces cf;
        causal_init(&cf, NULL, &r);
        s11a_warm(&cf, 64);
        for (size_t i = 0; i < 20; i++) {
            char line[160];
            snprintf(line, sizeof line, "\n\nuse mod%zu.\nmod%zu saw the book.\n", i, i);
            s11a_feed(&cf, line, true);
        }
        s11a_check_conservation(&cf);
        if (!cf.cont_learn_hit)
            refuse("stage 11b standalone unary binding was not admitted into continuation frontier");
        /* Verify causa6 persistence round-trips prev_rest_sym and snap_bnd_sym cleanly. */
        FILE *tf = tmpfile();
        if (!tf) refuse("stage 11b tmpfile");
        causal_io(&(Io){tf, true}, &cf);
        rewind(tf);
        CausalFaces cf2;
        causal_init(&cf2, NULL, &r);
        causal_io(&(Io){tf, false}, &cf2);
        fclose(tf);
        if (cf2.places[0].prev_rest_sym != cf.places[0].prev_rest_sym ||
            cf2.places[0].snap_bnd_sym != cf.places[0].snap_bnd_sym)
            refuse("stage 11b causa6 round-trip mismatch");
        causal_free(&cf2), causal_free(&cf);
    }

    /* 3. Boundary-anchored RECENT frontier tier generalizes when m >= 8 with varying older openings. */
    {
        CausalFaces cf;
        causal_init(&cf, NULL, &r);
        s11a_warm(&cf, 64);
        for (size_t i = 0; i < 12; i++) {
            char line[512];
            snprintf(line, sizeof line,
                     "\n\nOa%zu saw the book to Ob%zu. Oc%zu saw the key to Od%zu. Oe%zu saw the owl to Of%zu. "
                     "Og%zu saw the fox to Oh%zu. Oi%zu saw the cat to Oj%zu. Ok%zu saw the dog to Ol%zu. "
                     "Om%zu saw the book to On%zu. Oo%zu saw the key to Op%zu. "
                     "Op%zu saw Oo%zu.\n",
                     i, i, i, i, i, i, i, i, i, i, i, i, i, i, i, i, i, i);
            s11a_feed(&cf, line, true);
        }
        s11a_check_conservation(&cf);
        if (cf.cont_learn_hit < 12)
            refuse("stage 11b large-frontier (m>=8) continuation failed to record hits");
        causal_free(&cf);
    }
}

/* Stage 11.E permanent invariants:
 *  1. Non-carrier operator deferral + full query-span retention prevents premature entity jump
 *     ("The cat chased the mouse. The mouse ran from " abstains for "the"; "... from the " fires "cat");
 *  2. Specific deferral shadowing overrides coarse carrier laws on exact opening frames
 *     ("Bryn gave the book to Tera. Tera greeted " fires "Bryn", while
 *      "The judge spoke to the clerk. The clerk greeted " abstains and "... greeted the " fires "judge");
 *  3. Strict adjacent continuation op capture (n_clause == 1) prevents stealing distant '=' across carriers;
 *  4. Boundary-conditioned reconditioning (bnd_sym in af/ap/ar, no domain-blind fallback) prevents
 *     '\n'-bounded code assignments from hijacking '.'-bounded prose actors. */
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

static void check_stage11e(void) {
    bool sep[256], rest[256];
    size_t said[256];
    Registers r;
    s11a_setup_reg(&r, sep, rest, said);

    /* 1 & 2. Non-carrier deferral, full query span, and specific deferral shadowing. */
    {
        CausalFaces cf;
        causal_init(&cf, NULL, &r);
        const char *warm_ops[] = {"the", "from", "chased", "ran", "spoke", "to", "greeted", "gave", "north", "south", "of", "is"};
        for (size_t rep = 0; rep < 40; rep++) {
            for (size_t k = 0; k < sizeof warm_ops / sizeof *warm_ops; k++) {
                char buf[96];
                snprintf(buf, sizeof buf, "\n\n%s %s %s %s.\n\n", warm_ops[k], warm_ops[k], warm_ops[k], warm_ops[k]);
                s11a_feed(&cf, buf, true);
            }
        }
        for (size_t i = 0; i < 16; i++) {
            char buf[256];
            snprintf(buf, sizeof buf,
                     "\n\nThe animalA%zu chased the animalB%zu. The animalB%zu ran from the animalA%zu.\n\n"
                     "PersonA%zu gave the book to PersonB%zu. PersonB%zu greeted PersonA%zu.\n\n"
                     "The roleA%zu spoke to the roleB%zu. The roleB%zu greeted the roleA%zu.\n\n",
                     i, i, i, i, i, i, i, i, i, i, i, i);
            s11a_feed(&cf, buf, true);
        }
        /* Test A1: "... ran from " MUST NOT prematurely predict 'Fox' before "the ". */
        s11a_feed(&cf, "\n\nThe Fox chased the Hen. The Hen ran from ", false);
        size_t conf_a1 = 0, len_a1 = 0;
        const unsigned char *sp_a1 = NULL;
        size_t best_a1 = causal_query_here(&cf, &conf_a1, &sp_a1, &len_a1);
        if (best_a1 != NONE && conf_a1 > ((size_t)1 << (HOLD_FRACTION - 1)))
            refuse("stage 11e prematurely fired entity before intermediate operator 'the'");
        /* Test A2: "... ran from the " MUST predict 'Fox'. */
        s11a_feed(&cf, "the ", false);
        size_t conf_a2 = 0, len_a2 = 0;
        const unsigned char *sp_a2 = NULL;
        size_t best_a2 = causal_query_here(&cf, &conf_a2, &sp_a2, &len_a2);
        if (best_a2 == NONE || conf_a2 <= ((size_t)1 << (HOLD_FRACTION - 1)) ||
            len_a2 != 3 || memcmp(sp_a2, "Fox", 3) != 0)
            refuse("stage 11e failed to recover 'Fox' after full span 'ran from the'");

        /* Test B: bare-name verb "Davo gave the book to Fara. Fara greeted " STILL predicts 'Davo'. */
        s11a_feed(&cf, "\n\nDavo gave the book to Fara. Fara greeted ", false);
        size_t conf_b = 0, len_b = 0;
        const unsigned char *sp_b = NULL;
        size_t best_b = causal_query_here(&cf, &conf_b, &sp_b, &len_b);
        if (best_b == NONE || conf_b <= ((size_t)1 << (HOLD_FRACTION - 1)) ||
            len_b != 4 || memcmp(sp_b, "Davo", 4) != 0)
            refuse("stage 11e broke bare-name return after 'greeted'");

        /* Test C1: specific shadowing on "The Judge spoke to the Clerk. The Clerk greeted " MUST abstain for "the ". */
        s11a_feed(&cf, "\n\nThe Judge spoke to the Clerk. The Clerk greeted ", false);
        size_t conf_c1 = 0, len_c1 = 0;
        const unsigned char *sp_c1 = NULL;
        size_t best_c1 = causal_query_here(&cf, &conf_c1, &sp_c1, &len_c1);
        if (best_c1 != NONE && conf_c1 > ((size_t)1 << (HOLD_FRACTION - 1)))
            refuse("stage 11e failed specific deferral shadowing on 'The Clerk greeted '");
        /* Test C2: after "the ", MUST recover 'Judge'. */
        s11a_feed(&cf, "the ", false);
        size_t conf_c2 = 0, len_c2 = 0;
        const unsigned char *sp_c2 = NULL;
        size_t best_c2 = causal_query_here(&cf, &conf_c2, &sp_c2, &len_c2);
        if (best_c2 == NONE || conf_c2 <= ((size_t)1 << (HOLD_FRACTION - 1)) ||
            len_c2 != 5 || memcmp(sp_c2, "Judge", 5) != 0)
            refuse("stage 11e failed to recover 'Judge' after 'The Clerk greeted the '");
        causal_free(&cf);
    }

    /* 3 & 4. Strict adjacent op capture (n_clause == 1) and boundary-conditioned reconditioning. */
    {
        CausalFaces cf;
        causal_init(&cf, NULL, &r);
        for (size_t rep = 0; rep < 40; rep++) {
            s11a_feed(&cf, "\n\n= = = =.\n\nin in in in.\n\n", true);
        }
        for (size_t i = 0; i < 16; i++) {
            char buf[256];
            snprintf(buf, sizeof buf,
                     "\n\nvarA%zu = valA%zu\nvarA%zu = valA%zu\n\n"
                     "Alpha%zu in Beta%zu. Beta%zu Gamma%zu Delta%zu = Eps%zu.\n\n",
                     i, i, i, i, i, i, i, i, i, i);
            s11a_feed(&cf, buf, true);
        }
        s11a_feed(&cf, "\n\nSteady in RNA. RNA ", false);
        if (cf.places[0].n_clause != 1 || !cf.places[0].clause[0].is_carrier)
            refuse("stage 11e prose recond setup failed");
        s11a_feed(&cf, "Production = ", false);
        if (cf.places[0].snap_op_id != NONE)
            refuse("stage 11e non-adjacent '=' was wrongly captured as snap_op_id");
        s11a_feed(&cf, "\n\nSpindle = Zero\nSpindle ", false);
        if (cf.places[0].snap_bnd_sym != (size_t)'\n' + 1)
            refuse("stage 11e lost newline boundary symbol in snapshot");
        causal_free(&cf);
    }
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

/* Phase 14 permanent invariants (Phase14ScalingProofs.lean):
 *  1. Utility-tiered compact_laws() retains sharp 8-obs predictive relational laws under bulk 64-obs noise;
 *  2. Dual-role operator capture at scale (c^3 >= N, 256*c < N) separates gave/sold into thanked/paid
 *     and resolves dual-role actor ambiguity in recondition_cont_on_actor();
 *  3. Repeated-carrier slot generalization unifies common dual-role objects ("ball") with rare objects ("kite");
 *  4. Zero-veto 1-operator deferred bridging ("The Clerk greeted " -> "the Judge") completes full spans. */
static void check_phase14(void) {
    bool sep[256], rest[256];
    size_t said[256];
    Registers r;
    s11a_setup_reg(&r, sep, rest, said);

    /* 1. Utility-tiered compact_laws() preserves sharp 8-obs predictive laws over 64-obs OTHER-only noise. */
    {
        CausalFaces cf;
        causal_init(&cf, NULL, &r);
        s11a_warm(&cf, 48);
        for (size_t rep = 0; rep < 40; rep++)
            s11a_feed(&cf, "\n\nspoke spoke greeted greeted the the to to.\n\n", true);
        for (size_t i = 0; i < 8; i++) {
            char buf[160];
            snprintf(buf, sizeof buf, "\n\nThe JudgeA%zu spoke to the ClerkB%zu. The ClerkB%zu greeted the JudgeA%zu.\n\n",
                     i, i, i, i);
            s11a_feed(&cf, buf, true);
        }
        /* Flood with 40 distinct high-count (40+ obs) OTHER-only noise laws that would push raw cutoff > 16. */
        for (size_t k = 0; k < 40; k++) {
            char vname[32];
            snprintf(vname, sizeof vname, "noiseop%zu", k);
            for (size_t w = 0; w < 24; w++) {
                char wb[96];
                snprintf(wb, sizeof wb, "\n\n%s %s %s %s.\n\n", vname, vname, vname, vname);
                s11a_feed(&cf, wb, true);
            }
            for (size_t rep = 0; rep < 48; rep++) {
                char nb[160];
                snprintf(nb, sizeof nb, "\n\nNa%zu_%zu %s Nb%zu_%zu. Nb%zu_%zu %s Nc%zu_%zu.\n\n",
                         k, rep, vname, k, rep, k, rep, vname, k, rep);
                s11a_feed(&cf, nb, true);
            }
        }
        cf.max_laws = 32;
        causal_compact(&cf);
        s11a_feed(&cf, "\n\nThe Judge spoke to the Clerk. The Clerk greeted the ", false);
        size_t conf = 0, len = 0;
        const unsigned char *sp = NULL;
        size_t best = causal_query_here(&cf, &conf, &sp, &len);
        if (best == NONE || conf <= ((size_t)1 << (HOLD_FRACTION - 1)) || len != 5 || memcmp(sp, "Judge", 5) != 0)
            refuse("phase 14 tiered compaction failed to preserve sharp 8-obs relational law under bulk noise");
        causal_free(&cf);
    }

    /* 2 & 4. Live Athena dual-role verb separation (gave->thanked vs sold->paid under 256*c < N <= c^3)
     *        AND zero-veto 1-operator deferred bridging ("The Clerk greeted " -> "the Judge"). */
    {
        Athena a;
        Crew *cr = crew_open(0);
        Card *hc = card_here();
        Made made = {.levels = 2, .places = 1, .kinds = 8, .first = 0, .sight = false, .bound = true};
        athena_init(&a, cr, hc, made);
        athena_know(&a, NULL, NULL);
        size_t cap = 1 << 20, pos = 0;
        char *buf = malloc(cap);
        if (!buf) refuse("phase 14 stream alloc");
        for (size_t i = 0; i < 640; i++) {
            char wa[8] = {'f', 'a', (char)('a' + (i / 26) % 26), (char)('a' + i % 26), 0};
            char wb[8] = {'f', 'b', (char)('a' + (i / 26) % 26), (char)('a' + i % 26), 0};
            char wc[8] = {'f', 'c', (char)('a' + (i / 26) % 26), (char)('a' + i % 26), 0};
            char wd[8] = {'f', 'd', (char)('a' + (i / 26) % 26), (char)('a' + i % 26), 0};
            int k = snprintf(buf + pos, cap - pos,
                             "The %s is on the %s in the %s of %s. The %s is for %s in the %s. "
                             "The %s and %s are at the %s by %s. The %s is by %s on the %s. ",
                             wa, wb, wc, wd, wb, wc, wd, wa, wb, wc, wd, wc, wd, wa);
            if (k > 0) pos += (size_t)k;
            if (i % 10 == 0) {
                char ga[8] = {'G', 'i', 'v', (char)('a' + (i / 26) % 26), (char)('a' + i % 26), 0};
                char gb[8] = {'R', 'e', 'c', (char)('a' + (i / 26) % 26), (char)('a' + i % 26), 0};
                char gc[8] = {'S', 'e', 'l', (char)('a' + (i / 26) % 26), (char)('a' + i % 26), 0};
                char gd[8] = {'B', 'u', 'y', (char)('a' + (i / 26) % 26), (char)('a' + i % 26), 0};
                k = snprintf(buf + pos, cap - pos,
                             "%s gave the book to %s. %s thanked %s. "
                             "%s sold the car to %s. %s paid %s. ",
                             ga, gb, gb, ga, gc, gd, gd, gc);
                if (k > 0) pos += (size_t)k;
            }
            if (i % 10 == 5) {
                char ra[8] = {'R', 'a', (char)('a' + (i / 26) % 26), (char)('a' + i % 26), 0};
                char rb[8] = {'R', 'b', (char)('a' + (i / 26) % 26), (char)('a' + i % 26), 0};
                k = snprintf(buf + pos, cap - pos,
                             "The %s spoke to the %s. The %s greeted the %s. ",
                             ra, rb, rb, ra);
                if (k > 0) pos += (size_t)k;
            }
        }
        for (size_t i = 0; i < pos; i++) athena_hear(&a, (unsigned char)buf[i]);
        free(buf);
        athena_weigh(&a);
        holarchy_ask(&a.h, true);
        panel_keep(&a);
        /* Verify dual-role regime strictly (256 * c("gave") < total_words <= c("gave")^3). */
        size_t at_g = 0;
        for (const char *g = "gave"; *g && at_g != NONE; g++) at_g = runs_find(&a.cf.lex, at_g, (unsigned char)*g);
        size_t cg = (at_g != NONE && a.cf.lex.node[at_g].n != NONE) ? a.cf.lex_n[a.cf.lex.node[at_g].n] : 0;
        if (!cg || cg * 256 >= a.cf.total_words || (unsigned __int128)cg * cg * cg < a.cf.total_words)
            refuse("phase 14 dual-role test did not place 'gave' in strict dual-role regime");

        char out1[32] = {0}, out2[32] = {0}, out3[32] = {0};
        panel_afresh(&a); a.h.prompt_at = a.h.hold.n_seq; holarchy_reset(&a.h);
        s10_hear_str(&a, "Maria gave the book to John. John ");
        s10_say_str(&a, out1, 20);
        panel_afresh(&a); a.h.prompt_at = a.h.hold.n_seq; holarchy_reset(&a.h);
        s10_hear_str(&a, "Yara sold the car to Rolf. Rolf ");
        s10_say_str(&a, out2, 20);
        panel_afresh(&a); a.h.prompt_at = a.h.hold.n_seq; holarchy_reset(&a.h);
        s10_hear_str(&a, "The judge spoke to the clerk. The clerk greeted ");
        s10_say_str(&a, out3, 16);
        if (strncmp(out1, "thanked Maria", 13) != 0 || strncmp(out2, "paid Yara", 9) != 0)
            refuse("phase 14 dual-role continuation failed to separate gave->thanked vs sold->paid");
        if (strncmp(out3, "the judge", 9) != 0)
            refuse("phase 14 deferred-bridge failed to emit 'the judge' after 'The clerk greeted '");
        holarchy_ask(&a.h, false);
        athena_free(&a), card_close(hc), crew_close(cr);
    }

    /* 3. Repeated-carrier slot generalization (strictly dual-role "ball" pools with rare "kite"). */
    {
        CausalFaces cf;
        causal_init(&cf, NULL, &r);
        /* Warm 14,400 glue words + 25 "ball" so every training episode has c("ball") in [25..49]:
         * 256*49 = 12,544 < 14,400 < 15,625 = 25^3 -> strictly dual-role on every single episode! */
        for (size_t rep = 0; rep < 1800; rep++)
            s11a_feed(&cf, "\n\nThe a has belongs to of in on.\n\n", true);
        for (size_t rep = 0; rep < 25; rep++)
            s11a_feed(&cf, "\n\nball.\n\n", true);
        for (size_t i = 0; i < 8; i++) {
            char buf[220];
            snprintf(buf, sizeof buf,
                     "\n\nOwnA%zu has a ColA%zu ball. OwnB%zu has a ColB%zu ball. The ColA%zu ball belongs to OwnA%zu.\n\n",
                     i, i, i, i, i, i);
            s11a_feed(&cf, buf, true);
        }
        size_t at_b = 0;
        for (const char *g = "ball"; *g && at_b != NONE; g++) at_b = runs_find(&cf.lex, at_b, (unsigned char)*g);
        size_t cb = (at_b != NONE && cf.lex.node[at_b].n != NONE) ? cf.lex_n[cf.lex.node[at_b].n] : 0;
        if (!cb || cb * 256 >= cf.total_words || (unsigned __int128)cb * cb * cb < cf.total_words)
            refuse("phase 14 test 3 did not place 'ball' in strict dual-role regime");
        /* Query with unseen rare noun "kite" (!is_op) — MUST hit the pooled [AFT, GAP, belongs, to] law! */
        s11a_feed(&cf, "\n\nBen has a green kite. Eva has a red kite. The green kite belongs to ", false);
        size_t c1 = 0, l1 = 0;
        const unsigned char *s1 = NULL;
        size_t b1 = causal_query_here(&cf, &c1, &s1, &l1);
        if (b1 == NONE || c1 <= ((size_t)1 << (HOLD_FRACTION - 1)) || l1 != 3 || memcmp(s1, "Ben", 3) != 0)
            refuse("phase 14 repeated-carrier gap failed to generalize from dual-role 'ball' to rare 'kite'");
        causal_free(&cf);
    }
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
    /* 1. Multi-operator precision-weighted vocation yielding on a 50/50 split two-verb continuation. */
    {
        Athena a;
        Crew *cr = crew_open(0);
        Card *hc = card_here();
        Made made = {.levels = 2, .places = 1, .kinds = 8, .first = 0, .sight = false, .bound = true};
        athena_init(&a, cr, hc, made);
        athena_know(&a, NULL, NULL);
        size_t cap = 1 << 19, pos = 0;
        char *buf = malloc(cap);
        if (!buf) refuse("phase 15 stream alloc");
        for (size_t i = 0; i < 320; i++) {
            char wa[8] = {'f', 'a', (char)('a' + (i / 26) % 26), (char)('a' + i % 26), 0};
            char wb[8] = {'f', 'b', (char)('a' + (i / 26) % 26), (char)('a' + i % 26), 0};
            char wc[8] = {'f', 'c', (char)('a' + (i / 26) % 26), (char)('a' + i % 26), 0};
            char wd[8] = {'f', 'd', (char)('a' + (i / 26) % 26), (char)('a' + i % 26), 0};
            int k = snprintf(buf + pos, cap - pos,
                             "The %s is on the %s in the %s of %s. The %s is for %s in the %s. ",
                             wa, wb, wc, wd, wb, wc, wd);
            if (k > 0) pos += (size_t)k;
            if (i >= 160 && (i % 2 == 0)) {
                size_t j = (i - 160) / 2;
                char ga[8] = {'G', 'a', (char)('a' + (j / 26) % 26), (char)('a' + j % 26), 0};
                char gb[8] = {'R', 'b', (char)('a' + (j / 26) % 26), (char)('a' + j % 26), 0};
                const char *verb = (j & 1) ? "greeted" : "thanked";
                k = snprintf(buf + pos, cap - pos,
                             "%s gave the book to %s. %s %s %s. ",
                             ga, gb, gb, verb, ga);
                if (k > 0) pos += (size_t)k;
            }
        }
        for (size_t i = 0; i < pos; i++) athena_hear(&a, (unsigned char)buf[i]);
        free(buf);
        athena_weigh(&a);
        holarchy_ask(&a.h, true);
        panel_keep(&a);

        /* Both competing verbs ('thanked ' and 'greeted ') MUST fire via multi-operator vocation
         * (cont_n_ops == 2 on a 50/50 split where neither verb exceeds 50% alone), neither may
         * crush the other, and clamping either verb must arm its conditional partner 'Maria'! */
        const char *verbs[2] = {"thanked ", "greeted "};
        for (size_t v = 0; v < 2; v++) {
            panel_afresh(&a); a.h.prompt_at = a.h.hold.n_seq; holarchy_reset(&a.h);
            s10_hear_str(&a, "Maria gave the book to Owen. Owen ");
            Choice ch = {.symbol = (unsigned char)verbs[v][0]};
            holarchy_clamp(&a.h, &ch);
            if (a.cf.last_trace.act_hit < 32 || a.cf.places[a.cf.here].cont_phase != CF_CONT_OP)
                refuse("phase 15b multi-operator vocation did not activate on 50/50 split");
            /* Byte 0 of BOTH competing verbs must have >= 1/8 of wave (far from unilateral crush!). */
            if (ch.arc < (((size_t)1 << 32) >> 3))
                refuse("phase 15b multi-operator vocation crushed competing valid verb");
            for (const char *q = verbs[v] + 1; *q; q++) {
                Choice c2 = {.symbol = (unsigned char)*q};
                holarchy_clamp(&a.h, &c2);
            }
            char out[16] = {0};
            s10_say_str(&a, out, 10);
            if (strncmp(out, "Maria", 5) != 0)
                refuse("phase 15b multi-operator verb completion failed to arm partner destination");
        }
        holarchy_ask(&a.h, false);
        athena_free(&a), card_close(hc), crew_close(cr);
    }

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
    if (c_dot_dot.flow <= c_dot_nl.flow) refuse("stage19: CausalRest did not prefer '.' after gave/thanked");

    Choice c_nl_nl = {.symbol = '\n'}, c_nl_dot = {.symbol = '.'};
    holarchy_reset(&a.h);
    for (const char *c = p_nl; *c; c++) athena_hear(&a, (unsigned char)*c);
    for (const char *c = targ; *c; c++) { Choice ch = {.symbol = (unsigned char)*c}; holarchy_clamp(&a.h, &ch); }
    holarchy_clamp(&a.h, &c_nl_nl);
    holarchy_reset(&a.h);
    for (const char *c = p_nl; *c; c++) athena_hear(&a, (unsigned char)*c);
    for (const char *c = targ; *c; c++) { Choice ch = {.symbol = (unsigned char)*c}; holarchy_clamp(&a.h, &ch); }
    holarchy_clamp(&a.h, &c_nl_dot);
    if (c_nl_nl.flow <= c_nl_dot.flow) refuse("stage19: CausalRest did not prefer '\\n' after lent/paid");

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
    if (carto.sum.comma.kirchhoff_mismatch) refuse("stage19: Kirchhoff conservation mismatch");
    if (carto.sum.comma.steps != wlen) refuse("stage19: wrong Carto step count");
    size_t mob_tot = carto.sum.mob.steps[0] + carto.sum.mob.steps[1] + carto.sum.mob.steps[2];
    if (mob_tot != wlen) refuse("stage19: wrong Carto mobility count");
    if (!carto.sum.comma.active_steps[CARTO_ORG_CAUSAL]) refuse("stage19: Carto missed active Causal organ");
    carto_free(&carto);

    /* Mid-continuation multi-op flock save/reload byte-exact parity (causa7). */
    holarchy_ask(&a.h, false);
    holarchy_reset(&a.h);
    for (const char *c = q_pre; *c; c++) athena_hear(&a, (unsigned char)*c);
    holarchy_ask(&a.h, true);
    /* Clamp byte 0 of 'thanked' to enter CF_CONT_OP mid-word with active multi-op flock. */
    Choice first_b = {.symbol = 't'};
    holarchy_clamp(&a.h, &first_b);
    CausalPlace *cp1 = &a.cf.places[0];
    if (cp1->cont_phase != CF_CONT_OP || !cp1->cont_n_ops)
        refuse("stage19: expected active CF_CONT_OP multi-op flock");
    holarchy_ask(&a.h, false);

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
    CausalPlace *cp2 = &a2.cf.places[0];
    if (cp2->cont_phase != cp1->cont_phase || cp2->cont_n_ops != cp1->cont_n_ops || cp2->cont_op_other_w != cp1->cont_op_other_w)
        refuse("stage19: causa7 flock state lost on reload");
    for (size_t j = 0; j < cp1->cont_n_ops; j++)
        if (cp2->cont_ops[j] != cp1->cont_ops[j] || cp2->cont_op_w[j] != cp1->cont_op_w[j])
            refuse("stage19: causa7 op entry mismatch on reload");

    holarchy_ask(&a.h, true);
    holarchy_ask(&a2.h, true);
    for (size_t i = 0; i < 16; i++) {
        size_t s1 = athena_say(&a), s2 = athena_say(&a2);
        if (s1 != s2) refuse("stage19: mid-op continuation diverged after reload");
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
    if (carto.sum.comma.kirchhoff_mismatch) refuse("stage20: Kirchhoff mismatch in unified wave");
    if (carto.sum.comma.active_steps[CARTO_ORG_DURATIONS] || carto.sum.comma.active_steps[CARTO_ORG_RELEASE])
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

        /* Pass 2: train CausalFaces with CosetAtlas populated so CF_TAG_COSET_OP & CF_TAG_CONT_COSET accumulate! */
        athena_hear_places(&a, corpus, n);
        athena_weigh(&a);

        /* Save BEFORE prompting so a and b start from identical ANS remainders! */
        const char *st_path = "/tmp/stage21_coset_check.state";
        athena_save(&a, st_path);

        /* Zero-shot unseen names + 0-occurrence unseen verb "handed"! */
        char ans_op[32], ans_joint[32];
        athena_prompt_say(&a, "Ayla handed the book to Hana. Hana thanked ", ans_op, 12);
        if (strncmp(ans_op, "Ayla.", 5) != 0) {
            const CausalPlace *cp = &a.cf.places[a.cf.here];
            fprintf(stderr, "stage21 zero-shot op got: '%s' | cf: laws=%zu ops=%zu theta=%zu n_open=%zu n_clause=%zu n_regs=%zu\n",
                    ans_op, a.cf.n_laws, a.cf.n_ops, causal_gate_theta(&a.cf.gate), cp->n_open, cp->n_clause, cp->n_regs);
            refuse("stage21: CF_TAG_COSET_OP failed zero-shot unseen verb return");
        }
        athena_prompt_say(&a, "Ayla handed the book to Hana. Hana ", ans_joint, 20);
        if (strncmp(ans_joint, "thanked Ayla.", 13) != 0) {
            fprintf(stderr, "stage21 zero-shot joint got: '%s'\n", ans_joint);
            refuse("stage21: CF_TAG_CONT_COSET failed zero-shot unseen verb autonomous continuation");
        }

        /* Exact save/reload persistence of athena-state-c (CosetAtlas + coset_m + causa8). */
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
            refuse("stage21: reloaded state diverged on zero-shot transfer");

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
            a_fast.reg.edges.n_nodes != a_ref.reg.edges.n_nodes ||
            a_fast.cf.n_laws != a_ref.cf.n_laws)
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
        if (carto.sum.comma.kirchhoff_mismatch)
            refuse("stage23: Kirchhoff mismatch with live Level-3 FaceBridge and residual yield");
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
        if (carto.sum.comma.kirchhoff_mismatch)
            refuse("stage24: Kirchhoff mismatch in orthogonal L1_LENT x BRIDGE_STR consensus");
        carto_free(&carto);

        /* Verify unified REGION_LOCALE never emits rate > one even when bridge.open == false. */
        a.h.bridge.open = false;
        const size_t *rates = locale_offer(&a.h, NONE);
        if (rates) {
            size_t one = (size_t)1 << HOLD_FRACTION;
            for (size_t x = 0; x < a.h.lv[0].m.port_of_len; x++)
                if (rates[x] > one)
                    refuse("stage24: unified REGION_LOCALE emitted rate > one when bridge closed");
        }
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
        return 0;
    }
    if (argc==2 && !strcmp(argv[1],"check")) {
        check_split();
        check_faces();
        check_visit_after();
        check_bridge();
        check_causal();
        check_compact_ghost();
        check_coherence_guards();
        check_card_trim();
        check_steps_code_precedence();
        check_stage9b();
        check_stage9c(false);
        check_stage10(false);
        check_stage11a();
        check_stage11b();
        check_stage11c(false);
        check_stage11e();
        check_phase12();
        check_phase13();
        check_phase14();
        check_phase15();
        check_stage19(false);
        check_stage20(false);
        check_stage21(false);
        check_stage22(false);
        check_stage23(false);
        check_stage24(false);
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
        (memcmp(version,ATHENA_FORMAT,sizeof version) && memcmp(version,ATHENA_STATEB,sizeof version) &&
         memcmp(version,ATHENA_STATEA,sizeof version) &&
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
