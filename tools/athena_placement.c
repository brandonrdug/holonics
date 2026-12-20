/* Exterior course preparation. Read three counts from standard input
 * (places, records, forbidden joins), then one row per record
 * (source, request bytes, reply bytes) with source zero or one,
 * then each forbidden pair (previous row, next row). Emit original zero-based row numbers
 * in the new order. No teaching text or test outcomes enter here.
 * Place starts are floor(k * bytes / places), without line snapping.
 *
 * With --cuts the records stay in their original order. Permute
 * only the lengths of the places. Output their cumulative ends.
 * With --ascent allow only orders reachable from the original by
 * adjacent exchanges that never lose pairs. Both require zero bans. */
#include <ctype.h>
#include <string.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdckdint.h>
#include <limits.h>

/* The sum of the areas is at most the square of the total
 * number of bytes. Both that length and the number of crossings
 * have to fit in size_t before the search. */
typedef unsigned __int128 Wide;
typedef struct {
    size_t row, before, first, last, prefix, source;
} Record;
typedef struct { Wide pairs; size_t swaps; bool live; } Score;
typedef struct { Score a,b; } Ends;
typedef struct { size_t previous, next; } Ban;
typedef struct { size_t *first; Ban *ban; } Joins;
typedef struct {
    size_t length, places;
    const Record *text;
    const Wide *area;
    size_t low, high;
    bool ascent;
} Layout;

static void reject(const char *message) {
    fprintf(stderr,"athena_placement: %s\n",message);
    exit(1);
}

static int next(void) {
    int c;
    do c = getchar(); while (isspace(c));
    return c;
}

static size_t number(void) {
    int c = next();
    if (!isdigit(c)) reject("expected a nonnegative count");
    size_t n = 0;
    do {
        if (ckd_mul(&n,n,10) || ckd_add(&n,n,(unsigned)(c-'0'))) reject("large count");
        c = getchar();
    } while (isdigit(c));
    if (c != EOF && !isspace(c)) reject("expected a space");
    return n;
}

static size_t plus(size_t a, size_t b) {
    size_t c;
    if (ckd_add(&c,a,b)) reject("length overflow");
    return c;
}

static void *room(size_t n, size_t size) {
    void *p = calloc(n ? n : 1,size);
    if (!p) reject("insufficient working memory");
    return p;
}

/* The last byte before a cut m belongs to the unique place j
 * satisfying j*N < places*m <= (j+1)*N. A cut on the boundary
 * keeps no pairs. The number of ordered byte pairs staying in
 * one place is the product of the two visible lengths. */
static Wide visible(Layout t, Record v, size_t end) {
    size_t m = end-v.last;
    size_t j = (size_t)(((Wide)m*t.places-1)/t.length);
    size_t left = m-(size_t)((Wide)j*t.length/t.places);
    size_t right = (size_t)((Wide)(j+1)*t.length/t.places)-m;
    return (Wide)(left<v.first ? left:v.first)*(right<v.last ? right:v.last);
}

/* Only two rows change places in an adjacent exchange. Their
 * combined end does not depend on the earlier order. */
static Wide together(Layout t, Record first, Record second) {
    size_t end=first.prefix+second.prefix;
    return visible(t,first,end-second.first-second.last)+visible(t,second,end);
}

/* An interval has at most two partial records. The cursors follow
 * the byte positions of the two outer records. At the next row
 * they run back to the new starting position. */
static size_t covering(const Record *text, size_t i, size_t pos) {
    while (i && text[i-1].prefix>pos) i--;
    while (text[i].prefix<=pos) i++;
    return i;
}

static Wide partial(Record v, size_t begin, size_t end) {
    size_t cut = v.prefix-v.last;
    if (begin>=cut || end<=cut) return 0;
    size_t a=cut-begin, b=end-cut;
    return (Wide)(a<v.first ? a:v.first)*(b<v.last ? b:v.last);
}

static Wide gain(Layout *t, Record v, size_t end) {
    if (!t->text) return visible(*t,v,end);
    size_t begin=end-v.first;
    size_t i=t->low=covering(t->text,t->low,begin);
    size_t j=t->high=covering(t->text,t->high,end-1);
    Wide x=partial(t->text[i],begin,end);
    if (i<j) x+=partial(t->text[j],begin,end)+t->area[j]-t->area[i+1];
    return x;
}

/* The two alternatives differ only in their last source, hence
 * in the eligibility of the next join. The count of completed
 * records from each source determines both candidate row numbers. */
static bool allowed(Joins j, size_t previous, size_t row) {
    for (size_t z=j.first[row]; z; z=j.ban[z].next)
        if (j.ban[z].previous==previous) return false;
    return true;
}

static bool use_b(Ends e, size_t a, size_t b) {
    if (!e.a.live || !e.b.live) return e.b.live;
    if (e.a.pairs!=e.b.pairs) return e.b.pairs>e.a.pairs;
    if (e.a.swaps!=e.b.swaps) return e.b.swaps<e.a.swaps;
    return a<b;
}

enum { WIDTH=sizeof(size_t)*CHAR_BIT };
static Score extend(Ends e, Joins j, size_t a, size_t b, size_t row, size_t *trail, size_t bit) {
    if (j.first) {
        if (e.a.live && !allowed(j,a,row)) e.a.live=false;
        if (e.b.live && !allowed(j,b,row)) e.b.live=false;
    }
    if (!use_b(e,a,b)) return e.a;
    if (trail) trail[bit/WIDTH] |= (size_t)1<<(bit%WIDTH);
    return e.b;
}

static void arrange(Layout t, Record *a, size_t m, Record *b, size_t n, Joins bans) {
    size_t cells;
    if (ckd_mul(&cells,m,n)) reject("too many crossings");
    size_t words=cells/WIDTH+(cells%WIDTH!=0);
    size_t *left=room(words,sizeof *left), *up=room(words,sizeof *up);
    Ends *best=room(n+1,sizeof *best);
    for (size_t i=0; i<=m; i++) {
        size_t lo=0, hi=n;
        if (t.ascent && i) {
            /* The number of B rows preceding this A can move in
             * either direction as far as the first strict loss. */
            lo=hi=a[i].before;
            while (lo && together(t,a[i],b[lo])>=together(t,b[lo],a[i])) lo--;
            while (hi<n && together(t,b[hi+1],a[i])>=together(t,a[i],b[hi+1])) hi++;
        }
        for (size_t j=0; j<=n; j++) {
            if (!i && !j) continue;
            size_t end=a[i].prefix+b[j].prefix, bit=i && j ? (i-1)*n+j-1 : 0;
            Ends e={0};
            if (i && lo<=j && j<=hi) {
                e.a = (i==1 && !j) ? (Score){.live=true} :
                    extend(best[j],bans,a[i-1].row,b[j].row,a[i].row,j?left:NULL,bit);
                /* Every inversion relative to the old path is charged
                 * once, when its member of the first source arrives. */
                e.a.swaps+=j>a[i].before ? j-a[i].before : a[i].before-j;
                e.a.pairs+=gain(&t,a[i],end);
            }
            if (j) {
                e.b = (j==1 && !i) ? (Score){.live=true} :
                    extend(best[j-1],bans,a[i].row,b[j-1].row,b[j].row,i?up:NULL,bit);
                e.b.pairs+=gain(&t,b[j],end);
            }
            best[j]=e;
        }
    }
    if (!best[n].a.live && !best[n].b.live) reject("no allowed interleaving");
    size_t *order=room(m+n,sizeof *order), i=m, j=n;
    bool choose=use_b(best[n],a[m].row,b[n].row);
    while (i || j) {
        size_t k=i+j-1;
        order[k]=t.text ? a[i].prefix+b[j].prefix : choose ? b[j].row : a[i].row;
        bool prev=!i;
        if (i && j) {
            size_t bit=(i-1)*n+j-1;
            prev=(((choose?up:left)[bit/WIDTH]>>(bit%WIDTH))&1)!=0;
        }
        if (choose) j--; else i--;
        choose=prev;
    }
    for (size_t k=0;k<m+n;k++) printf("%zu\n",order[k]);
    free(order); free(best); free(left); free(up);
}

int main(int argc, char **argv) {
    bool cuts = argc==2 && !strcmp(argv[1],"--cuts");
    bool ascent = argc==2 && !strcmp(argv[1],"--ascent");
    if (!cuts && !ascent && argc!=1) reject("expected --cuts, --ascent or no arguments");
    size_t places=number(), count=number(), blocked=number(), total=0;
    if (!places || !count) reject("empty input");
    Record *text=room(count,sizeof *text);
    for (size_t i=0;i<count;i++) {
        size_t role=number(), q=number(), r=number();
        if (role>1 || !q || !r) reject("invalid record");
        total=plus(total,plus(q,r));
        text[i]=(Record){.row=i,.source=role,.first=q,.last=r,.prefix=total};
    }
    if ((cuts || ascent) && blocked) reject("banned joins require ordinary placement");
    Joins bans={0};
    if (blocked) {
        bans.first=room(count,sizeof *bans.first);
        bans.ban=room(plus(blocked,1),sizeof *bans.ban);
        for (size_t i=1;i<=blocked;i++) {
            size_t x=number(), y=number();
            if (x>=count || y>=count || x==y) reject("invalid join");
            bans.ban[i]=(Ban){x,bans.first[y]};
            bans.first[y]=i;
        }
    }
    if (next()!=EOF || ferror(stdin)) reject("extra or unread data");
    if (places>total) reject("more places than bytes");
    Wide *area=NULL;
    if (cuts) {
        area=room(plus(count,1),sizeof *area);
        for (size_t i=0;i<count;i++)
            area[i+1]=area[i]+(Wide)text[i].first*text[i].last;
    }
    Layout t={.length=total,.places=places,.text=cuts?text:NULL,.area=area,.ascent=ascent};
    size_t steps=cuts?places:count;
    Record *items[2];
    size_t n[2]={0,0}, totals[2]={0,0};
    for (size_t i=0;i<2;i++) items[i]=room(plus(steps,1),sizeof *text);
    size_t begin=0;
    for (size_t i=0;i<steps;i++) {
        Record v;
        if (cuts) {
            size_t end=(size_t)((Wide)(i+1)*total/places);
            v=(Record){.row=i,.source=(end-begin)>total/places,.first=end-begin};
            begin=end;
        } else v=text[i];
        size_t j=v.source;
        v.before=n[1-j];
        totals[j]+=v.first+v.last;
        v.prefix=totals[j];
        items[j][++n[j]]=v;
    }
    size_t a=n[0]>=n[1]?0:1;
    arrange(t,items[a],n[a],items[1-a],n[1-a],bans);
    free(bans.first); free(bans.ban);
    free(items[0]); free(items[1]); free(area); free(text);
    return fflush(stdout)!=0;
}
