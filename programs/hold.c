/* hold: a class held across a stretch (src/hold), on a world of two voices. Prints the lines reference/hold.py derives first. */
#include "holarchy/holarchy.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* A zero local count is distinct from a pooled rate. Require the
 * iterator and random access to agree before and after saving. */
static void members_check(const Hold *h) {
    FILE *file = tmpfile();
    if (!file) refuse("a hold check file");
    Hold restored;
    hold_init(&restored), hold_save(h,file), rewind(file), hold_load(&restored,file);
    if (fgetc(file) != EOF || restored.n_columns != h->n_columns || restored.n_cls != h->n_cls)
        refuse("an incomplete class table");
    fclose(file);
    for (size_t c = 0; c < h->n_cls; c++) {
        if (h->trans.total[c]!=restored.trans.total[c]) refuse("the number of transitions changed");
        size_t *out=nought(h->n_cls,sizeof *out);
        class_unfold(&restored.trans,c,out);
        for (size_t j=0;j<h->n_cls;j++) if (out[j]!=class_count(&h->trans,c,j))
            refuse("a class transition changed after loading");
        free(out);
        ClassCursor cursor = {0};
        size_t seen = 0;
        for (size_t x = 0; x < h->n_sym; x++) {
            size_t num, den, n, d;
            hold_ratio(h,c,x,&num,&den), hold_ratio(&restored,c,x,&n,&d);
            if (n != num || d != den || hold_pays(h,c,x) != hold_pays(&restored,c,x))
                refuse("a class changed its price");
            if (!hold_pays(h,c,x)) continue;
            Tilt t;
            if (!hold_member(&restored,c,&cursor,&t) || t.sym != x || t.num != num || t.den != den ||
                hold_full_bag(&restored,t) != hold_bag(h,c,x,0))
                refuse("an out of order class member");
            seen++;
        }
        if (seen != hold_members(h->cls+c)) refuse("a miscounted class");
    }
    hold_free(&restored);
}

/* A forecast across word boundaries and machine-word boundaries.
 * Only three historical places have both cues on the earlier side.
 * The later histories disagree, then agree on a more specific return. */
static void crossing_check(void) {
    enum { FILL, A, B, CUT, C, D, E, UNITS };
    size_t places = SPAN_PLACES+SPAN_PLACES+1;
    Hold h = {.span=3, .n_sym=UNITS, .here=places, .n_place=places+1};
    h.place = nought(h.n_place,sizeof *h.place);
    for (size_t p = 0; p < places; p++) {
        size_t *s = nought(8,sizeof *s);
        h.place[p] = (HoldPlace){s,8,8};
        s[4] = CUT;
        if (p%SPAN_PLACES == 0) {
            s[1] = A, s[3] = B;
            if (!p) s[2] = E;
            s[5] = C, s[6] = p ? D : E, s[7] = B;
        } else if (p == 1) s[2] = s[3] = A, s[5] = B;
    }
    size_t q[] = {A,B}, present[] = {C,D};
    hold_index(&h,0);
    for (size_t i = 0; i < 8; i++) hold_heed(&h,h.place[0].seq[i]);
    Crossing c = {0};
    hold_cross(&h,&c,q,1,CUT);
    if (c.n) refuse("a repeated cue counted twice");
    hold_cross(&h,&c,(size_t[]){B,A},2,CUT);
    if (c.n) refuse("a crossing in the opposite order");
    /* AB is shared three ways, AE and EB belong to the first
     * place alone. Pooling their common successor keeps the three
     * individual squares, so the seven shares never witness one
     * another just because they came from three cue pairs. */
    hold_cross(&h,&c,(size_t[]){A,E,B},3,CUT);
    if (c.n != 3 || c.site[0].weight != 7 || c.site[1].weight != 1 || c.site[2].weight != 1)
        refuse("a multiplied cue budget");
    hold_follow(&h,&c,NULL,0,NONE);
    if (c.active != 1 || c.arrivals[0].vote.mass != 9 || c.arrivals[0].vote.diagonal != 51)
        refuse("a lost witness diagonal");
    hold_cross(&h,&c,q,2,CUT);
    if (c.n != 3 || c.site[2].cut != (places-1)*h.past.stride+4) refuse("a misplaced crossing");
    const size_t *window;
    if (hold_window(&h,c.site,&window) != 3 || window[0] != CUT || window[2] != E || window[3] != B)
        refuse("an unwitnessed transition");
    size_t short_end = c.site[0].cut+2;
    if (hold_window(&h,&(Witness){.cut=short_end},&window) != 1 || window[0] != E || window[1] != B)
        refuse("a transition between unrelated intervals");
    hold_follow(&h,&c,NULL,0,NONE);
    if (c.total != 3 || c.depth != 1 || c.arrivals[0].unit != C) refuse("a missing first arrival");
    if (hold_beyond(&h,&c.site[0]) != E || hold_beyond(&h,&c.site[1]) != D) refuse("a mixed continuation");
    hold_follow(&h,&c,present,1,NONE);
    if (c.depth != 2 || c.total != 3 || !c.which[D] || c.arrivals[c.which[D]-1].seen != 2) refuse("an ordered arrival");
    hold_follow(&h,&c,present,1,D);
    if (c.total != 2 || c.depth != 3 || !c.which[B] || c.arrivals[c.which[B]-1].seen != 2) refuse("a lost boundary");
    hold_cross(&h,&c,q,2,CUT);
    hold_follow(&h,&c,present,2,NONE);
    if (c.total != 2 || c.depth != 3 || !c.which[B] || c.arrivals[c.which[B]-1].seen != 2) refuse("a changed replay");
    hold_follow(&h,&c,present,2,D);
    if (c.total) refuse("a location that paid twice");
    hold_cross(&h,&c,q,2,CUT);
    hold_follow(&h,&c,NULL,0,E);
    if (c.total) refuse("a place corroborated itself");
    crossing_free(&c), hold_free(&h);
}

/* Proportional reservoir across repeated bounded partitions: early domains keep their cumulative share
 * instead of being wiped by the latest partition, including across hold_save/hold_load. */
static void reservoir_check(void) {
    enum { LANES = 16, WIN = 16, ROOM = LANES * WIN };
    Hold h = {.n_sym = 12, .span = 4, .window = WIN, .whole = NONE};
    for (size_t part = 0; part < 16; part++) {
        size_t base = part < 8 ? 0 : 4;
        for (size_t k = 0; k < LANES; k++) {
            hold_enter(&h, k);
            for (size_t j = 0; j < WIN + 4; j++) hold_heed(&h, base + ((k + j) & 3)), h.heard++;
        }
        hold_enter(&h, 0);
        hold_partition(&h, LANES);
    }
    size_t dom[3] = {0}, total = 0;
    for (size_t p = LANES; p < h.n_place; p++)
        for (size_t j = 0; j < h.place[p].n; j++) dom[h.place[p].seq[j] / 4]++, total++;
    if (total > ROOM || dom[0] < 96 || dom[1] < 96) refuse("the reservoir lost an early domain");
    FILE *file = tmpfile();
    if (!file) refuse("a reservoir file");
    hold_save(&h, file), rewind(file), hold_load(&h, file);
    if (fgetc(file) != EOF || fclose(file)) refuse("a misplaced reservoir");
    h.window = WIN, h.whole = NONE;
    for (size_t part = 0; part < 16; part++) {
        for (size_t k = 0; k < LANES; k++) {
            hold_enter(&h, k);
            for (size_t j = 0; j < WIN + 4; j++) hold_heed(&h, 8 + ((k + j) & 3)), h.heard++;
        }
        hold_enter(&h, 0);
        hold_partition(&h, LANES);
    }
    dom[0] = dom[1] = dom[2] = total = 0;
    for (size_t p = LANES; p < h.n_place; p++)
        for (size_t j = 0; j < h.place[p].n; j++) dom[h.place[p].seq[j] / 4]++, total++;
    if (total > ROOM || dom[0] < 32 || dom[1] < 32 || dom[2] < 96) refuse("the reservoir drifted across reload");
    hold_free(&h);
}

/* A short header may survive a read-only inspection. Saving it
 * before the first cut must preserve the unknown origin. */
static void previous_check(void) {
    size_t head[]={9,0,0,0,32,0,1,2,0,0};
    Hold h={0};
    FILE *f=tmpfile();
    if (!f || fwrite(head,sizeof head,1,f)!=1) refuse("a legacy checkpoint");
    rewind(f), hold_load(&h,f);
    if (!h.old_header || h.part_heard!=NONE || h.heard!=32) refuse("an invented origin");
    rewind(f), hold_save(&h,f), rewind(f), hold_load(&h,f);
    if (h.old_header || h.part_heard!=NONE || fclose(f)) refuse("a disguised origin");
    hold_partition(&h,1);
    if (h.part_heard!=32) refuse("a missing fresh origin");
    hold_free(&h);
}

/* Reload while the live lane still contains a clipped batch.
 * Compare the archived intervals in order, including every unit. */
static void origin_check(size_t len) {
    enum { LANES=16, WIN=16 };
    Hold h[2]={{0}};
    for (size_t j=0;j<2;j++) {
        h[j]=(Hold){.n_sym=40,.span=4,.window=WIN,.whole=0};
        for (size_t i=0;i<2;i++) {
            if (i) hold_partition(h+j,LANES);
            for (size_t p=0;p<LANES;p++) {
                hold_enter(h+j,p);
                for (size_t t=0;t<len;t++) hold_hear(h+j,i);
            }
            hold_enter(h+j,0);
            if (j) {
                FILE *f=tmpfile();
                if (!f) refuse("a partition checkpoint");
                hold_save(h+j,f), rewind(f), hold_load(h+j,f);
                if (fgetc(f)!=EOF || fclose(f) || h[j].part_heard!=LANES*len*i)
                    refuse("a missing partition origin");
            }
        }
        hold_partition(h+j,LANES);
    }
    if (h[0].n_place!=h[1].n_place) refuse("different archive sizes");
    size_t count[2]={0};
    for (size_t p=LANES;p<h[0].n_place;p++) {
        HoldPlace a=h[0].place[p], b=h[1].place[p];
        if (!a.n || a.n!=b.n || memcmp(a.seq,b.seq,a.n*sizeof *a.seq)) refuse("a changed archived lane");
        for (size_t k=0;k<a.n;k++) count[a.seq[k]]++;
    }
    if (count[0]!=128 || count[1]!=128) refuse("a clipped admission");
    hold_free(h), hold_free(h+1);
}

/* Reuse a pair of lanes. A small third interval leaves some of the
 * earlier one intact without joining either sequence to the other. */
static void partition_check(void) {
    Hold h = {.n_sym=8, .span=2, .window=3};
    for (size_t k = 0; k < 2; k++) {
        hold_enter(&h,k);
        for (size_t j = 0; j < 4; j++) hold_heed(&h,4*k+j);
    }
    hold_partition(&h,2);
    if (h.n_seq || h.n_place != 4 || h.place[2].n != 3 || h.place[2].seq[0] != 1 ||
        h.place[3].n != 3 || h.place[3].seq[0] != 5) refuse("a lost interval");
    hold_heed(&h,0), hold_partition(&h,2);
    if (h.n_place != 5 || h.place[2].n != 1 || h.place[3].n != 3 ||
        h.place[4].n != 2 || h.place[4].seq[0] != 6) refuse("an unbounded interval");
    FILE *file = tmpfile();
    if (!file) refuse("an interval file");
    hold_save(&h,file), rewind(file), hold_load(&h,file);
    if (fgetc(file) != EOF || fclose(file)) refuse("a misplaced interval");
    hold_index(&h,0);
    if (h.n_place != 5 || h.past.start[h.n_sym] != 6 || h.past.at[0] != 2*h.past.stride ||
        h.past.at[1] != 3*h.past.stride) refuse("a gap closed across a save");
    hold_free(&h);
}

/* A repeated unit with two known departures in the first place
 * and one in the second. A longer run arrives at the second age.
 * A run cut off by the question has survived once, but its next
 * decision cannot be read, even after the question is appended. */
static void duration_check(void) {
    Hold h = {.span=3,.n_sym=2};
    const char *at[] = {"1110110110","01101110","0111"};
    for (size_t p = 0; p < 3; p++) {
        hold_enter(&h,p);
        for (const char *s = at[p]; *s; s++) hold_heed(&h,*s == '1');
    }
    size_t end = h.n_seq;
    hold_heed(&h,0);
    hold_index(&h,end);
    hold_heed(&h,1);
    const Departures *first = hold_duration(&h,1,1), *second = hold_duration(&h,1,2);
    if (!first || first->trials != 5 || first->exits != 3 || first->diagonal != 5 ||
        !second || second->trials != 1 || second->exits != 1 || second->diagonal != 1)
        refuse("a repeated unit crossed its history");
    hold_index(&h,end+1);
    second = hold_duration(&h,1,2);
    if (!second || second->trials != 2 || second->exits != 2 || second->diagonal != 2)
        refuse("a departure invisible after hearing it");
    hold_unindex(&h);
    if (hold_duration(&h,1,1)) refuse("a duration outlived its index");
    hold_free(&h);
}

/* Two cues travel in exactly the same earlier and later passages.
 * Include a partial last word of the bit set and let one place
 * revisit the same boundary with the opposite following event. */
static void returns_check(void) {
    enum { FILL, EDGE, MARK, A, B, OTHER, UNITS };
    const size_t n = SPAN_PLACES+5, positive = n/4;
    Hold h = {.span=4,.n_sym=UNITS};
    for (size_t i = 0; i < n; i++) {
        hold_enter(&h,i);
        for (size_t j = 0; j < 12; j++) hold_heed(&h,FILL);
        hold_heed(&h,i < positive ? A : FILL);
        hold_heed(&h,i < positive ? B : FILL);
        hold_heed(&h,EDGE), hold_heed(&h,MARK), hold_heed(&h,EDGE);
        hold_heed(&h,i < positive ? A : OTHER);
        hold_heed(&h,i < positive ? B : OTHER);
        if (i == n-1) {
            hold_heed(&h,EDGE),hold_heed(&h,MARK),hold_heed(&h,EDGE);
            hold_heed(&h,A),hold_heed(&h,B);
        }
    }
    size_t split = h.n_seq;
    hold_heed(&h,EDGE), hold_heed(&h,MARK), hold_heed(&h,EDGE), hold_heed(&h,A);
    hold_index(&h,split);
    const size_t q[] = {A,B,B,EDGE,MARK};
    Preserved kept[5];
    size_t s = n*positive, charge = (positive-1)*n-positive*positive;
    if (hold_returns(&h,q,5,EDGE,s,kept)!=2 || kept[0].unit != B || kept[1].unit != A)
        refuse("a missing responsive cue");
    if (kept[0].mass != s/2 || kept[1].mass != s/2)
        refuse("one direction charged twice");
    if (hold_returns(&h,q,5,EDGE,2,kept)!=2 || kept[0].mass!=1 || kept[1].mass!=1)
        refuse("a grant that already fits was discounted");
    if (hold_returns(&h,q,5,EDGE,1,kept)) refuse("an empty credit booked as a return");
    if (hold_returns(&h,(size_t[]){A,EDGE,MARK},3,EDGE,s,kept)!=1 || kept[0].mass != charge)
        refuse("a lone direction underpaid");
    if (hold_returns(&h,(size_t[]){B,EDGE,OTHER},3,EDGE,s,kept) ||
        hold_returns(&h,q,3,EDGE,s,kept) || hold_returns(&h,q,5,MARK,s,kept))
        refuse("an unmatched return");
    hold_free(&h);

    /* Direct projection from the original products. Test the
     * comparison of fractional parts without rounding a rate. */
    for (size_t a = 0; a <= 8; a++)
        for (size_t b = 0; b <= 8; b++)
            for (size_t c = 0; c <= 8; c++)
                for (size_t d = 0; d <= 8; d++) {
                    size_t t = a+b+c+d, earlier = a+b, later = a+c;
                    for (size_t z = 0; z <= 15; z++) {
                        size_t want = a*d > b*c+t ? z*(a*d-b*c-t)/(earlier*t) : 0;
                        if (hold_preserved(t,earlier,later,a,z) != want)
                            refuse("a displaced return budget");
                    }
                }
    if (hold_preserved(NONE,NONE-1,NONE-1,NONE-1,NONE) ||
        hold_preserved(NONE,2,2,2,NONE) != NONE/2-2) refuse("a full-width trade");
}

/* The input alphabets and the output names have separate
 * coordinates. Withhold both orders. */
enum Fixture { ORDINARY, REVERSED, SINGLE, PRESENT, CONFLICT, TAIL, PARTIAL_MARK, FOLDED, INCIDENTAL,
               EXACT_ROOM, ONE_SHORT, NO_TIME };

static Completion complete(enum Fixture trial) {
    enum { N = 5, FIRST = N+N, MARK = FIRST+N+N-1, EDGE, STOP, OTHER, FILL, ALL };
    const size_t names[] = {2,7,5,4,8,0,6,1,3};
    Hold h = {.span=trial==NO_TIME ? 3 : trial>=EXACT_ROOM ? 4 : 32, .n_sym=ALL};
    size_t seen = 0;
    for (size_t pass = 0; pass < 4; pass++) {
        if (trial != SINGLE) hold_enter(&h,pass);
        for (size_t j = 0; j < N*N; j++) {
            size_t k = trial == REVERSED ? N*N-j-1 : j;
            /* Finish each place on the same interior cell. All four
             * places see its answer, only the first sees its mark. */
            if (trial == PARTIAL_MARK) k = (j+N*N/2+1)%(N*N);
            size_t a = k/N, b = k%N;
            if ((a == 1 && b == 2 && trial != PRESENT) || (a == 2 && b == 1)) continue;
            size_t y = trial == FOLDED ? (a+b)%N : trial == INCIDENTAL ? a : a+b;
            if (trial == CONFLICT && !pass && !k) y++;
            size_t v[] = {a, b+N, MARK, EDGE, FIRST+names[y], trial == TAIL && !pass && k == 1 ? OTHER : STOP};
            bool censored = trial == PARTIAL_MARK && pass && j+1 == N*N;
            size_t length = sizeof v/sizeof *v - censored;
            for (size_t i = 0; i < length; i++) hold_heed(&h,v[i]);
            seen += length;
            if (censored) continue;
            if (trial < EXACT_ROOM) for (size_t i = 0; i < N*N*N; i++) hold_heed(&h,FILL);
        }
    }
    if (trial >= EXACT_ROOM) {
        /* Two input alphabets, nine output names and two cells
         * withheld. The chart is wider than the time window. */
        size_t width = FIRST + sizeof names/sizeof *names;
        size_t room = width*width*(N*N-2);
        for (size_t i = seen; i < room-(trial==ONE_SHORT); i++) hold_heed(&h,FILL);
    }
    hold_index(&h,h.n_seq);
    size_t q[] = {1,N+2,MARK};
    Completion c = hold_complete(&h,q,3,EDGE);
    if (c.tests && (c.unit != FIRST+names[3] || (c.endings && c.boundary != STOP))) refuse("a displaced name or boundary");
    hold_free(&h);
    return c;
}

static void completion_check(void) {
    Completion a = complete(ORDINARY), b = complete(REVERSED), c = complete(TAIL);
    if (a.tests <= 1 || a.endings != a.tests || b.tests != a.tests || b.endings != a.endings ||
        c.tests != a.tests || c.endings) refuse("the witnessed frame depended on order or gave a disputed ending");
    Completion partial = complete(PARTIAL_MARK);
    if (partial.tests != a.tests || partial.endings+1 != a.tests)
        refuse("a missing ending was counted as confirmation or disagreement");
    if (complete(SINGLE).tests || complete(PRESENT).tests || complete(CONFLICT).tests ||
        complete(FOLDED).tests || complete(INCIDENTAL).tests) refuse("a frame without independent support");
    Completion exact = complete(EXACT_ROOM);
    if (exact.tests != a.tests || exact.endings != a.endings ||
        complete(ONE_SHORT).tests || complete(NO_TIME).tests) refuse("a frame charged to the wrong dimension");
}

/* Recompute the average at a crossing after each possible
 * withdrawal, without the compressed test. */
static void contact_check(void) {
    for (size_t number = 1; number < 4096; number++) {
        size_t v[4], n = number, kinds = 0;
        ContactCounts a = {0};
        for (size_t i = 0; i < 4; i++) {
            v[i] = n%8, n /= 8;
            a.total += v[i], a.squares += v[i]*v[i], kinds += v[i] != 0;
            if (v[i] > a.most) a.most = v[i];
        }
        size_t d = contact_degree(a);
        if (!d || d>kinds || d*a.squares>a.total*a.total || (d+1)*a.squares<=a.total*a.total)
            refuse("an invalid effective degree");
        for (size_t i = 0; i < 4; i++) {
            bool kept = contact_kept(a,v[i]);
            if (v[i]*d >= 2*a.total && !kept) refuse("a lost strong edge");
            if (!kept || kinds==1) continue;
            for (size_t j = 0; j < 4; j++) {
                if (!v[j]) continue;
                v[j]--;
                size_t square = 0;
                for (size_t k = 0; k < 4; k++) square += v[k]*v[k];
                if (v[i]*(a.total-1) <= square) refuse("a contact lost on withdrawal");
                v[j]++;
            }
        }
    }
}

/* A literal deletion at every slot. The vote from an untested
 * column must not pay for its own label. */
static void role_check(void) {
    size_t one = (size_t)1 << HOLD_FRACTION;
    for (size_t table = 0; table < 4096; table++) {
        size_t n = table, f[4], g[4], total = 0, hits = 0, unique = 0, occupied = 0;
        Junction j = {0};
        for (size_t i = 0; i < 4; i++) {
            f[i] = n%8, n /= 8;
            g[i] = f[i]+i, total += g[i], j.out.total += f[i];
            if (f[i]) occupied += g[i];
            if (f[i]==1) unique += g[i];
            if (f[i]>1) hits += f[i];
        }
        contact_rates(&j,total,occupied,hits,unique);
        size_t truth = 0, expected = 0, all = 0;
        for (size_t i = 0; i < 4; i++) {
            if (!f[i]) continue;
            size_t times = f[i];
            f[i]--, g[i]--;
            for (size_t k = 0; k < 4; k++) {
                if (f[k]) expected += times*g[k];
                if (f[i]) truth += times*g[k];
                all += times*g[k];
            }
            f[i]++, g[i]++;
        }
        if (truth != (total-1)*hits || expected+hits+unique != occupied*j.out.total)
            refuse("a role counted its withheld crossing");
        size_t yes = one, no = one;
        if (truth > expected) {
            yes = 2*truth*one/(truth+expected);
            no = (2*all-truth-expected)*one/(2*(all-expected));
        }
        if (yes!=j.accepted || no!=j.refused || no<one/2 || yes>2*one)
            refuse("an incorrect flank price");
    }
}

/* The end of a place contributes no adjacent pair. An apparent
 * continuation inside a supplied question has no right to vote.
 * Two visits in one place give no independent pair by themselves. */
static void phrase_check(void) {
    enum { Z, A, B, X, Y, K };
    size_t data[][6] = {{A,B,X,A,B,X},{A,B,X},{A,B,Y},{Z,Z,Z,Z,Z,Z}};
    size_t length[] = {6,3,3,6};
    Hold h = {.span=3,.n_sym=K,.n_place=5,.here=4,.n_seq=3};
    h.place = nought(5,sizeof *h.place);
    h.seq = nought(3,sizeof *h.seq);
    memcpy(h.seq,data[2],3*sizeof *h.seq);
    for (size_t i = 0; i < 4; i++) {
        size_t n = length[i];
        h.place[i] = (HoldPlace){nought(n,sizeof *h.seq),n,n};
        memcpy(h.place[i].seq,data[i],n*sizeof *h.seq);
    }
    Phrase p = {0};
    for (size_t i = 0; i < 2; i++) {
        hold_index(&h,0), hold_interfaces(&h);
        const Junction *j = h.past.sides.joint;
        if (!j || j[A].in.total!=1 || j[B].out.total!=4 || j[B].out.squares!=10 ||
            !j[B].bit || !(j[A].right & j[B].bit) || !(j[X].left & j[B].bit) ||
            (j[Y].right & j[A].bit) || hold_wall(&h,A,B))
            refuse("an interface outside its history");
        hold_phrase(&h,&p,data[1],1,B);
        if (p.n!=2 || p.matched!=4 || !p.which[X] || !p.which[Y] ||
            p.word[p.which[X]-1].pairs!=4 || p.word[p.which[Y]-1].pairs)
            refuse("a phrase admitted its own evidence");
        hold_phrase(&h,&p,data[0],2,NONE);
        if (p.matched!=4) refuse("an already closed prefix differs");
        phrase_free(&p);
    }
    hold_free(&h);
}

/* Include every support inside an octet and both sides of
 * more than one machine-word boundary. Compare two successive
 * aggregations with a direct enumeration in the original rows. */
static void columns_check(void) {
    enum { SOURCES = 256, TARGETS = 7, MAX = 3*SPAN_PLACES+1 };
    const size_t sizes[] = {1,7,8,SPAN_PLACES-1,SPAN_PLACES,SPAN_PLACES+1,
                            2*SPAN_PLACES-1,2*SPAN_PLACES,2*SPAN_PLACES+1,MAX};
    for (size_t j = 0; j < sizeof sizes/sizeof *sizes; j++) {
        ClassRows a,b,c;
        size_t k = sizes[j], total=0, direct=0, present=0;
        size_t expected[TARGETS][MAX] = {0}, weight[MAX];
        class_rows(&a,SOURCES,k), class_rows(&b,TARGETS,k), class_rows(&c,1,k);
        for (size_t i = 0; i < k; i++) weight[i] = (65536*(i+1))/k;
        for (size_t x = 0; x < SOURCES; x++) for (size_t i = k; i--;) {
            if (((x>>(i%8))&1) && (i<8 || (x+i)%5==1)) {
                class_mark(&a,x,i);
                class_mark(&a,x,i);
                present++;
            }
        }
        class_pack(&a);
        if (a.used!=present) refuse("a duplicated column");
        for (size_t x = 0; x < SOURCES; x++) {
            size_t mass=0, value=0;
            for (size_t i = 0; i < k; i++) {
                size_t n = ((x>>(i%8))&1) && (i<8 || (x+i)%5==1) ? 1+(x*i+3*i)%7 : 0;
                for (size_t h=0; h<n; h++) class_add(&a,x,i);
                if (class_count(&a,x,i)!=n) refuse("a changed class count");
                mass+=n, value+=n*weight[i], expected[x%TARGETS][i]+=n;
            }
            size_t row[MAX+1];
            for (size_t i=0; i<=k; i++) row[i]=NONE;
            class_unfold(&a,x,row);
            for (size_t i=0; i<k; i++)
                if (row[i]!=class_count(&a,x,i)) refuse("a stale transition");
            if (row[k]!=NONE) refuse("an expansion beyond the receiving row");
            if (mass!=a.total[x] || value!=class_read(&a,x,weight)) refuse("a changed column sum");
            total+=mass, direct+=value;
            class_merge(&b,x%TARGETS,&a,x);
        }
        class_pack(&b);
        for (size_t x = SOURCES; x--;) class_merge(&b,x%TARGETS,&a,x);
        for (size_t x = 0; x < TARGETS; x++) {
            for (size_t i = 0; i < k; i++)
                if (class_count(&b,x,i)!=expected[x][i]) refuse("a shifted column");
            class_merge(&c,0,&b,x);
        }
        class_pack(&c);
        for (size_t x = 0; x < TARGETS; x++) class_merge(&c,0,&b,x);
        if (c.total[0]!=total || class_read(&c,0,weight)!=direct) refuse("a changed weighted population");
        class_release(&a), class_release(&b), class_release(&c);
    }
}

/* The inputs here are ordinary dense counts. Do not assume
 * the spelling table represents a zero with a stored column. */
static void fixture(Locale *r, size_t n, const size_t counts[][2]) {
    r->classes = 2;
    r->distinct = nought(2,sizeof *r->distinct);
    class_rows(&r->units,n,2);
    for (size_t i = 0; i < n; i++) for (size_t j = 0; j < 2; j++)
        if (counts[i][j]) class_mark(&r->units,i,j), r->distinct[j]++;
    class_pack(&r->units);
    for (size_t i = 0; i < n; i++) for (size_t j = 0; j < 2; j++)
        for (size_t x = 0; x < counts[i][j]; x++) class_add(&r->units,i,j);
}

/* Compare the compact prefix table to every terminal under
 * every prefix. Include singleton supports, internal terminals
 * and paths with a common nonempty prefix. */
static void prefix_check(void) {
    /* A short suffix at many different places can take the raw
     * count past the contact limit before the complete spans do. */
    size_t lengths[] = {0, (size_t)1 << (SPAN_PLACES >> 1)};
    Hold large = {.n_sym=1, .span=1, .past.start=lengths};
    hold_locale(&large);
    if (large.past.locale) refuse("a table without its contacts");
    enum { N=8 };
    Level l = {0};
    Holarchy h = {.lv=&l};
    size_t node[N];
    l.n_units=N, l.unit_node=node;
    runs_init(&l.runs,NONE);
    for (size_t i=0; i<N; i++) {
        size_t x = runs_child(&l.runs,0,N,NONE);
        for (size_t k=i+1; k; k>>=1) x = runs_child(&l.runs,x,k%2,NONE);
        node[i] = x, l.runs.node[x].n=i;
    }
    for (size_t live=1; live<(1<<N); live++) {
        Hold *t = &h.hold;
        t->n_sym=N;
        Locale *r = t->past.locale = nought(1,sizeof *r);
        size_t counts[N][2]={0};
        for (size_t i=0; i<N; i++) if ((live>>i)&1) {
            counts[i][0]=i+1, counts[i][1]=3*i;
        }
        fixture(r,N,counts);
        locale_index(&h);
        size_t code[1<<N] = {0}, count=0;
        for (size_t x=0; x<l.runs.n_nodes; x++) {
            size_t a=0,b=0,mask=0;
            for (size_t i=0; i<N; i++) if ((live>>i)&1) {
                size_t at=node[i];
                while (at!=NONE && at!=x) at=l.runs.node[at].parent;
                if (at==NONE) continue;
                a+=i+1, b+=3*i, mask|=(size_t)1<<i;
            }
            if (!mask) {
                if (r->row[x]) refuse("an occupied absent prefix");
                continue;
            }
            if (!code[mask]) code[mask]=r->row[x],count++;
            size_t row=r->row[x]-r->row[0];
            if (code[mask]!=r->row[x] || row>=r->rows ||
                class_count(&r->through,row,0)!=a || class_count(&r->through,row,1)!=b ||
                r->through.total[row]!=a+b)
                refuse("a changed prefix population");
        }
        if (count!=r->rows) refuse("duplicate prefix populations");
        hold_unindex(t);
    }
    runs_free(&l.runs);
}

/* A symbol can continue a word without ever beginning one. The
 * first use of that symbol as a start during an unrelated question
 * must not change the offers on this prefix. Include a common edge
 * and test with and without a terminal on the prefix itself. */
static void interior_check(bool terminal) {
    enum { COMMON=2, START=4, INSIDE=5, PORTS=6, WORDS=4 };
    Run place = {0};
    size_t node[WORDS];
    Level l = {.places=&place,.n_units=WORDS,.unit_node=node};
    Holarchy h = {.lv=&l};
    runs_init(&l.runs,NONE);
    node[3] = place.at = runs_child(&l.runs,0,START,terminal ? 3 : NONE);
    node[0] = runs_child(&l.runs,place.at,INSIDE,0);
    node[1] = runs_child(&l.runs,place.at,COMMON,1);
    node[2] = runs_child(&l.runs,0,COMMON,2);
    Hold *t = &h.hold;
    t->n_sym = WORDS;
    Locale *r = t->past.locale = nought(1,sizeof *r);
    size_t counts[][2] = {{2,1},{1,2},{0,2},{2,2}};
    if (!terminal) counts[3][0]=counts[3][1]=0;
    fixture(r,WORDS,counts);
    locale_index(&h);
    Crossing *c = &h.crossing;
    c->weights = nought(2,sizeof *c->weights);
    c->deficit = nought(3,sizeof *c->deficit);
    c->observations = 2;
    c->deficit[1] = c->deficit[2] = (HOLD_FRACTION+1)<<HOLD_FRACTION;
    locale_read(t,c);
    l.m.port_of_len = PORTS, l.m.wave = (size_t)1<<32;
    size_t saved[PORTS];
    const size_t *first = locale_offer(&h,NONE);
    if (!first || first[INSIDE] == (size_t)1<<HOLD_FRACTION) refuse("an unpriced interior");
    memcpy(saved,first,sizeof saved);
    (void)runs_child(&l.runs,0,INSIDE,NONE);
    const size_t *again = locale_offer(&h,NONE);
    if (!again || memcmp(saved,again,sizeof saved)) refuse("a question changed an older path");
    /* At first contact wrote has not yet been filled. After one
     * closure its initial two cells duplicate the prompt. */
    crossing_free(c);
    size_t seq[]={0,0,1,2};
    t->seq=seq, t->n_seq=2, t->span=4;
    h.wrote_from=7;
    (void)locale_offer(&h,NONE);
    if (c->observations!=2 || c->followed) refuse("a previous prompt survived");
    h.wrote=seq, h.wrote_from=2, h.n_wrote=3;
    (void)locale_offer(&h,NONE), (void)locale_offer(&h,NONE);
    if (c->observations!=3 || c->followed!=1) refuse("a repeated question");
    h.n_wrote++;
    (void)locale_offer(&h,NONE);
    if (c->observations!=4 || c->followed!=2) refuse("a lost reply");
    size_t seq2[]={0,0,1,2,0};
    h.wrote=seq2, h.n_wrote=5, h.free_write=true;
    (void)locale_offer(&h,NONE);
    h.free_write=false;
    if (c->observations!=4 || c->followed!=3) refuse("free_write observed self-emitted unit");
    crossing_free(c), hold_unindex(t), runs_free(&l.runs);
}

/* Splitting a prompt's deficit in half preserves the exact initial
 * posterior while retaining an undecayed external anchor against
 * self-generated reply drift. */
static void prompt_anchor_check(void) {
    Hold t = {.n_sym=2, .span=4};
    Locale *r = t.past.locale = nought(1,sizeof *r);
    size_t counts[][2] = {{8,1},{1,8}};
    fixture(r,2,counts);
    r->total = nought(3,sizeof *r->total);
    r->total[0] = 9, r->total[1] = 9, r->total[2] = 18;
    Crossing plain = {0}, split = {0};
    plain.deficit = nought(3,sizeof *plain.deficit);
    plain.residue = nought(3,sizeof *plain.residue);
    plain.weights = nought(2,sizeof *plain.weights);
    split.deficit = nought(3,sizeof *split.deficit);
    split.prompt = nought(3,sizeof *split.prompt);
    split.residue = nought(3,sizeof *split.residue);
    split.weights = nought(2,sizeof *split.weights);
    for (size_t j = 0; j < 4; j++) locale_observe(&t,&plain,0), locale_observe(&t,&split,0);
    for (size_t i = 0; i < 3; i++) split.prompt[i] = split.deficit[i] >> 1, split.deficit[i] -= split.prompt[i];
    locale_read(&t,&plain), locale_read(&t,&split);
    if (plain.weights[0] != split.weights[0] || plain.weights[1] != split.weights[1] ||
        plain.ground != split.ground || plain.stake != split.stake || plain.earned != split.earned)
        refuse("a split prompt anchor changed the initial posterior");
    size_t anchor[3];
    memcpy(anchor,split.prompt,sizeof anchor);
    for (size_t j = 0; j < 3; j++) locale_observe(&t,&plain,1), locale_observe(&t,&split,1);
    locale_read(&t,&plain), locale_read(&t,&split);
    if (memcmp(anchor,split.prompt,sizeof anchor)) refuse("reply observations decayed the prompt anchor");
    if (split.weights[0] <= plain.weights[0]) refuse("the prompt anchor failed to resist reply drift");
    crossing_free(&plain), crossing_free(&split), hold_unindex(&t);
}

int main(int argc, char **argv) {
    columns_check();
    contact_check(), role_check(), phrase_check(), prefix_check(), interior_check(false), interior_check(true), prompt_anchor_check();
    crossing_check(), partition_check(), reservoir_check(), previous_check(), origin_check(32), origin_check(40);
    duration_check(), returns_check(), completion_check();
    Card *card = NULL; /* card=here: the processor standing in for the card; card: the card */
    for (int i = 1; i < argc; i++)
        if (!strcmp(argv[i], "card=here")) card = card_here();
        else if (!strcmp(argv[i], "card")) {
            const char *why = "";
            if (!(card = card_open(&why))) fprintf(stderr, "hold: no card: %s\n", why), exit(1);
        }
    size_t lo = 1, hi = 1, n = 0, *seq = calloc(64 * 64, sizeof *seq);
    while (hi < 64 * 64) { /* neighbouring Fibonacci numbers: a golden-section rotor, with no short period */
        size_t c = lo + hi;
        lo = hi, hi = c;
    }
    for (size_t b = 0; b < 64; b++) /* two voices in runs of three paragraphs of 64 symbols: a voice's own symbols between shared ones */
        for (size_t i = 0; i < 64; i++) {
            size_t g = (64 * b + i) * lo / hi, v = b / 3 % 2;
            seq[n++] = g % 3 == 0 ? 12 + g % 4 : 6 * v + g % 6;
        }
    Hold h;
    Simplex m;
    hold_init(&h), simplex_init(&m, NULL), h.crew = crew_open(0); /* every core, a span on each: the same lines as one */
    hold_card(&h, card);                                          /* or the card's lanes: the same lines again */
    for (size_t i = 0; i < n; i++) hold_hear(&h, seq[i]), (void)simplex_step(&m, seq[i]);
    printf("hold heard=%zu span=%zu classes=%zu surplus=%zu trans=", n, h.span, h.n_cls, h.surplus >> 16);
    for (size_t c = 0; c < h.n_cls; c++)
        for (size_t d = 0; d < h.n_cls; d++) printf("%s%zu", d ? " " : c ? "," : "", class_count(&h.trans,c,d));
    printf("\nhold tilts=");
    const size_t shown[3] = {1, 7, 12};
    for (size_t c = 0; c < h.n_cls; c++)
        for (size_t k = 0; k < 3; k++) {
            size_t num, den;
            hold_ratio(&h, c, shown[k], &num, &den);
            printf("%s%zu:%zu/%zu", k ? " " : c ? " | " : "", shown[k], num, den);
        }
    size_t held = hold_begin(&h, seq + n - h.span, h.span);
    members_check(&h);
    printf(" begin=%zu write=%zu", held, held);
    for (size_t k = 0; k < 15; k++) held = hold_next(&h, &m, held), printf("%zu", held);
    printf("\n");
    Crew *crew = h.crew;
    hold_free(&h), hold_init(&h), h.crew = crew, hold_card(&h, card); /* the same world as three places heard at once */
    size_t third = n / 3, from[4] = {0, third, third << 1, n};
    for (size_t t = 0; t < n - (third << 1); t++)
        for (size_t k = 0; k < 3; k++)
            if (from[k] + t < from[k + 1]) hold_enter(&h, k), hold_hear(&h, seq[from[k] + t]);
    printf("hold places=3 span=%zu classes=%zu surplus=%zu trans=", h.span, h.n_cls, h.surplus >> 16);
    for (size_t c = 0; c < h.n_cls; c++)
        for (size_t d = 0; d < h.n_cls; d++) printf("%s%zu", d ? " " : c ? "," : "", class_count(&h.trans,c,d));
    printf("\n");
    members_check(&h);
    crew_close(h.crew), hold_free(&h), simplex_free(&m), free(seq);
    card_close(card);
    return 0;
}
