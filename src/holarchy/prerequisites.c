/* Compression on an earlier configuration. The alternatives are a
 * constant Bernoulli table, one earlier bit and two earlier bits. */
#include "holarchy/prerequisites.h"

void recent_install(Recent *r, Receipt *heard, size_t n) {
    if (!n) return;
    r->tick = hold_sum(r->tick,1,"a local return history");
    size_t need = hold_sum(r->n,n,"a simultaneous field");
    r->at = room_for(r->at,&r->cap,need,sizeof *r->at);
    for (size_t j = 1; j < n; j++) {
        Receipt a = heard[j];
        size_t k = j;
        while (k && heard[k-1].address > a.address) heard[k] = heard[k-1], k--;
        heard[k] = a;
    }
    /* The clock counts whole turns. Keep the most recent observation
     * at each address in the last bitlength(t) turns, newest first.
     * An absent target's last turn is strictly older than every entry.
     * Exchanging two members of a simultaneous turn changes nothing. */
    size_t oldest = r->tick-hold_places(r->tick);
    memmove(r->at+n,r->at,r->n*sizeof *r->at);
    bf_clear(&r->spare);
    for (size_t j = 0; j < n; j++) {
        size_t x = heard[j].address, y = heard[j].value;
        if (x == NONE || y > 1 || (j && heard[j-1].address == x)) refuse("an ambiguous return");
        r->at[j] = (Observation){x,r->tick};
        if (y) bf_set(&r->spare,j);
    }
    size_t end = n;
    for (size_t i = 0; i < r->n; i++) {
        Observation a = r->at[n+i];
        if (a.tick <= oldest) break;
        size_t j = 0;
        while (j < n && heard[j].address < a.address) j++;
        if (j < n && heard[j].address == a.address) continue;
        r->at[end] = a;
        if (bf_has(&r->bits,i)) bf_set(&r->spare,end);
        end++;
    }
    BitField swap = r->bits;
    r->bits = r->spare, r->spare = swap, r->n = end;
}

void recent_free(Recent *r) {
    free(r->at), bf_free(&r->bits), bf_free(&r->spare);
    *r = (Recent){0};
}

enum { TWO_OUTCOMES = 1+1 };
typedef struct Alternatives {
    Tube plain, by[TWO_OUTCOMES*TWO_OUTCOMES];
    size_t direct, detail;
} Alternatives;

/* The price of a sequence is invariant under permutation of the same
 * receipts. The total term visits each n once and each outcome term
 * visits each of its counts once, even with rounded logarithms. */
static size_t pay(Tube *t, size_t y) {
    size_t n = hold_sum(t->carried,t->missed,"binary arrivals");
    size_t *count = y ? &t->carried : &t->missed;
    return hold_lg(hold_sum(n,TWO_OUTCOMES,"the next return")) - hold_lg(++*count);
}

static size_t address(Runs *tree, size_t parent, size_t x, bool learn) {
    return learn ? runs_child(tree,parent,x,NONE) : runs_find(tree,parent,x);
}

/* Charge one place for the arity and twice the binary width of each
 * positive address. Use the lower address first in a pair. */
static size_t fee(size_t i, size_t j) {
    size_t length = hold_places(i+1) + (j == NONE ? 0 : hold_places(j+1));
    return (1 + length + length) << HOLD_FRACTION;
}

static void compare(Prerequisites *law, size_t node, size_t i, size_t j, size_t state,
                    size_t y, Condition *best) {
    bool learn = y != NONE;
    Runs *tree = &law->index;
    size_t at = address(tree,node,j,learn);
    if (at == NONE) return;
    if (tree->node[at].n == NONE) {
        if (!learn) return;
        law->table = nought_for(law->table,&law->cap,law->n+1,sizeof *law->table);
        tree->node[at].n = law->n++;
    }
    Alternatives *a = law->table + tree->node[at].n;
    Tube *t = a->by+state;
    size_t cost = hold_sum(a->detail,fee(i,j),"an earlier observation");
    if (a->direct > cost) {
        size_t gain = a->direct-cost;
        size_t n = t->carried+t->missed;
        /* No recommendation from an unconfirmed cell. Resolve equal
         * savings by the addresses, independently of update order. */
        if ((gain > best->gain || (gain == best->gain && (i < best->first ||
             (i == best->first && j < best->second)))) && n > hold_places(n)) {
            bool take = t->carried > t->missed && t->carried-t->missed > hold_places(n);
            *best = (Condition){{exposure_rate(t->carried,n),take},gain,i,j};
        }
    }
    if (learn) {
        a->direct = hold_sum(a->direct,pay(&a->plain,y),"a direct reading");
        a->detail = hold_sum(a->detail,pay(t,y),"a conditional reading");
    }
}

Condition prerequisite(Prerequisites *law, const Recent *r, size_t target, size_t world) {
    if (target == NONE || (world != NONE && world > 1)) refuse("a binary return address");
    Condition best = {.first=NONE,.second=NONE};
    bool learn = world != NONE;
    /* A return defines the origin of its own next interval. An address
     * from an older turn, or from the same turn as that origin, cannot
     * have reported on the new one. No external boundary is supplied. */
    size_t end = r->n;
    if (!law->continuous) for (size_t a = 0; a < r->n; a++) if (r->at[a].address == target) {
        end = a;
        while (end && r->at[end-1].tick == r->at[a].tick) end--;
        break;
    }
    if (!end) return best;
    if (!law->index.n_nodes) {
        if (!learn) return best;
        runs_init(&law->index,NONE);
    }
    size_t root = address(&law->index,0,target,learn);
    if (root == NONE) return best;
    for (size_t a = 0; a < end; a++) {
        size_t i = r->at[a].address, x = bf_has(&r->bits,a);
        size_t at = address(&law->index,root,i,learn);
        if (at == NONE) continue;
        compare(law,at,i,NONE,x,world,&best);
        if (law->single) continue;
        for (size_t b = 0; b < end; b++) if (r->at[b].address > i) {
            size_t z = bf_has(&r->bits,b);
            compare(law,at,i,r->at[b].address,(x << 1) | z,world,&best);
        }
    }
    return best;
}

void prerequisites_free(Prerequisites *law) {
    runs_free(&law->index);
    free(law->table);
    *law = (Prerequisites){.single=law->single,.continuous=law->continuous};
}
