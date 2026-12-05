/* A walk over De Morgan formula trees with a fixed number of leaves, scored by the Hamming distance of the formula's truth table
   (512 bits on nine inputs) to recursive majority MAJ3(MAJ3, MAJ3, MAJ3). Simulated annealing with three moves: relabel a leaf,
   flip a gate, prune and regraft a subtree. Usage: fsearch L seconds seed mode start
     mode 0: literals x_i and not x_i; mode 1: positive literals only (monotone)
     start 0: random trees; start 1: the 25-leaf composed formula with leaves removed down to L
     target 0: MAJ3 of MAJ3 (nine inputs); target 1: MAJ3 on three inputs (calibration) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define W 8
#define MAXN 128
typedef struct { uint64_t t[W]; } TT;

static int NV = 9, NW = 8;
static TT var[9], target;
static int L, NN, mode;
static int op[MAXN], lit[MAXN], lc[MAXN], rc[MAXN], par[MAXN], root;
static TT tab[MAXN];

static uint64_t rs;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

static int maj3(int a, int b, int c) { return a + b + c >= 2; }

static void make_target(int which) {
    memset(&target, 0, sizeof target);
    for (int i = 0; i < NV; i++) memset(&var[i], 0, sizeof(TT));
    int nin = 1 << NV;
    for (int j = 0; j < nin; j++) {
        int x[9];
        for (int i = 0; i < NV; i++) { x[i] = (j >> i) & 1; if (x[i]) var[i].t[j >> 6] |= 1ULL << (j & 63); }
        int v = which == 0 ? maj3(maj3(x[0], x[1], x[2]), maj3(x[3], x[4], x[5]), maj3(x[6], x[7], x[8])) : maj3(x[0], x[1], x[2]);
        if (v) target.t[j >> 6] |= 1ULL << (j & 63);
    }
}

static void leaf_tab(int n) {
    int v = lit[n] >> 1, neg = lit[n] & 1;
    for (int w = 0; w < NW; w++) tab[n].t[w] = neg ? ~var[v].t[w] : var[v].t[w];
    if (NV < 6) { uint64_t m = (1ULL << (1 << NV)) - 1; tab[n].t[0] &= m; }
}
static void gate_tab(int n) {
    for (int w = 0; w < NW; w++) tab[n].t[w] = op[n] ? (tab[lc[n]].t[w] | tab[rc[n]].t[w]) : (tab[lc[n]].t[w] & tab[rc[n]].t[w]);
}
static void up_from(int n) { while (n >= 0) { if (lc[n] >= 0) gate_tab(n); n = par[n]; } }
static int cost(void) {
    int c = 0;
    for (int w = 0; w < NW; w++) c += __builtin_popcountll(tab[root].t[w] ^ target.t[w]);
    return c;
}
static int rand_lit(void) { int v = rnd() % NV; int neg = mode == 0 ? (int)(rnd() & 1) : 0; return 2 * v + neg; }

/* nodes 0..L-1 are leaves, L..2L-2 internal */
static void random_tree(void) {
    NN = 2 * L - 1;
    int pool[MAXN], np = 0;
    for (int i = 0; i < L; i++) { lc[i] = rc[i] = -1; lit[i] = rand_lit(); leaf_tab(i); pool[np++] = i; }
    for (int g = L; g < NN; g++) {
        int a = rnd() % np; int na = pool[a]; pool[a] = pool[--np];
        int b = rnd() % np; int nb = pool[b]; pool[b] = pool[--np];
        lc[g] = na; rc[g] = nb; par[na] = par[nb] = g; op[g] = rnd() & 1; gate_tab(g); pool[np++] = g;
    }
    root = pool[0]; par[root] = -1;
}

/* the composed formula: MAJ(a,b,c) = (a AND b) OR (c AND (a OR b)), five leaves */
static int nl, ng;
static int build_maj(int depth, int base) {
    /* returns node index of a formula for MAJ over children; depth 0 = leaf variable base */
    if (depth == 0) { int n = nl++; lc[n] = rc[n] = -1; lit[n] = 2 * base; leaf_tab(n); return n; }
    int step = depth == 2 ? 3 : 1;
    int a1 = build_maj(depth - 1, base), b1 = build_maj(depth - 1, base + step);
    int g1 = ng++; op[g1] = 0; lc[g1] = a1; rc[g1] = b1; par[a1] = par[b1] = g1; gate_tab(g1);
    int a2 = build_maj(depth - 1, base), b2 = build_maj(depth - 1, base + step);
    int g2 = ng++; op[g2] = 1; lc[g2] = a2; rc[g2] = b2; par[a2] = par[b2] = g2; gate_tab(g2);
    int c = build_maj(depth - 1, base + 2 * step);
    int g3 = ng++; op[g3] = 0; lc[g3] = c; rc[g3] = g2; par[c] = par[g2] = g3; gate_tab(g3);
    int g4 = ng++; op[g4] = 1; lc[g4] = g1; rc[g4] = g3; par[g1] = par[g3] = g4; gate_tab(g4);
    return g4;
}
static int collect = 0, nsol = 0, nred = 0;
static int is_in(int u, int v) { while (v >= 0) { if (v == u) return 1; v = par[v]; } return 0; }

/* remove a leaf: its parent gate disappears and its sibling takes the parent's place; returns freed (leaf, gate) */
static void remove_leaf(int lf, int *freed_gate) {
    int p = par[lf]; int s = lc[p] == lf ? rc[p] : lc[p]; int gp = par[p];
    par[s] = gp;
    if (gp < 0) root = s; else { if (lc[gp] == p) lc[gp] = s; else rc[gp] = s; }
    *freed_gate = p;
    up_from(gp);
}

static void composed_start(void) {
    int Lfull = 25; NN = 2 * Lfull - 1;
    nl = 0; ng = Lfull;
    int r = build_maj(2, 0); root = r; par[r] = -1;
    /* remove leaves (from the end of the leaf list) until L remain, then compact indices */
    int alive_leaf[MAXN], alive_gate[MAXN];
    for (int i = 0; i < NN; i++) { alive_leaf[i] = i < Lfull; alive_gate[i] = i >= Lfull; }
    int cur = Lfull;
    while (cur > L) {
        int lf; do { lf = rnd() % Lfull; } while (!alive_leaf[lf]);
        int g; remove_leaf(lf, &g); alive_leaf[lf] = 0; alive_gate[g] = 0; cur--;
    }
    /* compact: map alive leaves to 0..L-1 and alive gates to L..2L-2 */
    int map[MAXN]; int k = 0;
    for (int i = 0; i < NN; i++) map[i] = -1;
    for (int i = 0; i < NN; i++) if (i < Lfull && alive_leaf[i]) map[i] = k++;
    for (int i = 0; i < NN; i++) if (i >= Lfull && alive_gate[i]) map[i] = k++;
    int op2[MAXN], lit2[MAXN], lc2[MAXN], rc2[MAXN], par2[MAXN];
    for (int i = 0; i < NN; i++) if (map[i] >= 0) {
        int j = map[i];
        op2[j] = op[i]; lit2[j] = lit[i];
        lc2[j] = lc[i] >= 0 ? map[lc[i]] : -1; rc2[j] = rc[i] >= 0 ? map[rc[i]] : -1;
        par2[j] = par[i] >= 0 ? map[par[i]] : -1;
    }
    root = map[root]; NN = 2 * L - 1;
    memcpy(op, op2, sizeof op2); memcpy(lit, lit2, sizeof lit2); memcpy(lc, lc2, sizeof lc2); memcpy(rc, rc2, sizeof rc2);
    memcpy(par, par2, sizeof par2);
    for (int i = 0; i < L; i++) leaf_tab(i);
    for (int i = 0; i < L; i++) up_from(par[i]);
}

static void print_node(int n) {
    if (lc[n] < 0) { printf("%sx%d", (lit[n] & 1) ? "~" : "", (lit[n] >> 1) + 1); return; }
    printf("("); print_node(lc[n]); printf(op[n] ? " | " : " & "); print_node(rc[n]); printf(")");
}

int main(int argc, char **argv) {
    L = atoi(argv[1]); double secs = atof(argv[2]); rs = 0x9E3779B97F4A7C15ULL ^ (uint64_t)atoll(argv[3]) * 0x2545F4914F6CDD1DULL;
    mode = atoi(argv[4]); int start = atoi(argv[5]); int which = argc > 6 ? atoi(argv[6]) : 0;
    if (which == 1) { NV = 3; NW = 1; }
    if (argc > 7) collect = atoi(argv[7]);
    make_target(which);
    for (int i = 0; i < 100; i++) rnd();
    clock_t t0 = clock();
    long restarts = 0, iters = 0; int best_ever = 1 << 30;
    while ((double)(clock() - t0) / CLOCKS_PER_SEC < secs) {
        if (start == 1 && which == 0) composed_start(); else random_tree();
        restarts++;
        int c = cost(), best = c;
        double T = 2.0;
        long n_iter = 2000000;
        for (long it = 0; it < n_iter && c > 0; it++) {
            T = 2.0 * pow(0.002, (double)it / n_iter);
            int mv = rnd() % 3;
            if (mv == 0) { /* relabel a leaf */
                int lf = rnd() % L; int old = lit[lf]; lit[lf] = rand_lit(); leaf_tab(lf); up_from(par[lf]);
                int c2 = cost();
                if (c2 <= c || urand() < exp((c - c2) / T)) c = c2; else { lit[lf] = old; leaf_tab(lf); up_from(par[lf]); }
            } else if (mv == 1) { /* flip a gate */
                int g = L + rnd() % (L - 1); op[g] ^= 1; up_from(g);
                int c2 = cost();
                if (c2 <= c || urand() < exp((c - c2) / T)) c = c2; else { op[g] ^= 1; up_from(g); }
            } else { /* prune and regraft */
                int u; do { u = rnd() % NN; } while (u == root);
                int p = par[u]; int s = lc[p] == u ? rc[p] : lc[p]; int gp = par[p];
                int v; int tries = 0;
                do { v = rnd() % NN; tries++; } while ((is_in(u, v) || v == p || v == s) && tries < 50);
                if (tries >= 50) continue;
                /* save state */
                int sv_root = root, sv_par_s = par[s], sv_gp_l = gp >= 0 ? lc[gp] : 0, sv_gp_r = gp >= 0 ? rc[gp] : 0;
                int sv_lc_p = lc[p], sv_rc_p = rc[p], sv_par_p = par[p], sv_op = op[p], sv_par_v = par[v];
                int vp = par[v]; int sv_vp_l = vp >= 0 ? lc[vp] : 0, sv_vp_r = vp >= 0 ? rc[vp] : 0;
                /* detach */
                par[s] = gp;
                if (gp < 0) root = s; else { if (lc[gp] == p) lc[gp] = s; else rc[gp] = s; }
                up_from(gp);
                /* regraft p above v */
                vp = par[v]; int sv_vp_l2 = vp >= 0 ? lc[vp] : 0, sv_vp_r2 = vp >= 0 ? rc[vp] : 0;
                par[p] = vp;
                if (vp < 0) root = p; else { if (lc[vp] == v) lc[vp] = p; else rc[vp] = p; }
                if (rnd() & 1) { lc[p] = u; rc[p] = v; } else { lc[p] = v; rc[p] = u; }
                par[u] = p; par[v] = p; op[p] = rnd() & 1;
                up_from(p);
                int c2 = cost();
                if (c2 <= c || urand() < exp((c - c2) / T)) c = c2;
                else {
                    /* undo regraft */
                    vp = par[p];
                    par[v] = vp;
                    if (vp < 0) root = v; else { lc[vp] = sv_vp_l2; rc[vp] = sv_vp_r2; }
                    up_from(vp);
                    /* undo detach */
                    lc[p] = sv_lc_p; rc[p] = sv_rc_p; par[p] = sv_par_p; op[p] = sv_op; par[u] = p; par[s] = p;
                    if (gp < 0) root = p; else { lc[gp] = sv_gp_l; rc[gp] = sv_gp_r; }
                    (void)sv_root; (void)sv_par_s; (void)sv_par_v; (void)sv_vp_l; (void)sv_vp_r;
                    up_from(p);
                }
            }
            iters++;
            if (c < best) best = c;
        }
        if (best < best_ever) best_ever = best;
        if (c == 0 && collect > 0) {
            nsol++;
            int reducible = 0;
            for (int lf = 0; lf < L && !reducible; lf++) {
                /* delete leaf lf: its parent is replaced by the sibling; evaluate the root by recomputation on a copy */
                int p = par[lf]; int s = lc[p] == lf ? rc[p] : lc[p];
                /* constants: leaf -> 0 and leaf -> 1 evaluate as AND/OR absorption: parent reads sibling or constant */
                for (int kind = 0; kind < 2 && !reducible; kind++) {
                    TT save[MAXN]; memcpy(save, tab, sizeof(TT) * NN);
                    /* kind 0: parent := sibling (deletion);
                       kind 1: parent := constant (the other absorption: AND with 0 or OR with 1) */
                    if (kind == 0) tab[p] = tab[s];
                    else for (int w = 0; w < NW; w++) tab[p].t[w] = op[p] ? ~0ULL : 0ULL;
                    int n = par[p];
                    while (n >= 0) { gate_tab(n); n = par[n]; }
                    int cc = 0;
                    for (int w = 0; w < NW; w++) cc += __builtin_popcountll(tab[root].t[w] ^ target.t[w]);
                    if (cc == 0) reducible = 1;
                    memcpy(tab, save, sizeof(TT) * NN);
                }
            }
            if (reducible) { nred++; printf("REDUCIBLE: "); print_node(root); printf("\n"); }
            if (nsol >= collect) break;
            continue;
        }
        if (c == 0) {
            printf("FOUND L=%d after %ld restarts, %ld steps, %.1f s: ", L, restarts, iters, (double)(clock() - t0) / CLOCKS_PER_SEC);
            print_node(root); printf("\n");
            /* verify from scratch */
            for (int i = 0; i < L; i++) leaf_tab(i);
            for (int i = 0; i < L; i++) up_from(par[i]);
            printf("verify cost = %d\n", cost());
            return 0;
        }
    }
    if (collect > 0) { printf("collected %d solutions at L=%d in %ld restarts, %.1f s; reducible by one leaf: %d\n", nsol, L, restarts,
                                (double)(clock() - t0) / CLOCKS_PER_SEC, nred); return 0; }
    printf("none L=%d: %ld restarts, %ld steps, best distance %d of %d\n", L, restarts, iters, best_ever, 1 << NV);
    return 0;
}
