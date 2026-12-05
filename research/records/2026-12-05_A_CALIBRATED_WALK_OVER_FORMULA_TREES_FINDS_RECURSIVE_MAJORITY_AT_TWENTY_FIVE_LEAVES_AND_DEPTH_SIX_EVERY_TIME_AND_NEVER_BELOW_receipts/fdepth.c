/* Annealing over complete binary formula trees of depth D (2^D leaves, literals; 2^D - 1 gates AND/OR) for recursive majority
   MAJ3(MAJ3, MAJ3, MAJ3) on nine inputs; a formula of depth at most D pads to this shape (x -> x AND x). Moves: relabel a leaf,
   flip a gate. Usage: fdepth D seconds seed mode(0 De Morgan, 1 monotone) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#define NW 8
typedef struct { uint64_t t[NW]; } TT;
static TT var[9], target, tab[1 << 8];
static int D, NL, mode, op[1 << 8], lit[1 << 8];
static uint64_t rs;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }
static int maj3(int a, int b, int c) { return a + b + c >= 2; }
/* heap layout: node 1 is the root, children 2n and 2n+1; leaves are NL..2NL-1 */
static void leaf_tab(int n) { int v = lit[n] >> 1, ng = lit[n] & 1; for (int w = 0; w < NW; w++) tab[n].t[w] = ng ? ~var[v].t[w] : var[v].t[w]; }
static void gate_tab(int n) { for (int w = 0; w < NW; w++) tab[n].t[w] = op[n] ? (tab[2*n].t[w] | tab[2*n+1].t[w]) : (tab[2*n].t[w] & tab[2*n+1].t[w]); }
static void up(int n) { while (n >= 1) { gate_tab(n); n >>= 1; } }
static int cost(void) { int c = 0; for (int w = 0; w < NW; w++) c += __builtin_popcountll(tab[1].t[w] ^ target.t[w]); return c; }
static int rand_lit(void) { return 2 * (int)(rnd() % 9) + (mode == 0 ? (int)(rnd() & 1) : 0); }
static void pr(int n) { if (n >= NL) { printf("%sx%d", (lit[n] & 1) ? "~" : "", (lit[n] >> 1) + 1); return; } printf("("); pr(2*n); printf(op[n] ? " | " : " & "); pr(2*n+1); printf(")"); }
int main(int argc, char **argv) {
    D = atoi(argv[1]); double secs = atof(argv[2]); rs = 0x9E3779B97F4A7C15ULL ^ (uint64_t)atoll(argv[3]) * 0x2545F4914F6CDD1DULL; mode = atoi(argv[4]);
    NL = 1 << D;
    for (int j = 0; j < 512; j++) { int x[9]; for (int i = 0; i < 9; i++) { x[i] = (j >> i) & 1; if (x[i]) var[i].t[j >> 6] |= 1ULL << (j & 63); }
        if (maj3(maj3(x[0],x[1],x[2]), maj3(x[3],x[4],x[5]), maj3(x[6],x[7],x[8]))) target.t[j >> 6] |= 1ULL << (j & 63); }
    for (int i = 0; i < 100; i++) rnd();
    clock_t t0 = clock(); long restarts = 0, steps = 0; int best_ever = 1 << 30;
    while ((double)(clock() - t0) / CLOCKS_PER_SEC < secs) {
        restarts++;
        for (int n = NL; n < 2 * NL; n++) { lit[n] = rand_lit(); leaf_tab(n); }
        for (int n = NL - 1; n >= 1; n--) { op[n] = rnd() & 1; gate_tab(n); }
        int c = cost(); long N = 3000000;
        for (long it = 0; it < N && c > 0; it++, steps++) {
            double T = 2.0 * pow(0.002, (double)it / N);
            if (rnd() % 3) { int n = NL + rnd() % NL; int o = lit[n]; lit[n] = rand_lit(); leaf_tab(n); up(n >> 1); int c2 = cost();
                if (c2 <= c || urand() < exp((c - c2) / T)) c = c2; else { lit[n] = o; leaf_tab(n); up(n >> 1); } }
            else { int n = 1 + rnd() % (NL - 1); op[n] ^= 1; up(n); int c2 = cost();
                if (c2 <= c || urand() < exp((c - c2) / T)) c = c2; else { op[n] ^= 1; up(n); } }
        }
        if (c < best_ever) best_ever = c;
        if (c == 0) { printf("FOUND depth %d after %ld restarts, %ld steps, %.1f s: ", D, restarts, steps, (double)(clock() - t0) / CLOCKS_PER_SEC); pr(1); printf("\n");
            for (int n = NL; n < 2 * NL; n++) leaf_tab(n); for (int n = NL - 1; n >= 1; n--) gate_tab(n); printf("verify cost = %d\n", cost()); return 0; }
    }
    printf("none at depth %d: %ld restarts, %ld steps, best distance %d of 512\n", D, restarts, steps, best_ever);
    return 0;
}
