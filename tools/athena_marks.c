/* One streaming pass for the exterior copy receipt. Python supplies
 * the suffix automaton of the released bytes, then the ordered source
 * intervals. Never loaded or called by Athena. Keep two independent
 * answers. A longest match can cross a join. A source attribution
 * requires the entire window to lie within one source. */
#include <limits.h>
#include <stdbit.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef unsigned long long Piece;
enum { WIDTH = sizeof(Piece)*CHAR_BIT, ROWS = UCHAR_MAX / WIDTH + 1 };
typedef struct { Piece first, mask; } Area;
typedef struct { Piece link, length; Area row[ROWS]; } State;

static void get(void *p, size_t width, size_t n) {
    if (n && (!p || fread(p,width,n,stdin) != n)) {
        fputs("a short measurement input\n",stderr);
        exit(1);
    }
}

int main(void) {
    Piece head[3];
    get(head,sizeof(Piece),3);
    size_t n = head[0], edges = head[1];
    Piece window = head[2];
    if (!n || !window || WIDTH != 64) return 1;
    State *tree = calloc(n,sizeof *tree);
    Piece *next = calloc(edges+1,sizeof *next), *best = calloc(n,sizeof *best), *source = calloc(n,sizeof *source);
    if (!tree || !next || !best || !source || edges == SIZE_MAX) return 1;
    get(tree,sizeof *tree,n);
    get(next,sizeof *next,edges);
    for (size_t i = 0; i < n; i++) {
        const State *s = tree+i;
        if (s->link >= n || (i && s->length <= tree[s->link].length)) return 1;
        for (size_t k = 0; k < ROWS; k++)
            if (s->row[k].first > edges || stdc_count_ones(s->row[k].mask) > edges-s->row[k].first) return 1;
    }
    for (size_t i = 0; i < edges; i++) if (next[i] >= n) return 1;
    unsigned char buffer[BUFSIZ];
    Piece v = 0, length = 0, here = 0, step = 0;
    for (;;) {
        Piece run[2];
        get(run,sizeof(Piece),2);
        if (!run[0]) break;
        if (here != run[1]) here = run[1], step = 0;
        while (run[0]) {
            size_t count = run[0] < sizeof buffer ? run[0] : sizeof buffer;
            get(buffer,1,count);
            for (size_t k = 0; k < count; k++) {
                size_t g = buffer[k]/WIDTH;
                Piece bit = (Piece)1 << (buffer[k]%WIDTH);
                step++;
                for (;;) {
                    const Area *a = &tree[v].row[g];
                    if (a->mask & bit) {
                        v = next[a->first+stdc_count_ones(a->mask & (bit-1))];
                        if (++length > best[v]) best[v] = length;
                        if (length >= window && step >= window) source[v] |= here;
                        break;
                    }
                    if (!v) break;
                    v = tree[v].link;
                    length = tree[v].length;
                }
            }
            run[0] -= count;
        }
    }
    if (fwrite(best,sizeof *best,n,stdout) != n || fwrite(source,sizeof *source,n,stdout) != n) return 1;
    free(tree), free(next), free(best), free(source);
    return fflush(stdout) != 0;
}
