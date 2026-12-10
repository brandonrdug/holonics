/* hold: a class held across a stretch (src/hold), on a world of two voices. Prints the lines reference/hold.py derives first. */
#include "hold/hold.h"

#include <stdio.h>
#include <stdlib.h>

int main(void) {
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
    hold_init(&h), simplex_init(&m, NULL);
    for (size_t i = 0; i < n; i++) hold_hear(&h, seq[i]), (void)simplex_step(&m, seq[i]);
    printf("hold heard=%zu span=%zu classes=%zu surplus=%zu trans=", n, h.span, h.n_cls, h.surplus >> 16);
    for (size_t c = 0; c < h.n_cls; c++)
        for (size_t d = 0; d < h.n_cls; d++) printf("%s%zu", d ? " " : c ? "," : "", h.trans[c * h.n_cls + d]);
    printf("\nhold tilts=");
    const size_t shown[3] = {1, 7, 12};
    for (size_t c = 0; c < h.n_cls; c++)
        for (size_t k = 0; k < 3; k++) {
            size_t num, den;
            hold_ratio(&h, c, shown[k], &num, &den);
            printf("%s%zu:%zu/%zu", k ? " " : c ? " | " : "", shown[k], num, den);
        }
    size_t held = hold_begin(&h, seq + n - h.span, h.span);
    printf(" begin=%zu write=%zu", held, held);
    for (size_t k = 0; k < 15; k++) held = hold_next(&h, &m, held), printf("%zu", held);
    printf("\n");
    hold_free(&h), simplex_free(&m), free(seq);
    return 0;
}
