/* hold: a class held across a stretch (src/hold), on a world of two voices. Prints the lines reference/hold.py derives first. */
#include "hold/hold.h"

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

int main(int argc, char **argv) {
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
        for (size_t d = 0; d < h.n_cls; d++) printf("%s%zu", d ? " " : c ? "," : "", h.trans[c * h.n_cls + d]);
    printf("\n");
    members_check(&h);
    crew_close(h.crew), hold_free(&h), simplex_free(&m), free(seq);
    card_close(card);
    return 0;
}
