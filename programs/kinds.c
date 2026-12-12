/* kinds: kinds of a level's units and each kind's ring of last members (src/kind). With no arguments it hears a small world of
 * sentences as a stream of words and prints the lines reference/kinds.py derives first: the kinds found with no number of them
 * given, and what the kinds' path and the rings expect after a sentence's first words. */
#include "kind/kind.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *const subjects[] = {"cat", "dog", "bird", "aunt", "king"}, *const verbs[] = {"saw", "fed", "met", "heard"};
static const char *const objects[] = {"fox", "cow", "son", "hen"};

static const char *said_word[64]; /* the world's words, in the order first said */
static size_t n_words;

static size_t wid(const char *w) {
    for (size_t i = 0; i < n_words; i++)
        if (!strcmp(said_word[i], w)) return i;
    said_word[n_words] = w;
    return n_words++;
}

int main(void) {
    enum { SENTENCES = 400, WORDS = 6 };
    size_t *seq = malloc(SENTENCES * WORDS * sizeof *seq), n = 0;
    for (size_t i = 0; i < SENTENCES; i++) {
        seq[n++] = wid("the"), seq[n++] = wid(subjects[(i * 7 + i / 5) % 5]), seq[n++] = wid(verbs[(i * 3 + i / 7) % 4]);
        seq[n++] = wid("a"), seq[n++] = wid(objects[(i * 5 + i / 3) % 4]), seq[n++] = wid(".");
    }
    Kinds k;
    kinds_init(&k);
    kinds_grow(&k, seq, n);
    printf("kinds heard=%zu units=%zu kinds=%zu places=%zu:", n, n_words, k.n, k.places >> 16);
    for (size_t c = 0, any = 0; c < k.n; c++) {
        size_t in = 0;
        for (size_t u = 0; u < n_words; u++)
            if (kinds_of(&k, u) == c) printf("%s%s", in++ ? " " : any ? " | " : " ", said_word[u]);
        any += in != 0;
    }
    printf("\n");
    const char *const prompt[3][4] = {{"the"}, {"the", "cat"}, {"the", "cat", "saw", "a"}};
    const size_t prompt_n[3] = {1, 2, 4};
    for (size_t q = 0; q < 3; q++) {
        const size_t *unit, *share;
        printf("kinds after '");
        for (size_t i = 0; i < prompt_n[q]; i++) kinds_follow(&k, wid(prompt[q][i])), printf("%s%s", i ? " " : "", prompt[q][i]);
        printf("':");
        size_t m = kinds_expect(&k, &unit, &share), total = 0;
        bool *shown = calloc(m + 1, sizeof *shown);
        for (size_t i = 0; i < m; i++) total += share[i];
        for (size_t r = 0; r < 8 && r < m; r++) { /* the eight with the most, the first made first among equals */
            size_t best = m;
            for (size_t i = 0; i < m; i++)
                if (!shown[i] && (best == m || share[i] > share[best] || (share[i] == share[best] && unit[i] < unit[best]))) best = i;
            shown[best] = true;
            printf(" %s:%zu", said_word[unit[best]], share[best] * 1000 / total);
        }
        printf("\n");
        free(shown);
    }
    kinds_free(&k), free(seq);
    return 0;
}
