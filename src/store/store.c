/* store.c: her state on a drive (store.h). */
#include "store/store.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdbit.h>
#include <stdckdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

/* A value is read as the octets it lies in, least place first, as both media keep it; an octet's places are the processor's own
 * (CHAR_BIT). Every count here is of values, octets or binary places; none is a word picked in advance. */
static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__, "the store reads a value's octets least place first");

typedef unsigned char Octet;
typedef struct { char *name; size_t n; const void *first; size_t stride, size; size_t width; size_t none; size_t at; } Tensor;

static const char MAGIC[] = "holonics store\n", VALUES[] = "values\n", TENSOR[] = "tensor ", NONE_TEXT[] = " none";

struct Store {
    int fd; char *path;                         /* writing: the file, made new */
    Octet *file; size_t octets;                    /* reading: the file, whole */
    Tensor *t; size_t nt;
    Crew *crew;                                 /* the cores that pack and unpack, each a run of values */
    Octet *most, *mostone; size_t *nones;          /* each core's room: its values' places together, and each value's one on; any none */
    const Tensor *now; Octet *packed; void *to; size_t tostride, tosize; /* the tensor being packed or unpacked */
    size_t chunk;                                  /* values a part takes: a core's share, in whole octets of places whatever the width */
    size_t span; unsigned lastplaces, last;     /* the octets a value's places take; the places in the last, and their mask */
};

static void *room(void *p, size_t size) { return (p = realloc(p, size ? size : 1)) ? p : (fputs("store: out of memory\n", stderr), exit(1), p); }

static size_t places(const Octet *v, size_t size) { /* the binary places the value uses */
    for (size_t k = size; k--;)
        if (v[k]) return (size_t)k * CHAR_BIT + stdc_bit_width(v[k]);
    return 0;
}

static size_t octets_of(const Tensor *t) { return (t->n * t->width + CHAR_BIT - 1) / CHAR_BIT; } /* fits: checked when named */

/* The parts a tensor of n values is cut into: one a core, each a whole number of octets of places, so no two parts touch one octet. */
static size_t parts_of(Store *s, size_t n) {
    size_t cores = crew_size(s->crew), share = (n + cores - 1) / cores;
    s->chunk = (share + CHAR_BIT - 1) / CHAR_BIT * CHAR_BIT;
    return s->chunk ? (size_t)((n + s->chunk - 1) / s->chunk) : 0;
}

static size_t run_end(const Store *s, size_t to) { return (size_t)to * s->chunk < s->now->n ? (size_t)to * s->chunk : s->now->n; }

static Store *made(Crew *crew) {
    Store *s = calloc(1, sizeof *s);
    size_t cores = crew_size(crew);
    if (s) s->crew = crew, s->nones = calloc(cores, sizeof *s->nones);
    if (!s || !s->nones) { fputs("store: out of memory\n", stderr); exit(1); }
    return s;
}

static void unmade(Store *s) {
    for (size_t j = 0; j < s->nt; j++) free(s->t[j].name);
    free(s->t), free(s->path), free(s->file), free(s->most), free(s->mostone), free(s->nones), free(s);
}

Store *store_new(const char *path, Crew *crew, const char **why) {
    int fd = open(path, O_WRONLY | O_CREAT | O_EXCL, S_IRUSR | S_IWUSR | S_IRGRP | S_IROTH);
    if (fd < 0) { *why = strerror(errno); return NULL; }
    Store *s = made(crew);
    s->fd = fd, s->path = strdup(path);
    return s;
}

void store_put(Store *s, const char *name, size_t n, const void *first, size_t stride, size_t size) {
    size_t bits;
    if (!size || ckd_mul(&bits, n, (size_t)size * CHAR_BIT) || strpbrk(name, " \n") || !*name)
        fprintf(stderr, "store: tensor %s cannot be kept\n", name), exit(1);
    s->t = room(s->t, (s->nt + 1u) * sizeof *s->t);
    s->t[s->nt++] = (Tensor){strdup(name), n, first, stride, size, 0, 0, 0};
}

static void put_all(Store *s, const void *p, size_t size) {
    for (const Octet *at = p; size;) {
        ssize_t k = write(s->fd, at, size);
        if (k < 0 && errno == EINTR) continue;
        if (k <= 0) fprintf(stderr, "store: writing %s: %s\n", s->path, strerror(errno)), exit(1);
        at += k, size -= (size_t)k;
    }
}

static const Octet *value(const Tensor *t, size_t i) { return (const Octet *)t->first + i * t->stride; } /* value i as it lies */

/* A core's run of a tensor's values read: their places together (the widest value's top place is the top place of them all
 * together), the same of each value one on, none left out, and whether any is none. */
static void width_part(void *ctx, size_t core, size_t from, size_t to) {
    Store *s = ctx;
    const Tensor *t = s->now;
    size_t size = t->size, k;
    Octet *most = s->most + core * size, *mostone = s->mostone + core * size;
    for (size_t i = (size_t)from * s->chunk, end = run_end(s, to); i < end; i++) {
        const Octet *v = value(t, i);
        for (k = 0; k < size && v[k] == UCHAR_MAX; k++) {} /* one on, the octets below k carry to nought and k takes the one */
        if (k == size) { s->nones[core] = 1; continue; }
        mostone[k] |= (Octet)(v[k] + 1u);
        for (size_t j = 0; j < size; j++) most[j] |= v[j];
        for (size_t j = k + 1; j < size; j++) mostone[j] |= v[j];
    }
}

/* A core's run of values written in their places, least first, each value's places straight after the last's. A tensor that holds
 * none is kept one on: octets below the first that is not every place set carry to nought, that one takes the one, and none is
 * nought, which the packed room already holds. */
static void pack_part(void *ctx, size_t core, size_t from, size_t to) {
    Store *s = ctx;
    const Tensor *t = s->now;
    (void)core;
    for (size_t i = (size_t)from * s->chunk, end = run_end(s, to); i < end; i++) {
        const Octet *one = value(t, i);
        size_t first = 0;
        if (t->none) {
            while (first < t->size && one[first] == UCHAR_MAX) first++;
            if (first == t->size) continue;
        }
        size_t bit = i * t->width;
        unsigned sh = (unsigned)(bit % CHAR_BIT);
        Octet *at = s->packed + bit / CHAR_BIT;
        for (size_t k = 0; k < s->span; k++) {
            unsigned v = one[k];
            if (t->none) v = k < first ? 0u : k == first ? v + 1u : v;
            if (k + 1 == s->span) {
                v &= s->last;
                at[k] |= (Octet)(v << sh);
                if (sh + s->lastplaces > CHAR_BIT) at[k + 1] |= (Octet)(v >> (CHAR_BIT - sh));
            } else at[k] |= (Octet)(v << sh), at[k + 1] |= (Octet)(v >> (CHAR_BIT - sh)); /* spills into the value's next octet */
        }
    }
}

static void spans(Store *s, const Tensor *t) {   /* the octets a value's places take, and the places in the last of them */
    s->span = (size_t)((t->width + CHAR_BIT - 1) / CHAR_BIT);
    s->lastplaces = (unsigned)(t->width - (s->span - 1) * CHAR_BIT);
    s->last = (1u << s->lastplaces) - 1u;
}

static char *line_of(char *text, size_t *head, const Tensor *t) { /* the head's line for a tensor, at its end */
    const char *form = "tensor %s %llu width %llu word %zu%s\n";
    unsigned long long n = t->n, width = t->width;
    size_t word = t->size * CHAR_BIT, need = (size_t)snprintf(NULL, 0, form, t->name, n, width, word, t->none ? NONE_TEXT : "");
    text = room(text, *head + need + 1);
    *head += (size_t)snprintf(text + *head, need + 1, form, t->name, n, width, word, t->none ? NONE_TEXT : "");
    return text;
}

/* Each tensor's width found, the head written, then each tensor's values packed, one straight after another, and written. */
size_t store_close(Store *s) {
    size_t head = strlen(MAGIC);
    char *text = room(NULL, head + 1);
    memcpy(text, MAGIC, head + 1);
    size_t cores = crew_size(s->crew);
    for (size_t j = 0; j < s->nt; j++) {
        Tensor *t = &s->t[j];
        size_t top = 0, topone = 0;
        s->most = room(s->most, cores * t->size), s->mostone = room(s->mostone, cores * t->size), s->now = t;
        memset(s->most, 0, cores * t->size), memset(s->mostone, 0, cores * t->size), memset(s->nones, 0, cores * sizeof *s->nones);
        crew_run(s->crew, parts_of(s, t->n), width_part, s); /* a core given no run finds nothing */
        for (size_t c = 0; c < cores; c++) {
            size_t p = places(s->most + c * t->size, t->size), q = places(s->mostone + c * t->size, t->size);
            top = p > top ? p : top, topone = q > topone ? q : topone, t->none |= s->nones[c];
        }
        t->width = t->none ? topone : top;
        text = line_of(text, &head, t);
    }
    text = room(text, head + sizeof VALUES);
    memcpy(text + head, VALUES, sizeof VALUES), head += strlen(VALUES);
    put_all(s, text, head);
    size_t octets = head;
    for (size_t j = 0; j < s->nt; j++) {
        Tensor *t = &s->t[j];
        size_t w = octets_of(t);
        s->packed = calloc(w ? w : 1, 1), s->now = t;
        if (!s->packed) { fputs("store: out of memory\n", stderr); exit(1); }
        if (t->width) spans(s, t), crew_run(s->crew, parts_of(s, t->n), pack_part, s);
        put_all(s, s->packed, w);
        octets += w;
        free(s->packed);
    }
    if (close(s->fd)) fprintf(stderr, "store: closing %s: %s\n", s->path, strerror(errno)), exit(1);
    free(text), unmade(s);
    return octets;
}

Store *store_open(const char *path, Crew *crew, const char **why) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) { *why = strerror(errno); return NULL; }
    off_t size = lseek(fd, 0, SEEK_END);
    if (size < 0 || lseek(fd, 0, SEEK_SET) < 0) { *why = strerror(errno); close(fd); return NULL; }
    Store *s = made(crew);
    s->fd = -1, s->octets = (size_t)size, s->file = room(NULL, (size_t)size + 1);
    for (size_t got = 0; got < s->octets;) {
        ssize_t k = read(fd, s->file + got, (size_t)(s->octets - got));
        if (k < 0 && errno == EINTR) continue;
        if (k <= 0) { *why = k ? strerror(errno) : "it ends early"; close(fd); unmade(s); return NULL; }
        got += (size_t)k;
    }
    close(fd);
    s->file[s->octets] = 0;
    const char *at = (const char *)s->file, *end = at + s->octets;
    if (strncmp(at, MAGIC, strlen(MAGIC))) { *why = "it is not a store"; unmade(s); return NULL; }
    at += strlen(MAGIC);
    for (;;) {
        const char *line = memchr(at, '\n', (size_t)(end - at));
        if (!line) { *why = "its head has no end"; unmade(s); return NULL; }
        if (!strncmp(at, VALUES, strlen(VALUES))) { at += strlen(VALUES); break; }
        const char *name = at + strlen(TENSOR), *gap = strncmp(at, TENSOR, strlen(TENSOR)) ? NULL : memchr(name, ' ', (size_t)(line - name));
        unsigned long long n, width;
        size_t word;
        int used = 0;
        size_t bits;
        if (!gap || gap == name || sscanf(gap, " %llu width %llu word %zu%n", &n, &width, &word, &used) != 3 || gap + used > line ||
            !word || word % CHAR_BIT || width > word || ckd_mul(&bits, (size_t)n, (size_t)word)) {
            *why = "a line of its head is not a tensor";
            unmade(s);
            return NULL;
        }
        s->t = room(s->t, (s->nt + 1u) * sizeof *s->t);
        s->t[s->nt++] = (Tensor){strndup(name, (size_t)(gap - name)), n, NULL, 0, word / CHAR_BIT, width,
                                 !strncmp(gap + used, NONE_TEXT, strlen(NONE_TEXT)) ? 1u : 0u, 0};
        at = line + 1;
    }
    size_t off = (size_t)(at - (const char *)s->file);
    for (size_t j = 0; j < s->nt; j++) s->t[j].at = off, off += octets_of(&s->t[j]);
    if (off != s->octets) { *why = "its values are not the size its head says"; unmade(s); return NULL; }
    return s;
}

static const Tensor *find(const Store *s, const char *name) {
    for (size_t j = 0; j < s->nt; j++)
        if (!strcmp(s->t[j].name, name)) return &s->t[j];
    fprintf(stderr, "store: no tensor %s\n", name);
    exit(1);
}

size_t store_count(const Store *s, const char *name) { return find(s, name)->n; }
size_t store_width(const Store *s, const char *name) { return find(s, name)->width; }
size_t store_tensors(const Store *s) { return s->nt; }

const char *store_tensor(const Store *s, size_t j, size_t *n, size_t *width, size_t *octets) {
    const Tensor *t = &s->t[j];
    *n = t->n, *width = t->width, *octets = t->size;
    return t->name;
}

/* A core's run of values read from their places into octets of the size asked for, the rest of each value nought. */
static void unpack_part(void *ctx, size_t core, size_t from, size_t to) {
    Store *s = ctx;
    const Tensor *t = s->now;
    const Octet *p = s->file + t->at;
    (void)core;
    for (size_t i = (size_t)from * s->chunk, end = run_end(s, to); i < end; i++) {
        Octet *v = (Octet *)s->to + i * s->tostride;
        size_t bit = i * t->width;
        unsigned sh = (unsigned)(bit % CHAR_BIT);
        const Octet *from = p + bit / CHAR_BIT;  /* the octet after a value's last is the file's, or the room's one to spare */
        size_t k = 0;
        for (; k < s->span; k++) v[k] = (Octet)((unsigned)from[k] >> sh | (unsigned)from[k + 1] << (CHAR_BIT - sh));
        if (s->span) v[s->span - 1] &= (Octet)s->last;
        for (; k < s->tosize; k++) v[k] = 0;
        if (t->none) {
            if (!places(v, s->tosize)) memset(v, UCHAR_MAX, s->tosize);
            else for (size_t j = 0; j < s->tosize && !v[j]--; j++) {} /* one back, the borrow going on through the octets */
        }
    }
}

void store_get(Store *s, const char *name, size_t n, void *first, size_t stride, size_t size) {
    const Tensor *t = find(s, name);
    if (t->n != n) fprintf(stderr, "store: tensor %s holds %llu values, not %llu\n", name, (unsigned long long)t->n, (unsigned long long)n), exit(1);
    if (!size || t->width > (size_t)size * CHAR_BIT) /* a value one on, none at nought, is at most its octets: so is a value read */
        fprintf(stderr, "store: tensor %s is %llu places wide, too wide for %zu octets\n", name, (unsigned long long)t->width, size), exit(1);
    s->now = t, s->to = first, s->tostride = stride, s->tosize = size, s->span = 0;
    if (t->width) spans(s, t);
    crew_run(s->crew, parts_of(s, n), unpack_part, s);
}

size_t store_end(Store *s) {
    size_t octets = s->octets;
    unmade(s);
    return octets;
}
