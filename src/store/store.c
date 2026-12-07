/* store.c: her state on a drive (store.h). */
#include "store/store.h"

#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef struct { char *name; u64 n; const void *first; size_t stride, size; u32 width, none; u64 at; } Tensor;

struct Store {
    int fd; char *path;                         /* writing: the file, made new */
    unsigned char *file; u64 octets;            /* reading: the file, whole */
    Tensor *t; u32 nt, cap;
    Crew *crew;                                 /* the cores that pack and unpack, each a run of chunks */
    u64 *most, *shifted; u32 *nones;            /* a tensor's chunks as each core found them: its values' places, one on, any none */
    const Tensor *now; u64 *word; void *to; size_t tostride, tosize; /* the tensor being packed or unpacked, and its words */
};

#define CHUNK (64u * 1024u) /* values a part packs: a multiple of 64, so a part's words are its own whatever the width */

static void *room(void *p, size_t size) {
    p = realloc(p, size ? size : 1);
    if (!p) { fputs("store: out of memory\n", stderr); exit(1); }
    return p;
}

static u64 value(const Tensor *t, u64 i) {      /* value i as it lies */
    const unsigned char *at = (const unsigned char *)t->first + i * t->stride;
    if (t->size == 4) { u32 v; memcpy(&v, at, 4); return v; }
    u64 v; memcpy(&v, at, 8); return v;
}

static u64 none_of(size_t size) { return size == 4 ? UINT32_MAX : UINT64_MAX; }

static u64 words_of(const Tensor *t) { return (t->n * t->width + 63) / 64; } /* n * width fits: width at most 64, n below 2^57 */

static u32 chunks(u64 n) {
    u64 c = (n + CHUNK - 1) / CHUNK;
    if (c >> 32) fputs("store: a tensor too long\n", stderr), exit(1);
    return (u32)c;
}

static Store *made(Crew *crew) {
    Store *s = calloc(1, sizeof *s);
    u32 cores = crew_size(crew);
    if (s) s->crew = crew, s->most = calloc(cores, 8), s->shifted = calloc(cores, 8), s->nones = calloc(cores, 4);
    if (!s || !s->most || !s->shifted || !s->nones) { fputs("store: out of memory\n", stderr); exit(1); }
    return s;
}

Store *store_new(const char *path, Crew *crew, const char **why) {
    int fd = open(path, O_WRONLY | O_CREAT | O_EXCL, 0644);
    if (fd < 0) { *why = strerror(errno); return NULL; }
    Store *s = made(crew);
    s->fd = fd, s->path = strdup(path);
    return s;
}

void store_put(Store *s, const char *name, u64 n, const void *first, size_t stride, size_t size) {
    if ((size != 4 && size != 8) || n >> 57 || strpbrk(name, " \n") || !*name) fprintf(stderr, "store: tensor %s cannot be kept\n", name), exit(1);
    if (s->nt == s->cap) s->cap = s->cap ? 2 * s->cap : 64, s->t = room(s->t, s->cap * sizeof *s->t);
    s->t[s->nt++] = (Tensor){strdup(name), n, first, stride, size, 0, 0, 0};
}

static void put_all(Store *s, const void *p, size_t size) {
    for (const unsigned char *at = p; size;) {
        ssize_t k = write(s->fd, at, size);
        if (k < 0 && errno == EINTR) continue;
        if (k <= 0) fprintf(stderr, "store: writing %s: %s\n", s->path, strerror(errno)), exit(1);
        at += k, size -= (size_t)k;
    }
}

/* A run of a tensor's chunks read: the places its values use, together (the widest value's top place is the top place of them all
 * together), the same of each value one on, none left out, and whether any is none. */
static void width_part(void *ctx, u32 core, u32 from, u32 to) {
    Store *s = ctx;
    const Tensor *t = s->now;
    u64 most = 0, shifted = 0, none = none_of(t->size), end = (u64)to * CHUNK < t->n ? (u64)to * CHUNK : t->n;
    u32 nones = 0;
    for (u64 i = (u64)from * CHUNK; i < end; i++) {
        u64 v = value(t, i);
        if (v == none) nones = 1;
        else most |= v, shifted |= v + 1;
    }
    s->most[core] = most, s->shifted[core] = shifted, s->nones[core] = nones;
}

static void pack_part(void *ctx, u32 core, u32 from, u32 to) {
    Store *s = ctx;
    const Tensor *t = s->now;
    u64 none = none_of(t->size), end = (u64)to * CHUNK < t->n ? (u64)to * CHUNK : t->n, bit = (u64)from * CHUNK * t->width;
    (void)core;
    for (u64 i = (u64)from * CHUNK; i < end; i++, bit += t->width) {
        u64 v = value(t, i);
        v = t->none ? (v == none ? 0 : v + 1) : v;
        u32 sh = (u32)(bit & 63);
        s->word[bit >> 6] |= v << sh;
        if (sh + t->width > 64) s->word[(bit >> 6) + 1] |= v >> (64 - sh);
    }
}

/* Each tensor's width found, the head written, then each tensor's values packed into words of its own and written. */
u64 store_close(Store *s) {
    size_t headcap = 64, head = 0;
    char *text = room(NULL, headcap);
    head += (size_t)snprintf(text, headcap, "holonics store\n");
    u32 cores = crew_size(s->crew);
    for (u32 j = 0; j < s->nt; j++) {
        Tensor *t = &s->t[j];
        u64 most = 0, shifted = 0;
        memset(s->most, 0, cores * 8), memset(s->shifted, 0, cores * 8), memset(s->nones, 0, cores * 4); /* a core given no run finds nothing */
        s->now = t;
        crew_run(s->crew, chunks(t->n), width_part, s);
        for (u32 c = 0; c < cores; c++) most |= s->most[c], shifted |= s->shifted[c], t->none |= s->nones[c];
        most = t->none ? shifted : most;
        t->width = most ? 64 - (u32)__builtin_clzll(most) : 0;
        size_t need = strlen(t->name) + 64;
        if (head + need > headcap) headcap = 2 * (head + need), text = room(text, headcap);
        head += (size_t)snprintf(text + head, headcap - head, "tensor %s %llu width %u word %u%s\n", t->name, (unsigned long long)t->n,
                                 t->width, (u32)(8 * t->size), t->none ? " none" : "");
    }
    if (head + 16 > headcap) headcap = head + 16, text = room(text, headcap);
    head += (size_t)snprintf(text + head, headcap - head, "values\n");
    while (head % 8) text[head++] = 0;          /* the values start on a word */
    put_all(s, text, head);
    u64 octets = head;
    for (u32 j = 0; j < s->nt; j++) {
        Tensor *t = &s->t[j];
        u64 w = words_of(t);
        s->word = calloc(w ? w : 1, 8), s->now = t;
        if (!s->word) { fputs("store: out of memory\n", stderr); exit(1); }
        if (t->width) crew_run(s->crew, chunks(t->n), pack_part, s);
        put_all(s, s->word, w * 8);
        octets += w * 8;
        free(s->word);
    }
    if (close(s->fd)) fprintf(stderr, "store: closing %s: %s\n", s->path, strerror(errno)), exit(1);
    for (u32 j = 0; j < s->nt; j++) free(s->t[j].name);
    free(s->t), free(s->path), free(text), free(s->most), free(s->shifted), free(s->nones), free(s);
    return octets;
}

Store *store_open(const char *path, Crew *crew, const char **why) {
    int fd = open(path, O_RDONLY);
    if (fd < 0) { *why = strerror(errno); return NULL; }
    off_t size = lseek(fd, 0, SEEK_END);
    if (size < 0 || lseek(fd, 0, SEEK_SET) < 0) { *why = strerror(errno); close(fd); return NULL; }
    Store *s = made(crew);
    s->fd = -1, s->octets = (u64)size, s->file = room(NULL, (size_t)size + 1);
    for (u64 got = 0; got < s->octets;) {
        ssize_t k = read(fd, s->file + got, (size_t)(s->octets - got));
        if (k < 0 && errno == EINTR) continue;
        if (k <= 0) { *why = k ? strerror(errno) : "it ends early"; close(fd); store_end(s); return NULL; }
        got += (u64)k;
    }
    close(fd);
    s->file[s->octets] = 0;
    const char *at = (const char *)s->file, *end = at + s->octets;
    if (strncmp(at, "holonics store\n", 15)) { *why = "it is not a store"; store_end(s); return NULL; }
    at += 15;
    for (;;) {
        const char *line = memchr(at, '\n', (size_t)(end - at));
        if (!line) { *why = "its head has no end"; store_end(s); return NULL; }
        if (!strncmp(at, "values\n", 7)) { at += 7; break; }
        char name[256];
        unsigned long long n;
        unsigned width, word;
        int used = 0;
        if (sscanf(at, "tensor %255s %llu width %u word %u%n", name, &n, &width, &word, &used) != 4 || (word != 32 && word != 64) ||
            width > word || n >> 57) {
            *why = "a line of its head is not a tensor";
            store_end(s);
            return NULL;
        }
        if (s->nt == s->cap) s->cap = s->cap ? 2 * s->cap : 64, s->t = room(s->t, s->cap * sizeof *s->t);
        s->t[s->nt++] = (Tensor){strdup(name), n, NULL, 0, word / 8, width, !strncmp(at + used, " none", 5) ? 1u : 0u, 0};
        at = line + 1;
    }
    u64 off = (u64)(at - (const char *)s->file);
    off = (off + 7) / 8 * 8;
    for (u32 j = 0; j < s->nt; j++) s->t[j].at = off, off += words_of(&s->t[j]) * 8;
    if (off != s->octets) { *why = "its values are not the size its head says"; store_end(s); return NULL; }
    return s;
}

static const Tensor *find(const Store *s, const char *name) {
    for (u32 j = 0; j < s->nt; j++)
        if (!strcmp(s->t[j].name, name)) return &s->t[j];
    fprintf(stderr, "store: no tensor %s\n", name);
    exit(1);
}

u64 store_count(const Store *s, const char *name) { return find(s, name)->n; }
u32 store_width(const Store *s, const char *name) { return find(s, name)->width; }
u32 store_tensors(const Store *s) { return s->nt; }

const char *store_tensor(const Store *s, u32 j, u64 *n, u32 *width, u32 *word) {
    const Tensor *t = &s->t[j];
    *n = t->n, *width = t->width, *word = (u32)(8 * t->size);
    return t->name;
}

static void unpack_part(void *ctx, u32 core, u32 from, u32 to) {
    Store *s = ctx;
    const Tensor *t = s->now;
    u64 word[2], end = (u64)to * CHUNK < t->n ? (u64)to * CHUNK : t->n;
    size_t size = s->tosize;
    (void)core;
    for (u64 i = (u64)from * CHUNK, bit = i * t->width; i < end; i++, bit += t->width) {
        u64 v = 0;
        if (t->width) {
            u32 sh = (u32)(bit & 63);
            u64 at = t->at + (bit >> 6) * 8;
            memcpy(&word[0], s->file + at, 8);
            v = word[0] >> sh;
            if (sh + t->width > 64) memcpy(&word[1], s->file + at + 8, 8), v |= word[1] << (64 - sh);
            if (t->width < 64) v &= (1ull << t->width) - 1;
        }
        if (t->none) v = v ? v - 1 : none_of(size);
        unsigned char *at = (unsigned char *)s->to + i * s->tostride;
        if (size == 4) { u32 x = (u32)v; memcpy(at, &x, 4); }
        else memcpy(at, &v, 8);
    }
}

void store_get(Store *s, const char *name, u64 n, void *first, size_t stride, size_t size) {
    const Tensor *t = find(s, name);
    if (t->n != n) fprintf(stderr, "store: tensor %s holds %llu values, not %llu\n", name, (unsigned long long)t->n, (unsigned long long)n), exit(1);
    if ((size != 4 && size != 8) || t->width > 8 * size) /* a value one on, none at nought, is at most its word: so is a value read */
        fprintf(stderr, "store: tensor %s is %u places wide, too wide for %zu octets\n", name, t->width, size), exit(1);
    s->now = t, s->to = first, s->tostride = stride, s->tosize = size;
    crew_run(s->crew, chunks(n), unpack_part, s);
}

u64 store_end(Store *s) {
    u64 octets = s->octets;
    for (u32 j = 0; j < s->nt; j++) free(s->t[j].name);
    free(s->t), free(s->file), free(s->most), free(s->shifted), free(s->nones), free(s);
    return octets;
}
