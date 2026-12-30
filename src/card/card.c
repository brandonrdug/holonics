/* card.c: the driver, opened at run time (card.h). Only the calls below are used; their declarations are written here, so no header
 * of NVIDIA's is read. */
#define _DEFAULT_SOURCE
#include "card/card.h"

#include <dlfcn.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>
#include <limits.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef unsigned Result;                                  /* CUresult: nought is success */
typedef void *Handle;                                     /* CUcontext, CUmodule, CUfunction */
typedef struct { unsigned type, id; } Location;                /* CUmemLocation: type 1, a device */
typedef struct {                                          /* CUmemAllocationProp: type 1, memory pinned on the card */
    unsigned type, handles;
    Location location;
    void *win32;
    unsigned char compression, rdma;
    unsigned short usage;
    unsigned char reserved[4];
} Prop;
typedef struct { Location location; unsigned flags; } Access;  /* CUmemAccessDesc: flags 3, read and write */

static struct {
    Result (*init)(unsigned);
    Result (*count)(unsigned *);
    Result (*device)(unsigned *, unsigned);
    Result (*name)(char *, unsigned, unsigned);
    Result (*attribute)(unsigned *, unsigned, unsigned);
    Result (*context)(Handle *, unsigned, unsigned);
    Result (*destroy)(Handle);
    Result (*load)(Handle *, const void *);
    Result (*unload)(Handle);
    Result (*function)(Handle *, Handle, const char *);
    Result (*alloc)(unsigned long long *, size_t);
    Result (*free)(unsigned long long);
    Result (*launch)(Handle, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, Handle, void **, void **);
    Result (*stream_create)(Handle *, unsigned);
    Result (*stream_wait)(Handle);
    Result (*stream_destroy)(Handle);
    Result (*error)(Result, const char **);
    Result (*host)(void **, size_t);
    Result (*unhost)(void *);
    Result (*send)(unsigned long long, const void *, size_t, Handle);
    Result (*fetch)(void *, unsigned long long, size_t, Handle);
    Result (*zero)(unsigned long long, unsigned char, size_t, Handle);
    Result (*total)(size_t *, unsigned);
    Result (*grain)(size_t *, const Prop *, unsigned);
    Result (*reserve)(unsigned long long *, size_t, size_t, unsigned long long, unsigned long long);
    Result (*unreserve)(unsigned long long, size_t);
    Result (*create)(unsigned long long *, size_t, const Prop *, unsigned long long);
    Result (*release)(unsigned long long);
    Result (*map)(unsigned long long, size_t, size_t, unsigned long long, unsigned long long);
    Result (*unmap)(unsigned long long, size_t);
    Result (*access)(unsigned long long, size_t, const Access *, size_t);
    Result (*occupancy)(unsigned *, unsigned *, Handle, void *, size_t, unsigned);
    Result (*info)(size_t *, size_t *);
    Result (*current)(Handle);
} cu;

enum : unsigned { PROCESSORS = 16, THREADS_PER_SM = 39 };    /* CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT, MAX_THREADS_PER_MULTIPROCESSOR */

typedef struct { unsigned long long at; size_t reserved, held; unsigned long long *chunk; size_t *size, n; } Span;
typedef struct { char *name; Handle f; unsigned block; } Kernel; /* a kernel found once: its lanes to a block */
enum : size_t { KHASH_MASK = ((size_t)1 << (CHAR_BIT - 1)) - 1 };

struct Card {                                             /* every table grows by one as it is needed */
    void *library;                                        /* NULL for the stand-in */
    const CardLane **lane;                                /* the stand-in's kernels */
    Handle context, stream, *module;
    Card *rollup;                                         /* optional parent handle receiving stats */
    bool owns_context;
    size_t lanes, modules, kernels, spans;
    unsigned device, processors, threads_per_sm;
    size_t grain;                                         /* the least the card maps at once */
    size_t seconds, nanoseconds, launches;                /* the cores' time waiting on it (copies, waits, the stand-in's lanes),
                                                           * its nanoseconds round the word; and its launches */
    size_t htod_bytes, dtoh_bytes;                        /* host->card and card->host octets crossed */
    size_t io_tag, htod_by[CARD_IO_TAGS], dtoh_by[CARD_IO_TAGS];
    size_t work_gen, done_gen;                            /* queued stream operations and the last mark synced past */
    Kernel *kernel;
    size_t khash[KHASH_MASK + 1];                         /* open-addressed name->kernel+1 cache */
    Span *span;
    char *name;
};

static void *more(void *p, size_t n, size_t size) { return (p = realloc(p, n * size)) ? p : (fputs("card: out of memory\n", stderr), exit(1), p); }

static void check(Result r, const char *what) {
    if (!r) return;
    const char *why = NULL;
    if (cu.error) cu.error(r, &why);
    fprintf(stderr, "card: %s: %s (%u)\n", what, why ? why : "no reason given", r);
    exit(1);
}

static thread_local Handle current; /* the context this thread last made its own: a card is used by one thread at a time */

static void own(Card *c) { /* the card's context this thread's, where another card's was */
    if (c->library && current != c->context) check(cu.current(c->context), "cuCtxSetCurrent"), current = c->context;
}

static bool bind(void *library) {
    struct { void *slot; const char *symbol; } table[] = {
        {&cu.init, "cuInit"}, {&cu.count, "cuDeviceGetCount"}, {&cu.device, "cuDeviceGet"}, {&cu.name, "cuDeviceGetName"},
        {&cu.attribute, "cuDeviceGetAttribute"}, {&cu.context, "cuCtxCreate_v2"}, {&cu.destroy, "cuCtxDestroy_v2"},
        {&cu.load, "cuModuleLoadData"}, {&cu.unload, "cuModuleUnload"}, {&cu.function, "cuModuleGetFunction"}, {&cu.alloc, "cuMemAlloc_v2"},
        {&cu.free, "cuMemFree_v2"}, {&cu.launch, "cuLaunchKernel"},
        {&cu.stream_create, "cuStreamCreate"}, {&cu.stream_wait, "cuStreamSynchronize"}, {&cu.stream_destroy, "cuStreamDestroy_v2"},
        {&cu.error, "cuGetErrorString"}, {&cu.host, "cuMemAllocHost_v2"}, {&cu.unhost, "cuMemFreeHost"},
        {&cu.send, "cuMemcpyHtoDAsync_v2"}, {&cu.fetch, "cuMemcpyDtoHAsync_v2"}, {&cu.zero, "cuMemsetD8Async"},
       
        {&cu.total, "cuDeviceTotalMem_v2"}, {&cu.grain, "cuMemGetAllocationGranularity"}, {&cu.reserve, "cuMemAddressReserve"},
        {&cu.unreserve, "cuMemAddressFree"}, {&cu.create, "cuMemCreate"}, {&cu.release, "cuMemRelease"}, {&cu.map, "cuMemMap"},
        {&cu.unmap, "cuMemUnmap"}, {&cu.access, "cuMemSetAccess"}, {&cu.occupancy, "cuOccupancyMaxPotentialBlockSize"}, {&cu.info, "cuMemGetInfo_v2"},
        {&cu.current, "cuCtxSetCurrent"},
    };
    for (size_t i = 0; i < sizeof table / sizeof *table; i++) {
        void *f = dlsym(library, table[i].symbol);
        if (!f) return false;
        memcpy(table[i].slot, &f, sizeof f);                /* a symbol's address taken as the function it names */
    }
    return true;
}

Card *card_open(const char **why) {
    void *library = dlopen("libcuda.so.1", RTLD_NOW | RTLD_LOCAL);
    if (!library) { *why = "no driver library (libcuda.so.1)"; return NULL; }
    if (!bind(library)) { *why = "the driver library lacks a call this port uses"; dlclose(library); return NULL; }
    unsigned devices = 0;
    if (cu.init(0) || cu.count(&devices) || !devices) { *why = "the driver finds no card"; dlclose(library); return NULL; }
    Card *c = calloc(1, sizeof *c);
    if (!c) { fputs("card: out of memory\n", stderr); exit(1); }
    unsigned device, processors = 0, threads_per_sm = 0;
    c->library = library;
    check(cu.device(&device, 0), "cuDeviceGet");
    c->device = device;
    for (unsigned len = 1;; len++) {                      /* the name, read into room one octet longer until it ends short of it */
        c->name = more(c->name, len + 1u, 1), memset(c->name, 0, len + 1u);
        check(cu.name(c->name, len, device), "cuDeviceGetName");
        if (strlen(c->name) + 1u < len) break;
    }
    check(cu.attribute(&processors, PROCESSORS, device), "cuDeviceGetAttribute");
    check(cu.attribute(&threads_per_sm, THREADS_PER_SM, device), "cuDeviceGetAttribute");
    check(cu.context(&c->context, 0, device), "cuCtxCreate"), current = c->context, c->owns_context = true;
    check(cu.stream_create(&c->stream, 1), "cuStreamCreate"); /* CU_STREAM_NON_BLOCKING */
    Prop p = {1, 0, {1, device}, NULL, 0, 0, 0, {0}};
    check(cu.grain(&c->grain, &p, 1), "cuMemGetAllocationGranularity"); /* CU_MEM_ALLOC_GRANULARITY_RECOMMENDED */
    c->processors = processors;
    c->threads_per_sm = threads_per_sm ? threads_per_sm : 1;
    return c;
}

Card *card_stream(Card *parent) {
    if (!parent) return NULL;
    if (!parent->library) return card_here();
    own(parent);
    Card *c = calloc(1, sizeof *c);
    if (!c) { fputs("card: out of memory\n", stderr); exit(1); }
    c->library = parent->library;
    c->context = parent->context;
    c->owns_context = false;
    c->device = parent->device;
    c->processors = parent->processors;
    c->threads_per_sm = parent->threads_per_sm;
    c->grain = parent->grain;
    c->name = strdup(parent->name);
    check(cu.stream_create(&c->stream, 1), "cuStreamCreate"); /* CU_STREAM_NON_BLOCKING */
    return c;
}

void card_rollup_to(Card *child, Card *parent) {
    if (child && child != parent) child->rollup = parent;
}

size_t card_lane, card_lanes;

Card *card_here(void) {
    Card *c = calloc(1, sizeof *c);
    if (!c) { fputs("card: out of memory\n", stderr); exit(1); }
    c->name = strdup("the processor, standing in");
    c->processors = 1;
    c->threads_per_sm = 1;
    c->grain = (size_t)sysconf(_SC_PAGESIZE);
    return c;
}

void card_close(Card *c) {
    if (!c) return;
    own(c);
    for (size_t j = 0; j < c->spans; j++)
        if (c->span[j].at) card_unspan(c, c->span[j].at);
    if (c->library) {
        if (c->stream) check(cu.stream_wait(c->stream), "cuStreamSynchronize"), check(cu.stream_destroy(c->stream), "cuStreamDestroy");
        if (c->owns_context) {
            check(cu.destroy(c->context), "cuCtxDestroy");
            if (current == c->context) current = NULL;
            dlclose(c->library);
        } else {
            for (size_t m = 0; m < c->modules; m++)
                if (c->module[m]) check(cu.unload(c->module[m]), "cuModuleUnload");
        }
    }
    for (size_t k = 0; k < c->kernels; k++) free(c->kernel[k].name);
    free(c->lane), free(c->module), free(c->kernel), free(c->span), free(c->name), free(c);
}

const char *card_name(const Card *c) { return c->name; }
bool card_stands_in(const Card *c) { return c && !c->library; }
size_t card_processors(const Card *c) { return c->processors; }
size_t card_threads_per_sm(const Card *c) { return c && c->threads_per_sm ? c->threads_per_sm : 1; }

static const Kernel *kernel_of(Card *c, const char *name);

size_t card_resident(Card *c, const char *kernel) { /* the lanes of a kernel the card holds at once: a striding launch's room */
    if (!c->library) return 1;
    return c->processors * kernel_of(c, kernel)->block;
}

size_t card_spare(Card *c) {
    own(c);
    if (!c->library) return ~(size_t)0;
    size_t room, total;
    check(cu.info(&room, &total), "cuMemGetInfo");
    return room;
}

size_t card_total(Card *c) {
    own(c);
    if (!c->library) return ~(size_t)0;
    size_t total = 0;
    check(cu.total(&total, c->device), "cuDeviceTotalMem");
    return total;
}

void card_load(Card *c, const char *module, const CardLane *lanes) {
    own(c);
    if (!c->library) {
        for (; lanes && lanes->name; lanes++) c->lane = more(c->lane, c->lanes + 1u, sizeof *c->lane), c->lane[c->lanes++] = lanes;
        return;
    }
    size_t length = (size_t)snprintf(NULL, 0, "build/card/%s.ptx", module) + 1u;
    char *path = more(NULL, length, 1);
    snprintf(path, length, "build/card/%s.ptx", module);
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "card: no image at %s (make card)\n", path); exit(1); }
    fseek(f, 0, SEEK_END);
    long size = ftell(f);
    rewind(f);
    char *image = malloc((size_t)size + 1);
    if (!image || fread(image, 1, (size_t)size, f) != (size_t)size) { fprintf(stderr, "card: cannot read %s\n", path); exit(1); }
    image[size] = 0;
    fclose(f);
    c->module = more(c->module, c->modules + 1u, sizeof *c->module);
    check(cu.load(&c->module[c->modules++], image), path);
    free(image), free(path);
}

size_t card_alloc(Card *c, size_t size) {
    own(c);
    unsigned long long at;
    if (!c->library) {
        void *p = calloc(1, size ? size : 1);
        if (!p) { fputs("card: out of memory\n", stderr); exit(1); }
        return (size_t)p;
    }
    check(cu.alloc(&at, size ? size : 1), "cuMemAlloc");
    return at;
}

void card_free(Card *c, size_t at) {
    own(c);
    if (!c->library) free((void *)at);
    else check(cu.free(at), "cuMemFree");
}

/* A span: address room for as much as the card holds, reserved at once, and memory mapped at its end as it is asked for, in steps
 * of the card's own grain, so it grows where it lies and nothing is copied or held twice. The stand-in reserves the processor's
 * memory and opens its pages as asked. */
size_t card_span(Card *c) {
    own(c);
    size_t j = 0;
    while (j < c->spans && c->span[j].at) j++;
    if (j == c->spans) c->span = more(c->span, ++c->spans, sizeof *c->span), c->span[j] = (Span){0};
    Span *s = &c->span[j];
    if (!c->library) {
        s->reserved = (size_t)sysconf(_SC_PHYS_PAGES) * (size_t)sysconf(_SC_PAGESIZE);
        void *p = mmap(NULL, s->reserved, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        if (p == MAP_FAILED) { fputs("card: the stand-in cannot reserve a span\n", stderr); exit(1); }
        return s->at = (size_t)p;
    }
    check(cu.total(&s->reserved, c->device), "cuDeviceTotalMem");
    s->reserved = (s->reserved + c->grain - 1) / c->grain * c->grain;
    check(cu.reserve(&s->at, s->reserved, 0, 0, 0), "cuMemAddressReserve");
    return s->at;
}

static Span *span_at(Card *c, size_t at) {
    for (size_t j = 0; j < c->spans; j++)
        if (c->span[j].at == at) return &c->span[j];
    fputs("card: no span there\n", stderr);
    exit(1);
}

size_t card_hold(Card *c, size_t at, size_t size) {
    own(c);
    Span *s = span_at(c, at);
    if (size <= s->held) return s->held;
    size_t step = (size - s->held + c->grain - 1) / c->grain * c->grain;
    if (step > s->reserved - s->held) step = s->reserved - s->held;
    if (s->held + step < size) { fputs("card: a span passes the card's memory\n", stderr); exit(1); }
    if (!c->library) {
        if (mprotect((void *)(s->at + s->held), step, PROT_READ | PROT_WRITE)) { fputs("card: the stand-in cannot hold more\n", stderr); exit(1); }
        return s->held += step;
    }
    size_t want = s->held + step, cap = c->grain << (1 << 1 << 1);
    if (!cap) cap = c->grain;
    Prop p = {1, 0, {1, c->device}, NULL, 0, 0, 0, {0}};
    Access a = {{1, c->device}, 3};
    while (s->held < want) {
        size_t part = want - s->held;
        if (part > cap) part = cap;
        unsigned long long h;
        check(cu.create(&h, part, &p, 0), "cuMemCreate");
        check(cu.map(s->at + s->held, part, 0, h, 0), "cuMemMap");
        check(cu.access(s->at + s->held, part, &a, 1), "cuMemSetAccess");
        s->chunk = more(s->chunk, s->n + 1u, sizeof *s->chunk), s->size = more(s->size, s->n + 1u, sizeof *s->size);
        s->chunk[s->n] = h, s->size[s->n++] = part, s->held += part;
    }
    return s->held;
}

size_t card_trim(Card *c, size_t at, size_t size) {
    own(c);
    Span *s = span_at(c, at);
    if (size >= s->held) return s->held;
    size_t keep = size ? (size + c->grain - 1) / c->grain * c->grain : 0;
    if (keep >= s->held) return s->held;
    if (!c->library) {
        size_t drop = s->held - keep;
        (void)madvise((void *)(s->at + keep), drop, MADV_DONTNEED);
        if (mprotect((void *)(s->at + keep), drop, PROT_NONE)) { fputs("card: the stand-in cannot trim a span\n", stderr); exit(1); }
        return s->held = keep;
    }
    if (!s->n || s->held - s->size[s->n - 1] < keep) return s->held;
    card_wait(c);
    while (s->n && s->held - s->size[s->n - 1] >= keep) {
        size_t part = s->size[--s->n];
        s->held -= part;
        check(cu.unmap(s->at + s->held, part), "cuMemUnmap");
        check(cu.release(s->chunk[s->n]), "cuMemRelease");
    }
    return s->held;
}

void card_unspan(Card *c, size_t at) {
    own(c);
    Span *s = span_at(c, at);
    if (!c->library) munmap((void *)s->at, s->reserved);
    else {
        card_wait(c);
        size_t off = 0;
        for (size_t j = 0; j < s->n; off += s->size[j], j++) check(cu.unmap(s->at + off, s->size[j]), "cuMemUnmap"), check(cu.release(s->chunk[j]), "cuMemRelease");
        check(cu.unreserve(s->at, s->reserved), "cuMemAddressFree");
    }
    free(s->chunk), free(s->size);
    *s = (Span){0};
}

static struct timespec now(void) {
    struct timespec t = {0};
    return clock_gettime(CLOCK_MONOTONIC, &t), t;
}

static void spent_since(Card *c, struct timespec t0) {
    struct timespec t = now();
    size_t ten = ((size_t)1 << (1 + 1 + 1)) + 1 + 1, k3 = ten * ten * ten, billion = k3 * k3 * k3;
    size_t ds = (size_t)(t.tv_sec - t0.tv_sec);
    size_t dn = (size_t)t.tv_nsec >= (size_t)t0.tv_nsec
                    ? (size_t)t.tv_nsec - (size_t)t0.tv_nsec
                    : (ds--, billion + (size_t)t.tv_nsec - (size_t)t0.tv_nsec);
    c->seconds += ds;
    c->nanoseconds += dn;
    if (c->nanoseconds >= billion) c->seconds++, c->nanoseconds -= billion;
    if (c->rollup) {
        c->rollup->seconds += ds;
        c->rollup->nanoseconds += dn;
        if (c->rollup->nanoseconds >= billion) c->rollup->seconds++, c->rollup->nanoseconds -= billion;
    }
}

size_t card_waited(const Card *c, size_t *launches, size_t *nanoseconds) { return *launches = c->launches, *nanoseconds = c->nanoseconds, c->seconds; }
void card_io_bytes(const Card *c, size_t *htod, size_t *dtoh) {
    if (htod) *htod = c ? c->htod_bytes : 0;
    if (dtoh) *dtoh = c ? c->dtoh_bytes : 0;
}

size_t card_io_tag(Card *c, size_t tag) {
    if (!c) return CARD_IO_OTHER;
    size_t prev = c->io_tag;
    c->io_tag = tag < CARD_IO_TAGS ? tag : CARD_IO_OTHER;
    return prev;
}

void card_io_breakdown(const Card *c, size_t htod[CARD_IO_TAGS], size_t dtoh[CARD_IO_TAGS]) {
    for (size_t i = 0; i < CARD_IO_TAGS; i++) {
        if (htod) htod[i] = c ? c->htod_by[i] : 0;
        if (dtoh) dtoh[i] = c ? c->dtoh_by[i] : 0;
    }
}

void card_put(Card *c, size_t at, const void *from, size_t size) {
    own(c);
    struct timespec t = now();
    if (!size) return;
    c->htod_bytes += size;
    c->htod_by[c->io_tag] += size;
    if (c->rollup) c->rollup->htod_bytes += size, c->rollup->htod_by[c->io_tag] += size;
    if (!c->library) memcpy((void *)at, from, size);
    else check(cu.send(at, from, size, c->stream), "cuMemcpyHtoDAsync"), check(cu.stream_wait(c->stream), "cuStreamSynchronize");
    c->done_gen = c->work_gen;
    spent_since(c, t);
}

void card_zero(Card *c, size_t at, size_t size) {
    own(c);
    if (!size) return;
    c->work_gen++;
    if (!c->library) memset((void *)at, 0, size);
    else check(cu.zero(at, 0, size, c->stream), "cuMemsetD8Async");
}

void card_get(Card *c, void *to, size_t at, size_t size) {
    own(c);
    struct timespec t = now();
    if (!size) return;
    c->dtoh_bytes += size;
    c->dtoh_by[c->io_tag] += size;
    if (c->rollup) c->rollup->dtoh_bytes += size, c->rollup->dtoh_by[c->io_tag] += size;
    if (!c->library) memcpy(to, (const void *)at, size);
    else check(cu.fetch(to, at, size, c->stream), "cuMemcpyDtoHAsync"), check(cu.stream_wait(c->stream), "cuStreamSynchronize");
    c->done_gen = c->work_gen;
    spent_since(c, t);
}

void *card_host(Card *c, size_t size) {
    own(c);
    void *p = NULL;
    if (!c->library) p = calloc(1, size ? size : 1);
    else check(cu.host(&p, size ? size : 1), "cuMemAllocHost");
    if (!p) { fputs("card: out of memory\n", stderr); exit(1); }
    return p;
}

void card_unhost(Card *c, void *p) {
    own(c);
    if (!c->library) free(p);
    else if (p) check(cu.unhost(p), "cuMemFreeHost");
}

void card_send(Card *c, size_t at, const void *from, size_t size) {
    own(c);
    if (!size) return;
    c->htod_bytes += size;
    c->htod_by[c->io_tag] += size;
    if (c->rollup) c->rollup->htod_bytes += size, c->rollup->htod_by[c->io_tag] += size;
    c->work_gen++;
    if (!c->library) memcpy((void *)at, from, size);
    else check(cu.send(at, from, size, c->stream), "cuMemcpyHtoDAsync");
}

void card_fetch(Card *c, void *to, size_t at, size_t size) {
    own(c);
    if (!size) return;
    c->dtoh_bytes += size;
    c->dtoh_by[c->io_tag] += size;
    if (c->rollup) c->rollup->dtoh_bytes += size, c->rollup->dtoh_by[c->io_tag] += size;
    c->work_gen++;
    if (!c->library) memcpy(to, (const void *)at, size);
    else check(cu.fetch(to, at, size, c->stream), "cuMemcpyDtoHAsync");
}

void card_wait(Card *c) {
    own(c);
    struct timespec t = now();
    if (c->library) check(cu.stream_wait(c->stream), "cuStreamSynchronize");
    c->done_gen = c->work_gen;
    spent_since(c, t);
}

size_t card_mark(const Card *c) { return c->work_gen; }

void card_wait_for(Card *c, size_t mark) {
    if (c->done_gen < mark) card_wait(c);
}

/* A kernel is found the first time it is asked for, and the card is asked then how many of its lanes to a block keep the most of
 * its processors busy, given what the kernel itself takes (registers, memory), and how many lanes that is at once. */
static size_t khash_of(const char *s) {
    size_t h = (size_t)s[0];
    for (size_t i = 0; s[i]; i++) h = (h << 1) + h + (unsigned char)s[i];
    return h & KHASH_MASK;
}

static const Kernel *kernel_of(Card *c, const char *name) {
    size_t h = khash_of(name);
    for (size_t step = 0; step <= KHASH_MASK; step++) {
        size_t slot = c->khash[(h + step) & KHASH_MASK];
        if (!slot) break;
        if (!strcmp(c->kernel[slot - 1].name, name)) return &c->kernel[slot - 1];
    }
    Handle f = NULL;
    for (size_t m = 0; m < c->modules && !f; m++)
        if (cu.function(&f, c->module[m], name)) f = NULL;
    unsigned grid = 0, block = 0;
    if (f) check(cu.occupancy(&grid, &block, f, NULL, 0, 0), name);
    if (!grid || !block) { fprintf(stderr, "card: no kernel %s the card can run in the loaded modules\n", name); exit(1); }
    c->kernel = more(c->kernel, c->kernels + 1u, sizeof *c->kernel);
    c->kernel[c->kernels] = (Kernel){strdup(name), f, block};
    size_t idx = c->kernels++;
    for (size_t step = 0; step <= KHASH_MASK; step++) {
        size_t *p = &c->khash[(h + step) & KHASH_MASK];
        if (!*p) { *p = idx + 1; break; }
    }
    return &c->kernel[idx];
}


void card_run(Card *c, const char *kernel, size_t lanes, void **args) {
    own(c);
    if (!lanes) return;
    c->launches++;
    if (c->rollup) c->rollup->launches++;
    c->work_gen++;
    if (!c->library) {                                    /* the stand-in: every lane in turn, on this core */
        struct timespec t = now();
        size_t k = 0;
        while (k < c->lanes && strcmp(c->lane[k]->name, kernel)) k++;
        if (k == c->lanes) { fprintf(stderr, "card: the stand-in holds no kernel %s\n", kernel); exit(1); }
        card_lanes = lanes;
        for (size_t lane = 0; lane < lanes; lane++) card_lane = lane, c->lane[k]->lane(args);
        spent_since(c, t);
        return;
    }
    const Kernel *k = kernel_of(c, kernel);
    size_t block = k->block; /* too few lanes to fill every processor at its block: halved till they do, while it halves */
    while (!(block & 1) && lanes / block < c->processors) block >>= 1;
    size_t grid = lanes / block + (lanes % block != 0);           /* the driver counts blocks in its own unsigned */
    check(grid > ~0u ? 1 : cu.launch(k->f, (unsigned)grid, 1, 1, (unsigned)block, 1, 1, 0, c->stream, args, NULL), kernel);
}
