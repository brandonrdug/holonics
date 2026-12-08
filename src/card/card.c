/* card.c: the driver, opened at run time (card.h). Only the calls below are used; their declarations are written here, so no header
 * of NVIDIA's is read. */
#define _GNU_SOURCE
#include "card/card.h"
#include "number/number.h"

#include <dlfcn.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef int Result;                                       /* CUresult: nought is success */
typedef void *Handle;                                     /* CUcontext, CUmodule, CUfunction */
typedef struct { int type, id; } Location;                /* CUmemLocation: type 1, a device */
typedef struct {                                          /* CUmemAllocationProp: type 1, memory pinned on the card */
    int type, handles;
    Location location;
    void *win32;
    unsigned char compression, rdma;
    unsigned short usage;
    unsigned char reserved[4];
} Prop;
typedef struct { Location location; int flags; } Access;  /* CUmemAccessDesc: flags 3, read and write */

static struct {
    Result (*init)(unsigned);
    Result (*count)(int *);
    Result (*device)(int *, int);
    Result (*name)(char *, int, int);
    Result (*attribute)(int *, int, int);
    Result (*context)(Handle *, unsigned, int);
    Result (*destroy)(Handle);
    Result (*load)(Handle *, const void *);
    Result (*function)(Handle *, Handle, const char *);
    Result (*alloc)(u64 *, size_t);
    Result (*free)(u64);
    Result (*put)(u64, const void *, size_t);
    Result (*get)(void *, u64, size_t);
    Result (*launch)(Handle, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, Handle, void **, void **);
    Result (*wait)(void);
    Result (*error)(Result, const char **);
    Result (*host)(void **, size_t);
    Result (*unhost)(void *);
    Result (*send)(u64, const void *, size_t, Handle);
    Result (*fetch)(void *, u64, size_t, Handle);
    Result (*event)(Handle *, unsigned);
    Result (*unevent)(Handle);
    Result (*record)(Handle, Handle);
    Result (*reached)(Handle);
    Result (*total)(size_t *, int);
    Result (*grain)(size_t *, const Prop *, int);
    Result (*reserve)(u64 *, size_t, size_t, u64, unsigned long long);
    Result (*unreserve)(u64, size_t);
    Result (*create)(unsigned long long *, size_t, const Prop *, unsigned long long);
    Result (*release)(unsigned long long);
    Result (*map)(u64, size_t, size_t, unsigned long long, unsigned long long);
    Result (*unmap)(u64, size_t);
    Result (*access)(u64, size_t, const Access *, size_t);
    Result (*fit)(int *, int *, Handle, size_t (*)(int), size_t, int);
} cu;

/* The driver's own names for the values this port passes it, as its header states them. */
enum { CU_DEVICE_ATTRIBUTE_MAX_GRID_DIM_X = 5, CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT = 16, CU_EVENT_DISABLE_TIMING = 2, CU_MEM_ALLOCATION_TYPE_PINNED = 1,
       CU_MEM_LOCATION_TYPE_DEVICE = 1, CU_MEM_ACCESS_FLAGS_PROT_READWRITE = 3, CU_MEM_ALLOC_GRANULARITY_RECOMMENDED = 1 };

typedef struct { u64 at; size_t reserved, held; unsigned long long *chunk; size_t *size; u32 n, cap; } Span;
typedef struct { const char *name; Handle function; u32 block; u64 wave; } Kernel; /* lanes to a block, and run at once */

struct Card {
    void *library;                                        /* NULL for the stand-in */
    const CardLane **lane; u32 lanes, lanecap;            /* the stand-in's kernels */
    Handle context, *module; u32 modules, modulecap;
    Kernel *kernel; u32 kernels, kernelcap;               /* each kernel launched, as the driver states it */
    Handle *mark; u32 inflight, marks, markcap;           /* events: those of the marks in flight, in order, then the free */
    u32 processors;
    u64 grid;                                             /* the most blocks a launch holds */
    int device;
    size_t grain;                                         /* the least the card maps at once */
    Span *span; u32 spans, spancap;
    char *name;
};

static void check(Result r, const char *what) {
    if (!r) return;
    const char *why = NULL;
    if (cu.error) cu.error(r, &why);
    fprintf(stderr, "card: %s: %s (%d)\n", what, why ? why : "no reason given", r);
    exit(1);
}

static int bind(void *library) {
    struct { void *slot; const char *symbol; } table[] = {
        {&cu.init, "cuInit"}, {&cu.count, "cuDeviceGetCount"}, {&cu.device, "cuDeviceGet"}, {&cu.name, "cuDeviceGetName"},
        {&cu.attribute, "cuDeviceGetAttribute"}, {&cu.context, "cuCtxCreate_v2"}, {&cu.destroy, "cuCtxDestroy_v2"},
        {&cu.load, "cuModuleLoadData"}, {&cu.function, "cuModuleGetFunction"}, {&cu.alloc, "cuMemAlloc_v2"},
        {&cu.free, "cuMemFree_v2"}, {&cu.put, "cuMemcpyHtoD_v2"}, {&cu.get, "cuMemcpyDtoH_v2"}, {&cu.launch, "cuLaunchKernel"},
        {&cu.wait, "cuCtxSynchronize"}, {&cu.error, "cuGetErrorString"}, {&cu.host, "cuMemAllocHost_v2"}, {&cu.unhost, "cuMemFreeHost"},
        {&cu.send, "cuMemcpyHtoDAsync_v2"}, {&cu.fetch, "cuMemcpyDtoHAsync_v2"}, {&cu.event, "cuEventCreate"},
        {&cu.unevent, "cuEventDestroy_v2"}, {&cu.record, "cuEventRecord"}, {&cu.reached, "cuEventSynchronize"},
        {&cu.total, "cuDeviceTotalMem_v2"}, {&cu.grain, "cuMemGetAllocationGranularity"}, {&cu.reserve, "cuMemAddressReserve"},
        {&cu.unreserve, "cuMemAddressFree"}, {&cu.create, "cuMemCreate"}, {&cu.release, "cuMemRelease"}, {&cu.map, "cuMemMap"},
        {&cu.unmap, "cuMemUnmap"}, {&cu.access, "cuMemSetAccess"}, {&cu.fit, "cuOccupancyMaxPotentialBlockSize"},
    };
    for (size_t i = 0; i < sizeof table / sizeof *table; i++) {
        void *f = dlsym(library, table[i].symbol);
        if (!f) return 0;
        memcpy(table[i].slot, &f, sizeof f);                /* a symbol's address taken as the function it names */
    }
    return 1;
}

Card *card_open(const char **why) {
    void *library = dlopen("libcuda.so.1", RTLD_NOW | RTLD_LOCAL);
    if (!library) { *why = "no driver library (libcuda.so.1)"; return NULL; }
    if (!bind(library)) { *why = "the driver library lacks a call this port uses"; dlclose(library); return NULL; }
    int devices = 0;
    if (cu.init(0) || cu.count(&devices) || devices < 1) { *why = "the driver finds no card"; dlclose(library); return NULL; }
    Card *c = nought(1, sizeof *c);
    int device, processors = 0, grid = 0;
    c->library = library;
    check(cu.device(&device, 0), "cuDeviceGet");
    c->device = device;
    for (size_t size = 1; !c->name || strlen(c->name) + 1 == size;) /* the name, in as much room as it takes */
        size += size, c->name = resized(c->name, size, 1), check(cu.name(c->name, (int)size, device), "cuDeviceGetName");
    check(cu.attribute(&processors, CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT, device), "cuDeviceGetAttribute");
    check(cu.attribute(&grid, CU_DEVICE_ATTRIBUTE_MAX_GRID_DIM_X, device), "cuDeviceGetAttribute"), c->grid = (u64)grid;
    check(cu.context(&c->context, 0, device), "cuCtxCreate");
    Prop p = {CU_MEM_ALLOCATION_TYPE_PINNED, 0, {CU_MEM_LOCATION_TYPE_DEVICE, device}, NULL, 0, 0, 0, {0}};
    check(cu.grain(&c->grain, &p, CU_MEM_ALLOC_GRANULARITY_RECOMMENDED), "cuMemGetAllocationGranularity");
    c->processors = (u32)processors;
    return c;
}

u32 card_lane;

Card *card_here(void) {
    Card *c = nought(1, sizeof *c);
    if (!(c->name = strdup("the processor, standing in"))) refuse("memory");
    c->processors = 1;
    c->grain = (size_t)sysconf(_SC_PAGESIZE);
    return c;
}

void card_close(Card *c) {
    if (!c) return;
    for (u32 j = 0; j < c->spans; j++)
        if (c->span[j].at) card_unspan(c, c->span[j].at);
    for (u32 m = 0; c->library && m < c->marks; m++) check(cu.unevent(c->mark[m]), "cuEventDestroy");
    if (c->library) check(cu.destroy(c->context), "cuCtxDestroy"), dlclose(c->library);
    free(c->lane), free(c->module), free(c->kernel), free(c->mark), free(c->span), free(c->name);
    free(c);
}

const char *card_name(const Card *c) { return c->name; }
u32 card_processors(const Card *c) { return c->processors; }

void card_load(Card *c, const char *module, const CardLane *lanes) {
    if (!c->library) {
        for (; lanes && lanes->name; lanes++) c->lane = room_for(c->lane, &c->lanecap, c->lanes + 1, sizeof *c->lane), c->lane[c->lanes++] = lanes;
        return;
    }
    char *path;
    if (asprintf(&path, "build/card/%s.ptx", module) < 0) refuse("memory");
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "card: no image at %s (make card)\n", path); exit(1); }
    fseek(f, 0, SEEK_END);
    long size = ftell(f);
    rewind(f);
    char *image = resized(NULL, (size_t)size + 1, 1);
    if (fread(image, 1, (size_t)size, f) != (size_t)size) { fprintf(stderr, "card: cannot read %s\n", path); exit(1); }
    image[size] = 0;
    fclose(f);
    c->module = room_for(c->module, &c->modulecap, c->modules + 1, sizeof *c->module);
    check(cu.load(&c->module[c->modules++], image), path);
    free(image), free(path);
}

u64 card_alloc(Card *c, size_t size) {
    u64 at;
    if (!c->library) return (u64)(uintptr_t)nought(1, size);
    check(cu.alloc(&at, size ? size : 1), "cuMemAlloc");
    return at;
}

void card_free(Card *c, u64 at) {
    if (!c->library) free((void *)(uintptr_t)at);
    else check(cu.free(at), "cuMemFree");
}

/* A span: address room for all the card holds, reserved at once, memory mapped at its end as asked, in the card's grains, so it grows
 * where it lies and nothing is copied or held twice. The stand-in reserves the processor's memory and opens its pages as asked. */
u64 card_span(Card *c) {
    u32 j = 0;
    while (j < c->spans && c->span[j].at) j++;
    if (j == c->spans) c->span = room_for(c->span, &c->spancap, c->spans + 1, sizeof *c->span), c->span[c->spans++] = (Span){0};
    Span *s = &c->span[j];
    if (!c->library) {
        s->reserved = (size_t)sysconf(_SC_PHYS_PAGES) * (size_t)sysconf(_SC_PAGESIZE);
        void *p = mmap(NULL, s->reserved, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        if (p == MAP_FAILED) { fputs("card: the stand-in cannot reserve a span\n", stderr); exit(1); }
        return s->at = (u64)(uintptr_t)p;
    }
    check(cu.total(&s->reserved, c->device), "cuDeviceTotalMem");
    s->reserved = (s->reserved + c->grain - 1) / c->grain * c->grain;
    check(cu.reserve(&s->at, s->reserved, 0, 0, 0), "cuMemAddressReserve");
    return s->at;
}

static Span *span_at(Card *c, u64 at) {
    for (u32 j = 0; j < c->spans; j++)
        if (c->span[j].at == at) return &c->span[j];
    fputs("card: no span there\n", stderr);
    exit(1);
}

size_t card_hold(Card *c, u64 at, size_t size) {
    Span *s = span_at(c, at);
    if (size <= s->held) return s->held;
    size_t step = (size - s->held + c->grain - 1) / c->grain * c->grain;
    if (step > s->reserved - s->held) step = s->reserved - s->held;
    if (s->held + step < size) { fputs("card: a span passes the card's memory\n", stderr); exit(1); }
    if (!c->library) {
        if (mprotect((void *)(uintptr_t)(s->at + s->held), step, PROT_READ | PROT_WRITE)) { fputs("card: the stand-in cannot hold more\n", stderr); exit(1); }
    } else {
        unsigned long long h;
        Prop p = {CU_MEM_ALLOCATION_TYPE_PINNED, 0, {CU_MEM_LOCATION_TYPE_DEVICE, c->device}, NULL, 0, 0, 0, {0}};
        Access a = {{CU_MEM_LOCATION_TYPE_DEVICE, c->device}, CU_MEM_ACCESS_FLAGS_PROT_READWRITE};
        check(cu.create(&h, step, &p, 0), "cuMemCreate");
        check(cu.map(s->at + s->held, step, 0, h, 0), "cuMemMap");
        check(cu.access(s->at + s->held, step, &a, 1), "cuMemSetAccess");
        u32 cap = s->cap;
        s->chunk = room_for(s->chunk, &cap, s->n + 1, sizeof *s->chunk), s->size = room_for(s->size, &s->cap, s->n + 1, sizeof *s->size);
        s->chunk[s->n] = h, s->size[s->n++] = step;
    }
    return s->held += step;
}

void card_unspan(Card *c, u64 at) {
    Span *s = span_at(c, at);
    if (!c->library) munmap((void *)(uintptr_t)s->at, s->reserved);
    else {
        card_wait(c);
        size_t off = 0;
        for (u32 j = 0; j < s->n; off += s->size[j], j++) check(cu.unmap(s->at + off, s->size[j]), "cuMemUnmap"), check(cu.release(s->chunk[j]), "cuMemRelease");
        check(cu.unreserve(s->at, s->reserved), "cuMemAddressFree");
    }
    free(s->chunk), free(s->size);
    *s = (Span){0};
}

void card_put(Card *c, u64 at, const void *from, size_t size) {
    if (!size) return;
    if (!c->library) memcpy((void *)(uintptr_t)at, from, size);
    else check(cu.put(at, from, size), "cuMemcpyHtoD");
}

void card_get(Card *c, void *to, u64 at, size_t size) {
    if (!size) return;
    if (!c->library) memcpy(to, (const void *)(uintptr_t)at, size);
    else check(cu.get(to, at, size), "cuMemcpyDtoH");
}

void *card_host(Card *c, size_t size) {
    void *p = NULL;
    if (!c->library) return nought(1, size);
    check(cu.host(&p, size ? size : 1), "cuMemAllocHost");
    return p;
}

void card_unhost(Card *c, void *p) {
    if (!c->library) free(p);
    else if (p) check(cu.unhost(p), "cuMemFreeHost");
}

void card_send(Card *c, u64 at, const void *from, size_t size) {
    if (!size) return;
    if (!c->library) memcpy((void *)(uintptr_t)at, from, size);
    else check(cu.send(at, from, size, NULL), "cuMemcpyHtoDAsync");
}

void card_fetch(Card *c, void *to, u64 at, size_t size) {
    if (!size) return;
    if (!c->library) memcpy(to, (const void *)(uintptr_t)at, size);
    else check(cu.fetch(to, at, size, NULL), "cuMemcpyDtoHAsync");
}

/* Marks go in launch order: reaching one reaches those before, and reaching the last frees every event (as many as were in flight). */
u64 card_mark(Card *c) {
    if (c->library && c->inflight == c->marks)
        c->mark = room_for(c->mark, &c->markcap, c->marks + 1, sizeof *c->mark), check(cu.event(&c->mark[c->marks++], CU_EVENT_DISABLE_TIMING), "cuEventCreate");
    if (c->library) check(cu.record(c->mark[c->inflight], NULL), "cuEventRecord");
    return c->inflight++;
}

void card_reached(Card *c, u64 mark) {
    if (c->library) check(cu.reached(c->mark[mark]), "cuEventSynchronize");
    if (mark + 1 == c->inflight) c->inflight = 0;
}

void card_wait(Card *c) {
    if (c->library) check(cu.wait(), "cuCtxSynchronize"), c->inflight = 0;
}

/* A kernel as the driver states it for its registers: the block that holds the card fullest, and the lanes it runs at once (the
 * stand-in runs them all on the processor before it returns: none beside it). */
static Kernel *kernel_of(Card *c, const char *name) {
    for (u32 k = 0; k < c->kernels; k++)
        if (!strcmp(c->kernel[k].name, name)) return &c->kernel[k];
    c->kernel = room_for(c->kernel, &c->kernelcap, c->kernels + 1, sizeof *c->kernel), c->kernel[c->kernels] = (Kernel){name, NULL, 1, 0};
    Kernel *k = &c->kernel[c->kernels++];
    for (u32 j = 0; j < c->lanes && !k->function; j++)  /* the stand-in's */
        if (!strcmp(c->lane[j]->name, name)) k->function = (Handle)c->lane[j];
    for (u32 m = 0; m < c->modules && !k->function; m++)
        if (cu.function(&k->function, c->module[m], name)) k->function = NULL;
    if (!k->function) { fprintf(stderr, "card: no kernel %s in what it loaded\n", name); exit(1); }
    int grid = 0, block = 0;
    if (c->library) check(cu.fit(&grid, &block, k->function, NULL, 0, 0), "cuOccupancyMaxPotentialBlockSize"), *k = (Kernel){name, k->function, (u32)block, (u64)grid * (u64)block};
    return k;
}

u64 card_wave(Card *c, const char *kernel) { return kernel_of(c, kernel)->wave; }

void card_launch(Card *c, const char *kernel, u64 lanes, void **args) {
    if (!lanes) return;
    Kernel *k = kernel_of(c, kernel);
    if (!c->library) {                                    /* the stand-in: every lane in turn, on this core */
        const CardLane *l = (const CardLane *)k->function;
        for (u64 lane = 0; lane < lanes; lane++) card_lane = (u32)lane, l->lane(args);
        return;
    }
    u64 threads = lanes < k->block ? lanes : k->block, blocks = (lanes + threads - 1) / threads;
    if (blocks > c->grid) { fprintf(stderr, "card: %s asks more blocks than a launch holds\n", kernel); exit(1); }
    check(cu.launch(k->function, (unsigned)blocks, 1, 1, (unsigned)threads, 1, 1, 0, NULL, args, NULL), kernel);
}
