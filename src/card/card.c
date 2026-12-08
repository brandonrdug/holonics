/* card.c: the driver, opened at run time (card.h). Only the calls below are used; their declarations are written here, so no header
 * of NVIDIA's is read. */
#define _POSIX_C_SOURCE 200809L
#include "card/card.h"

#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef int Result;                                       /* CUresult: nought is success */
typedef void *Handle;                                     /* CUcontext, CUmodule, CUfunction */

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
    Result (*move)(u64, u64, size_t);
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
} cu;

enum { MODULES = 16, PROCESSORS = 16 };                   /* CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT is 16 */

enum { LANES = 64, MARKS = 16 };                          /* kernels the stand-in can hold; marks in flight at once */

struct Card {
    void *library;                                        /* NULL for the stand-in */
    const CardLane *lane[LANES];
    Handle context, module[MODULES], mark[MARKS];
    u32 modules, processors, marks;
    char name[128];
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
        {&cu.free, "cuMemFree_v2"}, {&cu.put, "cuMemcpyHtoD_v2"}, {&cu.get, "cuMemcpyDtoH_v2"}, {&cu.move, "cuMemcpyDtoD_v2"}, {&cu.launch, "cuLaunchKernel"},
        {&cu.wait, "cuCtxSynchronize"}, {&cu.error, "cuGetErrorString"}, {&cu.host, "cuMemAllocHost_v2"}, {&cu.unhost, "cuMemFreeHost"},
        {&cu.send, "cuMemcpyHtoDAsync_v2"}, {&cu.fetch, "cuMemcpyDtoHAsync_v2"}, {&cu.event, "cuEventCreate"},
        {&cu.unevent, "cuEventDestroy_v2"}, {&cu.record, "cuEventRecord"}, {&cu.reached, "cuEventSynchronize"},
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
    Card *c = calloc(1, sizeof *c);
    if (!c) { fputs("card: out of memory\n", stderr); exit(1); }
    int device, processors = 0;
    c->library = library;
    check(cu.device(&device, 0), "cuDeviceGet");
    check(cu.name(c->name, (int)sizeof c->name, device), "cuDeviceGetName");
    check(cu.attribute(&processors, PROCESSORS, device), "cuDeviceGetAttribute");
    check(cu.context(&c->context, 0, device), "cuCtxCreate");
    for (u32 m = 0; m < MARKS; m++) check(cu.event(&c->mark[m], 2), "cuEventCreate"); /* CU_EVENT_DISABLE_TIMING */
    c->processors = (u32)processors;
    return c;
}

u32 card_lane;

Card *card_here(void) {
    Card *c = calloc(1, sizeof *c);
    if (!c) { fputs("card: out of memory\n", stderr); exit(1); }
    snprintf(c->name, sizeof c->name, "the processor, standing in");
    c->processors = 1;
    return c;
}

void card_close(Card *c) {
    if (!c) return;
    if (!c->library) { free(c); return; }
    for (u32 m = 0; m < MARKS; m++) check(cu.unevent(c->mark[m]), "cuEventDestroy");
    check(cu.destroy(c->context), "cuCtxDestroy");
    dlclose(c->library);
    free(c);
}

const char *card_name(const Card *c) { return c->name; }
u32 card_processors(const Card *c) { return c->processors; }

void card_load(Card *c, const char *module, const CardLane *lanes) {
    if (!c->library) {
        for (; lanes && lanes->name; lanes++) {
            if (c->modules == LANES) { fputs("card: too many kernels for the stand-in\n", stderr); exit(1); }
            c->lane[c->modules++] = lanes;
        }
        return;
    }
    char path[256];
    snprintf(path, sizeof path, "build/card/%s.ptx", module);
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "card: no image at %s (make card)\n", path); exit(1); }
    fseek(f, 0, SEEK_END);
    long size = ftell(f);
    rewind(f);
    char *image = malloc((size_t)size + 1);
    if (!image || fread(image, 1, (size_t)size, f) != (size_t)size) { fprintf(stderr, "card: cannot read %s\n", path); exit(1); }
    image[size] = 0;
    fclose(f);
    if (c->modules == MODULES) { fputs("card: too many modules\n", stderr); exit(1); }
    check(cu.load(&c->module[c->modules++], image), path);
    free(image);
}

u64 card_alloc(Card *c, size_t size) {
    u64 at;
    if (!c->library) {
        void *p = calloc(1, size ? size : 1);
        if (!p) { fputs("card: out of memory\n", stderr); exit(1); }
        return (u64)(uintptr_t)p;
    }
    check(cu.alloc(&at, size ? size : 1), "cuMemAlloc");
    return at;
}

void card_free(Card *c, u64 at) {
    if (!c->library) free((void *)(uintptr_t)at);
    else check(cu.free(at), "cuMemFree");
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

void card_move(Card *c, u64 to, u64 from, size_t size) {
    if (!size) return;
    if (!c->library) memmove((void *)(uintptr_t)to, (const void *)(uintptr_t)from, size);
    else check(cu.move(to, from, size), "cuMemcpyDtoD");
}

void *card_host(Card *c, size_t size) {
    void *p = NULL;
    if (!c->library) p = calloc(1, size ? size : 1);
    else check(cu.host(&p, size ? size : 1), "cuMemAllocHost");
    if (!p) { fputs("card: out of memory\n", stderr); exit(1); }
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

u32 card_mark(Card *c) {
    u32 m = c->marks++ % MARKS;
    if (c->library) check(cu.record(c->mark[m], NULL), "cuEventRecord");
    return m;
}

void card_reached(Card *c, u32 mark) {
    if (c->library) check(cu.reached(c->mark[mark % MARKS]), "cuEventSynchronize");
}

void card_wait(Card *c) {
    if (c->library) check(cu.wait(), "cuCtxSynchronize");
}

void card_launch(Card *c, const char *kernel, u32 blocks, u32 threads, void **args) {
    if (!c->library) {                                    /* the stand-in: every lane in turn, on this core */
        u32 k = 0;
        while (k < c->modules && strcmp(c->lane[k]->name, kernel)) k++;
        if (k == c->modules) { fprintf(stderr, "card: the stand-in holds no kernel %s\n", kernel); exit(1); }
        for (u64 lane = 0; lane < (u64)blocks * threads; lane++) card_lane = (u32)lane, c->lane[k]->lane(args);
        return;
    }
    Handle f = NULL;
    for (u32 m = 0; m < c->modules && !f; m++)
        if (cu.function(&f, c->module[m], kernel)) f = NULL;
    if (!f) { fprintf(stderr, "card: no kernel %s in the loaded modules\n", kernel); exit(1); }
    check(cu.launch(f, blocks, 1, 1, threads, 1, 1, 0, NULL, args, NULL), kernel);
}
