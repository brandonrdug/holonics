/* card.c: the driver, opened at run time (card.h). Only the calls below are used; their declarations are written here, so no header
 * of NVIDIA's is read. */
#define _POSIX_C_SOURCE 200809L
#include "card/card.h"

#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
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
    Result (*launch)(Handle, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, Handle, void **, void **);
    Result (*wait)(void);
    Result (*error)(Result, const char **);
} cu;

enum { MODULES = 16, PROCESSORS = 16 };                   /* CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT is 16 */

struct Card {
    void *library;
    Handle context, module[MODULES];
    u32 modules, processors;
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
        {&cu.free, "cuMemFree_v2"}, {&cu.put, "cuMemcpyHtoD_v2"}, {&cu.get, "cuMemcpyDtoH_v2"}, {&cu.launch, "cuLaunchKernel"},
        {&cu.wait, "cuCtxSynchronize"}, {&cu.error, "cuGetErrorString"},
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
    c->processors = (u32)processors;
    return c;
}

void card_close(Card *c) {
    if (!c) return;
    check(cu.destroy(c->context), "cuCtxDestroy");
    dlclose(c->library);
    free(c);
}

const char *card_name(const Card *c) { return c->name; }
u32 card_processors(const Card *c) { return c->processors; }

void card_load(Card *c, const char *module) {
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

u64 card_alloc(Card *c, size_t size) { (void)c; u64 at; check(cu.alloc(&at, size ? size : 1), "cuMemAlloc"); return at; }
void card_free(Card *c, u64 at) { (void)c; check(cu.free(at), "cuMemFree"); }
void card_put(Card *c, u64 at, const void *from, size_t size) { (void)c; check(cu.put(at, from, size), "cuMemcpyHtoD"); }
void card_get(Card *c, void *to, u64 at, size_t size) { (void)c; check(cu.get(to, at, size), "cuMemcpyDtoH"); }
void card_wait(Card *c) { (void)c; check(cu.wait(), "cuCtxSynchronize"); }

void card_launch(Card *c, const char *kernel, u32 blocks, u32 threads, void **args) {
    Handle f = NULL;
    for (u32 m = 0; m < c->modules && !f; m++)
        if (cu.function(&f, c->module[m], kernel)) f = NULL;
    if (!f) { fprintf(stderr, "card: no kernel %s in the loaded modules\n", kernel); exit(1); }
    check(cu.launch(f, blocks, 1, 1, threads, 1, 1, 0, NULL, args, NULL), kernel);
}
