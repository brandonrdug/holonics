/* kernel.h: what a kernel sees on the card (module `card`). A kernel is plain C23 in `<module>.card.c`, compiled by clang to PTX,
 * which the driver compiles for the card it finds. It names its thread by the card's registers.
 *
 * The same file is also compiled for the processor, where a kernel is a function the processor's stand-in for the card (card_here)
 * runs lane after lane, the lane in `card_lane`. A kernel takes one argument, a structure of its operands by value, so the stand-in
 * calls every kernel alike; CARD_RUN names the function it calls. */
#ifndef CARD_KERNEL_H
#define CARD_KERNEL_H

#include <stdint.h>

typedef uint32_t u32;

#ifdef __NVPTX__
#define KERNEL __attribute__((nvptx_kernel)) void
#define CARD_RUN(kernel, Operands)
#define CARD_STOP() __builtin_trap()            /* the launch fails, and the processor stops on it at card_wait */

static inline u32 thread_index(void) {  /* this thread's place among all the threads of the launch */
    return (u32)__nvvm_read_ptx_sreg_ctaid_x() * (u32)__nvvm_read_ptx_sreg_ntid_x() + (u32)__nvvm_read_ptx_sreg_tid_x();
}
#else
extern u32 card_lane;
#define KERNEL void
#define CARD_RUN(kernel, Operands) \
    static void kernel##_lane(void *const *operands) { kernel(*(const Operands *)operands[0]); }

static inline u32 thread_index(void) { return card_lane; }
#endif

#endif
