/* kernel.h: what a kernel sees on the card (module `card`). A kernel is plain C23 in `<module>.card.c`, compiled by clang to PTX,
 * which the driver compiles for the card it finds. It names its thread by the card's registers.
 *
 * The same file is also compiled for the processor, where a kernel is a function the processor's stand-in for the card (card_here)
 * runs lane after lane, the lane in `card_lane`. A kernel takes one argument, a structure of its operands by value, so the stand-in
 * calls every kernel alike; CARD_RUN names the function it calls. */
#ifndef CARD_KERNEL_H
#define CARD_KERNEL_H

#include "number/number.h"

#ifdef __NVPTX__
#define KERNEL __attribute__((nvptx_kernel)) void
#define CARD_RUN(kernel, Operands)
#define CARD_STOP() __builtin_trap()            /* the launch fails, and the processor stops on it at card_wait */

static inline word thread_index(void) {  /* this thread's place among all the threads of the launch */
    return (word)__nvvm_read_ptx_sreg_ctaid_x() * (word)__nvvm_read_ptx_sreg_ntid_x() + (word)__nvvm_read_ptx_sreg_tid_x();
}
static inline word thread_count(void) {  /* how many threads the launch has: a lane strides by it over work counted on the card */
    return (word)__nvvm_read_ptx_sreg_nctaid_x() * (word)__nvvm_read_ptx_sreg_ntid_x();
}
#else
extern size_t card_lane, card_lanes;
#define KERNEL void
#define CARD_RUN(kernel, Operands) \
    static void kernel##_lane(void *const *operands) { kernel(*(const Operands *)operands[0]); }
#define CARD_STOP() refuse("a lane past its span") /* the stand-in stops where the card would */

static inline word thread_index(void) { return (word)card_lane; }
static inline word thread_count(void) { return (word)card_lanes; }
#endif

#endif
