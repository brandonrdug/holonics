/* kernel.h: what a kernel sees on the card (module `card`). A kernel is plain C23 in `<module>.card.c`, compiled by clang to PTX,
 * which the driver compiles for the card it finds. It names its thread by the card's registers. */
#ifndef CARD_KERNEL_H
#define CARD_KERNEL_H

#include <stdint.h>

typedef uint32_t u32;

#define KERNEL __attribute__((nvptx_kernel)) void

static inline u32 thread_index(void) {  /* this thread's place among all the threads of the launch */
    return (u32)__nvvm_read_ptx_sreg_ctaid_x() * (u32)__nvvm_read_ptx_sreg_ntid_x() + (u32)__nvvm_read_ptx_sreg_tid_x();
}

#endif
