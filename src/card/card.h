/* card.h: the port to the card (docs/NETWORK.md, module `card`).
 *
 * The card is one of the machine's two media, not an accelerator of the other: what runs there is the library's own code (each module's
 * kernels call the same steps its C calls), and what crosses is lists of words in both directions. The driver library is opened when a
 * program asks for the card, so a machine with no card builds and checks everything else, and nothing of NVIDIA's is linked.
 *
 * Each module's kernels (`<module>.card.c`, plain C23 like the rest) are compiled by clang to PTX (build/card/<module>.ptx, `make
 * card`), which the driver compiles for the card it finds. Every call succeeds or stops the program with the driver's reason; a card that does not answer is reported, not guessed at.
 */
#ifndef CARD_H
#define CARD_H

#include <stddef.h>
#include <stdint.h>


typedef struct Card Card;
typedef struct { const char *name; void (*lane)(void *const *operands); } CardLane; /* a kernel as the stand-in runs it */

Card *card_open(const char **why);                         /* NULL, with the reason, where no card answers */
Card *card_stream(Card *parent);                           /* an independent non-blocking stream sharing parent's context */
void card_rollup_to(Card *child, Card *parent);              /* fold child's wait/launch/io counters into parent's queries */
Card *card_here(void);                                    /* the processor standing in for the card: its memory, each kernel
                                                           * the module's own C run lane after lane; for checking anywhere */
void card_close(Card *c);
const char *card_name(const Card *c);
bool card_stands_in(const Card *c);                         /* its addresses are ordinary processor addresses */
size_t card_processors(const Card *c);                       /* its streaming multiprocessors */
size_t card_threads_per_sm(const Card *c);                   /* max resident threads per multiprocessor (stand-in: 1) */
size_t card_resident(Card *c, const char *kernel);           /* the lanes of a kernel it holds at once (the stand-in: one) */
size_t card_spare(Card *c);                                  /* the octets free on it now (the stand-in: as many as there may be) */
size_t card_total(Card *c);                                  /* the octets total on it (the stand-in: as many as there may be) */
void card_load(Card *c, const char *module, const CardLane *lanes); /* build/card/<module>.ptx; the stand-in takes `lanes`,
                                                           * the module's kernels compiled for the processor, ending in a null name */
size_t card_alloc(Card *c, size_t size);                     /* an address on the card */
void card_free(Card *c, size_t at);
size_t card_span(Card *c);                                   /* an address at which room grows in place: none held yet */
size_t card_hold(Card *c, size_t span, size_t size);        /* the span holds at least its first `size` octets, memory taken at its
                                                           * end and nothing moved; returns how much it holds */
size_t card_trim(Card *c, size_t span, size_t size);        /* physical memory past `size` octets let go at chunk boundaries,
                                                           * nothing moved; returns how much it still holds */
void card_unspan(Card *c, size_t span);
void card_put(Card *c, size_t at, const void *from, size_t size);
void card_zero(Card *c, size_t at, size_t size);
void card_get(Card *c, void *to, size_t at, size_t size);
void *card_host(Card *c, size_t size);                    /* the processor's memory the card copies from and into directly */
void card_unhost(Card *c, void *p);
void card_send(Card *c, size_t at, const void *from, size_t size); /* a copy to the card in the order of the launches, which does not
                                                           * wait: `from`, the card's host memory, is read until the next card_wait */
void card_fetch(Card *c, void *to, size_t at, size_t size);  /* a copy from the card in the same order: `to` holds it after card_wait */
void card_run(Card *c, const char *kernel, size_t lanes, void **args); /* the kernel on `lanes` lanes, `thread_index` 0 on; the card
                                                           * sets them in blocks of the size it finds keeps most of it busy */
void card_wait(Card *c);                                  /* every launch and copy asked for is done */
size_t card_mark(const Card *c);                           /* stream position of the latest queued launch or copy */
void card_wait_for(Card *c, size_t mark);                  /* wait only if the card has not yet synced past `mark` */
size_t card_waited(const Card *c, size_t *launches, size_t *nanoseconds); /* the cores' seconds waiting on it, and nanoseconds round
                                                           * the word (seconds times 10^9 and them, round the word, is the whole); its launches */
enum {
    CARD_IO_OTHER = 0,
    CARD_IO_LAY,
    CARD_IO_TAKE_BACK,
    CARD_IO_LENT,
    CARD_IO_TELL,
    CARD_IO_STEP,
    CARD_IO_COMPACT,
    CARD_IO_TAGS
};

void card_io_bytes(const Card *c, size_t *htod, size_t *dtoh); /* total host->card and card->host octets crossed on this handle */
size_t card_io_tag(Card *c, size_t tag);                        /* set active telemetry tag, returning previous tag */
void card_io_breakdown(const Card *c, size_t htod[CARD_IO_TAGS], size_t dtoh[CARD_IO_TAGS]);

#endif
