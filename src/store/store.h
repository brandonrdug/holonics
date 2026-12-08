/* store.h: her state on a drive (docs/NETWORK.md, module `store`).
 *
 * A store is a file written once and never over. Its head is text, a line for each tensor: its name, its shape, the width its
 * values need and the word, in binary places, they were kept in; then the values, each tensor's packed at its width straight after
 * the last's, least place first. A width is the binary places the tensor's largest value uses, so a tensor of depths that never
 * pass 600 takes ten places a value, not the word it lies in, and a tensor of noughts takes none. A tensor that holds "none" (every
 * place of its word set: no ring, no place, no contact) is kept one on, so that none is nought and takes no width of its own; the
 * head says so. Nothing is narrowed: each value is written in the places it needs and read back whole, and a value too wide for the
 * octets it is read into stops the program. A value lies in any number of octets; nothing here is a word picked in advance.
 *
 * A tensor is read from, or written into, values that lie a stride apart: a field of a pool of structures is a tensor as it lies.
 * Tensors are found by name in the order the head gives them, never by a hash.
 */
#ifndef STORE_H
#define STORE_H

#include "cores/cores.h"
#include "number/number.h"

typedef struct Store Store;

Store *store_new(const char *path, Crew *crew, const char **why); /* a store to write; NULL, with the reason, if the file exists
                                                        * or cannot be made; the crew's cores pack it, a run of chunks each */
void store_put(Store *s, const char *name, size_t n, const void *first, size_t stride, size_t size); /* n values of `size` octets,
                                                        * `stride` apart; they are read when the store is closed */
size_t store_close(Store *s);                              /* the head and the values written; returns the file's octets */

Store *store_open(const char *path, Crew *crew, const char **why); /* a store to read, whole; NULL, with the reason, if it is not
                                                        * one; the crew's cores unpack it */
size_t store_count(const Store *s, const char *name);      /* how many values the tensor holds; it must be there */
size_t store_width(const Store *s, const char *name);      /* the binary places each takes */
size_t store_tensors(const Store *s);                      /* how many tensors it holds; the j-th, in the order of the head: */
const char *store_tensor(const Store *s, size_t j, size_t *n, size_t *width, size_t *octets); /* its name, values, width, and the
                                                        * octets each was kept in */
void store_get(Store *s, const char *name, size_t n, void *first, size_t stride, size_t size); /* its n values, into `size`
                                                        * octets each, `stride` apart */
size_t store_end(Store *s);                                /* the reading done; returns the file's octets */

#endif
