/* Recurrence under a change of names. The index is a derived view of
 * the hold. Its entries contain no spelling from the training stream. */
#ifndef HOLONICS_RECURRENCE_H
#define HOLONICS_RECURRENCE_H

#include "holarchy/holarchy.h"

typedef struct { size_t at, length, rate; } Repetition;

void recurrence_prepare(Registers *r);
void recurrence_clear(Registers *r);
Repetition recurrence_read(const Registers *r, const Reach *g);

#endif
