#ifndef HOLD_REGION_H
#define HOLD_REGION_H
#include "hold/hold.h"
#include "holarchy/runs.h"

/* The ground lasts as long as the indexed history. Each question
 * replaces its selection. region_open returns scratch valid only
 * until the next reading, selection or release of the index. */
typedef struct Region Region;
void region_free(Region *d);
void region_prepare(Hold *t, const Runs *r, const size_t *node, size_t units);
void region_select(Hold *t, const Runs *r, const size_t *node, size_t units, const size_t *q, size_t n);
RegionOffer *region_open(Hold *t, const Runs *r, size_t at, size_t kinds);
#endif
