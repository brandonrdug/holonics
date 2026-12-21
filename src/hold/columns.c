/* Occupied columns of the class populations. Fit support
 * once, then count the same events without moving a row. */
#include "hold/hold.h"

#include <stdbit.h>
#include <stdlib.h>
#include <string.h>

void class_rows(ClassRows *v, size_t rows, size_t classes) {
    if (!classes) refuse("an empty partition");
    *v = (ClassRows){.n=rows,.classes=classes,.width=(classes-1)/SPAN_PLACES+1};
    v->bits = nought(hold_product(rows,v->width,"the active groups"),sizeof *v->bits);
    v->total = nought(rows,sizeof *v->total);
    v->start = nought(rows,sizeof *v->start);
}

void class_release(ClassRows *v) {
    free(v->bits), free(v->start), free(v->total), free(v->count);
    *v = (ClassRows){0};
}

void class_mark(ClassRows *v, size_t row, size_t column) {
    if (v->count || row>=v->n || column>=v->classes) refuse("a mark outside the class table");
    v->bits[row*v->width+column/SPAN_PLACES] |= (span)1 << (column%SPAN_PLACES);
}

void class_pack(ClassRows *v) {
    if (v->count) refuse("a second allocation of the same rows");
    for (size_t i = 0; i < v->n; i++) {
        v->start[i] = v->used;
        for (size_t j = 0; j < v->width; j++)
            v->used = hold_sum(v->used,stdc_count_ones(v->bits[i*v->width+j]),"class seats");
    }
    v->count = nought(v->used ? v->used : 1,sizeof *v->count);
}

static size_t seat(const ClassRows *v, size_t row, size_t col) {
    if (!v->count || row>=v->n || col>=v->classes) refuse("a reading outside the class table");
    size_t whole = col/SPAN_PLACES, n = v->start[row];
    const span *p = v->bits+row*v->width;
    span bit = (span)1 << (col%SPAN_PLACES);
    if (!(p[whole]&bit)) return NONE;
    for (size_t i = 0; i < whole; i++) n += stdc_count_ones(p[i]);
    return n+stdc_count_ones(p[whole]&(bit-1));
}

void class_add(ClassRows *v, size_t row, size_t column) {
    size_t at = seat(v,row,column);
    if (at==NONE) refuse("an unreserved class in a row");
    v->count[at]++, v->total[row]++;
}

size_t class_count(const ClassRows *v, size_t row, size_t column) {
    size_t at = seat(v,row,column);
    return at==NONE ? 0 : v->count[at];
}

size_t class_read(const ClassRows *v, size_t row, const size_t *weights) {
    if (!v->count || row>=v->n) refuse("a missing class row");
    size_t at = v->start[row], n = 0;
    for (size_t j = 0; j < v->width; j++)
        for (span b = v->bits[row*v->width+j]; b; b &= b-1)
            n += v->count[at++]*weights[j*SPAN_PLACES+stdc_trailing_zeros(b)];
    return n;
}

/* Two traversals of the same lower populations. The first
 * unites the supports. The second adds counts on that union. */
void class_merge(ClassRows *v, size_t row, const ClassRows *from, size_t which) {
    if (v->classes!=from->classes || row>=v->n || which>=from->n || !from->count)
        refuse("misaligned classes");
    span *into = v->bits+row*v->width;
    const span *source = from->bits+which*v->width;
    if (!v->count) {
        for (size_t i = 0; i < v->width; i++) into[i] |= source[i];
        return;
    }
    size_t start = v->start[row], at = from->start[which];
    for (size_t i = 0; i < v->width; i++) {
        if (source[i] & ~into[i]) refuse("a new group after measuring");
        for (span b = source[i]; b; b &= b-1) {
            span bit = b & ~(b-1);
            size_t j = start+stdc_count_ones(into[i]&(bit-1));
            v->count[j] += from->count[at++];
        }
        start += stdc_count_ones(into[i]);
    }
    v->total[row] += from->total[which];
}

/* Reading a complete row sometimes costs less than finding
 * its individual columns again. Expand into the receiver's
 * own vector, including all empty cells. */
void class_unfold(const ClassRows *v, size_t row, size_t *out) {
    if (!v->count || row>=v->n) refuse("a row outside its table");
    size_t at = v->start[row];
    memset(out,0,hold_product(v->classes,sizeof *out,"one class row"));
    for (size_t j=0; j<v->width; j++)
        for (span b=v->bits[row*v->width+j]; b; b&=b-1)
            out[j*SPAN_PLACES+stdc_trailing_zeros(b)]=v->count[at++];
}
