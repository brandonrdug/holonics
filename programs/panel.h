/* panel.h: a panel's questions asked of Athena after she has heard (programs/panel.c), by `holarchy panel` and `athena ask`. */
#ifndef PANEL_H
#define PANEL_H

#include "athena/athena.h"

typedef struct {
    const char *rows;          /* the panel: a row a line, its label, its prompt and the world's own going-on, tab apart */
    const char *gauged;        /* the kinds of row whose writes are heard back for the gauge (a comma between) */
    bool prices;               /* the world's going-on's flows kept in the gauge's log, a symbol each */
    bool choices;              /* also follow its letters through the writer, retaining the final arc sizes */
    size_t asks;               /* each name a raster began after, asked for so many times */
    const char *shown[2];      /* rasters kept back, shown for a name (the second counted apart), and how many of each */
    size_t shown_n[2];
    const char *judge;         /* named rasters: the judge of her drawings outside her (none: no judge) */
    const char *drawn;         /* her drawings as a picture (PGM; none: none) */
    const char *carto;         /* non-averaging morphodynamic cartography TSV output (none: off) */
    bool taught;               /* after asking each shown raster apart, she is shown them in turn and taught, as she was before */
    size_t forks;              /* the questions asked over so many processes at once (nought: every core's) */
    /* The laboratory's tracer: whether a row labelled so is traced, in which case it hears the prompt itself; and what she said. */
    bool (*trace_begin)(void *ctx, Holarchy *h, const char *line, const char *prompt, const char *want, const size_t *want_sym,
                        size_t n_want);
    void (*trace_end)(void *ctx, Holarchy *h, const char *line, const size_t *said, size_t n);
    void *trace_ctx;
    size_t *times;             /* where the milliseconds go: the panel's rows, then sight's (two words; none: not kept) */
} Panel;

/* The panel asked: each row's line printed to `rows` as she answered it, and every count to `log`. Nothing is learned but in the
 * taught pass, and she is left as the hearing left her but for it. */
void panel_ask(Athena *a, const Panel *p, FILE *rows, FILE *log);
void panel_keep(Athena *a);   /* her media's remainders and the instance's ring phases, for every question to begin from */
void panel_rewind(Athena *a); /* rewind a question in the same process, before holarchy_reset */
void panel_afresh(Athena *a); /* a question begins: her remainders as kept, and no crew came with the process */

#endif
