/* holarchy.h: levels of the medium, each hearing the units of the level below (docs/THE_LAW.md).
 *
 * A holon is a whole made of parts that is itself a part. Here a unit of one level is a run of that level's symbols, and it is one
 * symbol of the level above. Each level is a medium (src/simplex) that listens, writes and learns by the one step. A unit ends where
 * its level's certainty halves: the most the wave gives one port before a symbol is below half of what it gave before the last, so
 * at least one binary place of certainty was lost. Plain twin: Harris's segmentation by successor variety (1955), with the units then
 * heard by a context model of their own, as a word-level n-gram model hears words.
 *
 * Writing. The top level deals its next unit, one symbol a moment by carried remainders as a level deals its symbols, and each level
 * below spells it: follows its parts as if it heard them, without learning, so its context stays where the writing is. Level 1 holds
 * a class across a stretch of its units (src/hold): when it is the top, each port's drive is tilted by the class's share of its
 * symbol over the ground's, and at a stretch's end the same carried remainder picks the next class.
 *
 * Lending. Level 1 lends down what it last heard: 4, 16, 64, ... of its last units, each laid on a tree of runs of its own as they
 * come and go; while level 0 hears a run, each stretch's units that begin with it are lent as the symbols that would come next, a
 * junction of level 0 (src/simplex) a stretch. A stretch that holds no more units than the stretch below it holds the same
 * units and is not lent: after a new start every stretch holds the prompt's few units, and lent once a stretch they were the
 * same evidence as many times as the place had stretches. Plain twin: a word cache over a letter model.
 *
 * Knowers. A part of her beside the contexts that keeps a state the bottom's symbols act on (src/ring: what is open, where a
 * sum stands) hears every symbol her place hears and tells the bottom's wave what its state expects (simplex_tell), a junction
 * of its own for each kind of state, when she hears and when she writes.
 *
 * Saying. She writes one bottom symbol a moment from the bottom's wave (holarchy_say): it is lent what level 1 lends and told
 * what the knowers say as when she hears, the mouth picks under its flow, and every level moves on as it does when she hears,
 * its certainty closing its units. Nothing learns. The lendings are her last units and no count of hers, so they move on with
 * her own: each lets its oldest go as it does when she hears, and takes her unit only where it holds none that begins so.
 * (Left at the prompt's units, she wrote its words again and again; taking every unit she wrote, a unit was lent the more for
 * being written and written again.) When she hears again they hold what she heard. Where the top level deals a unit and the levels below spell it (holarchy_write), nothing the bottom knows
 * of a unit past its first letter can weigh it.
 *
 * Places. Many places of a world are heard at once, a moment at each level (simplex_moment): each place has its own run and
 * certainty at every level, its own units in the hold and its own lendings, and the units the places cut in a moment are the next
 * moment of the level above.
 */
#ifndef HOLARCHY_H
#define HOLARCHY_H

#include "hold/hold.h"
#include "simplex/simplex.h"

typedef struct {
    size_t parent, sym; /* the node it hangs from and the symbol of its level on the edge between */
    size_t kid_off, kid_len, kid_cap; /* its children in the order of their symbols, in the tree's pool: found by halving */
    size_t n;           /* a level's: the unit a run ending here is, or NONE; a lending's: how many of its units begin with it */
} Spelling;

typedef struct {                      /* runs, a tree from node 0, the empty run */
    Spelling *node;
    size_t n_nodes, node_cap;
    size_t *kid, n_kid, kid_cap;      /* the pool of each node's children in order */
} Runs;

typedef struct {
    size_t at, held, heard;
} Run;

typedef struct {
    Simplex m;                        /* the level's medium */
    Runs runs;                        /* the runs heard as units */
    size_t *unit_node, n_units, unit_cap; /* each unit's last node */
    size_t at;                        /* where the unit being heard has reached */
    size_t held;                      /* the most the last wave gave one port */
    size_t heard, most;               /* the units this place has heard, and the most any place has */
    Run *places;                      /* every other place's: where its unit has reached, its certainty and what it heard */
    size_t n_places, places_cap;
    size_t cuts;                      /* units this level has closed */
    size_t stretched;                 /* the longest stretch it holds of what each place last heard (src/simplex) */
    Heard *out;                       /* what each place of a moment heard */
    size_t out_cap, *cut, cut_cap;    /* the places that closed a unit in a moment of n, the units from n on */
} Level;

typedef struct {                       /* the last `span` units level 1 heard at a place, laid on a tree of level 0's runs */
    size_t span;
    Runs runs;                         /* each run: how many of those units begin with it */
    size_t at;                         /* the run level 0 is hearing there, or NONE where none of them begins with it */
    size_t dead;                       /* runs that no unit of them begins with any more */
    size_t held;                       /* how many units it holds */
} Lending;

typedef struct {                       /* a core's room while the places' lendings are worked on the cores at once */
    size_t *spell, spell_cap;          /* a unit spelled */
    size_t *out, n_out, out_cap;       /* what its places lend, in their order: each a place, a lending, how many, ports, masses */
} Scratch;

typedef struct {
    Lending *lending;
    size_t n_lending, lending_cap, prompt_at;
} Lendings;

/* A saying laid on level 0's runs: what a level above knows of the next unit, a tilt τ(u) for each unit it names and one tilt for
 * every other, said of the next letter (holarchy_says). With w(u) a weight for each unit and D(r, x) the units below run r's child
 * by letter x, the next letter's tilt is the mean tilt over D(r, x), weighed by w, over the mean over the units that go on from r;
 * and, as often as r is itself a whole unit, the same over the units that could begin, over the mean over all. Along a unit's
 * letters the factors telescope to its tilt over the mean, so the whole tilt is delivered for any weights; the weights decide
 * where along the unit it lands (with the count, a rare unit's lands at the letter where it parts from the common units that
 * begin as it does). It is its own tree of the runs its units pass through, each run with the masses (w τ), weights and counts
 * of its units through it and of the unit it is; every other unit is weighed by its count and worth `rest`. */
enum { SAY_MASS, SAY_WEIGHT, SAY_COUNT, SAY_FIELDS };
typedef struct {
    Runs runs;                         /* the runs its units pass through, from the empty run */
    size_t *sum, sum_cap;              /* by run: SAY_FIELDS through it, then SAY_FIELDS of the unit it is */
    size_t all[SAY_FIELDS];            /* over every unit laid */
    size_t rest;                       /* every other unit's tilt, to 2^-16 */
} Saying;

typedef struct {
    Level *lv;
    size_t n, cap;
    size_t here;                       /* the place she hears and writes from */
    Lendings *places;                  /* every other place's lendings and where its prompt began */
    size_t n_places, places_cap;
    Scratch *scratch;                  /* a core's room each (holarchy_moment) */
    size_t n_scratch;
    Hold hold;                         /* a class held across a stretch of the units level 1 hears (src/hold) */
    bool writing;                      /* writing since she last heard */
    bool letters;                      /* level 1's writing weighed by what the letters expect of each unit's first letter (as
                                        * holarchy_init leaves it) */
    size_t *first, n_first, first_cap; /* each of level 1's ports' first letter, a port of level 0 */
    size_t *lt, lt_cap;                /* each letter's weight while she writes */
    size_t held, written, prompt_at;   /* the class held, the units written under it, where in what the hold heard the prompt began */
    size_t *tilt, *drawn, n_tilt, tilt_cap, drawn_cap; /* each of the first n_tilt ports' tilt in the stretch being written
                                                        * (hold_bag), to 2^-16, and how many of it she has written there */
    size_t tilt_from, tilt_to;         /* the tilts changed since she last wrote */
    Lending *lending;                  /* level 1 lends down 4, 16, 64, ... of its last units while two of the longest are heard */
    size_t n_lending, lending_cap;
    Knower *knower;                    /* the knowers of the bottom level, in the order given */
    size_t n_knowers, knower_cap;
    size_t *told, told_cap;            /* a saying: a tilt for each bottom symbol */
    size_t *tilts, tilts_cap, *said_state, said_cap; /* and many places' at once, a place and placed knower each (said_at: said) */
    bool *said_at;
    size_t *wrote, n_wrote, wrote_cap; /* while she says: level 1's units since the prompt began, those heard and then her own */
    size_t *wrote_in, wrote_from;      /* for each, the lendings that took it, a binary place each; where her own begin */
    size_t *beside, beside_cap;        /* what a knower lends beside the contexts: the ports, then their masses */
    /* By node of level 0's runs: the units heard that pass through its run and that are its run; and how many it has cut. */
    size_t *through, *ended, counted_cap, units;
    /* The class held, told to the letters as she says (holarchy_voice): its paying units laid with their bags, by their counts. */
    bool voiced, saying, say_began;
    size_t said_class, said_units, *said_drawn, said_drawn_cap;
    Saying said;
    size_t *v_ground, *v_held, v_cap;  /* a saying's room: by symbol */
    bool many;                         /* the moment is of many places */
    bool asking;                       /* what she hears is heeded: a question, from which nothing is learned (holarchy_ask) */
    size_t asked_from, asked_names;    /* where in what the hold heard the questions began; the units the questions named */
} Holarchy;

void holarchy_init(Holarchy *h, size_t levels);
void holarchy_free(Holarchy *h);
/* The card and the cores for the levels: the hold's growth on the card (else a length a core), and every level's sweeps over its
 * ports while she writes on the card. */
void holarchy_surfaces(Holarchy *h, Crew *crew, Card *card);

/* A knower of the bottom level, given before she hears: it hears what her place hears and its sayings are told to the wave. The
 * caller keeps what `self` points at. Where many places are heard at once it hears none of them; the caller gives it the world.
 * Each moment the knowers whose saying is a share (`beside`) are lent first, then the tilts are told in the order given: a
 * telling holds the flow as it stood when told, and one told before a share was lent would hold the wave without it. */
void holarchy_know(Holarchy *h, Knower k);

/* The class she holds as she says, as a knower of her letters. Her writer from the top level down tilts level 1's mouth by the
 * class held, and a unit so dealt is spelled blind; her one writer says a letter a moment, so the class speaks in letters: for
 * each next letter its chance under the class over its chance under the ground, counted over the units that go on from the run
 * so far and, as often as the run is a whole unit, over the units that could begin. The class says which unit and the ground
 * says where a unit ends, for her units are cut both ways and a class that preferred one would glue her words. A unit's mass
 * under the class is how often it was heard times its bag (hold_bag), drawn down as she says it; at a stretch's end the next
 * class is dealt (hold_next). It says nothing as she hears, and as she says it is told whole: which class she holds is hers to
 * fix and no guess for a tube to weigh. Set `voiced` and know it (holarchy_know(h, holarchy_voice(h))). At her place, on the
 * cores. */
Knower holarchy_voice(Holarchy *h);

/* Binding: what her passage chose, read at each place (reference/holarchy.py Registers). A choice is a letter heard with under
 * half her wave, and a run of them is a span, ended by the first letter she was sure of: a word she never heard is one span. A
 * span is a register; its role is its place among the spans since the last rest (the prompt's start, or a symbol the caller says
 * rests: the steps' rests), and every register of the passage is in reach till the next rest. Where a span ends having begun a
 * register's letters again (agreeing to the shorter's last), the edge from that register's role to each vertex of the context the
 * span began at is hit; where it began with that register's first letter and went otherwise, the edge is broken where it is; and
 * wherever a vertex comes with a register of an edge's role in reach and another letter follows, the edge is broken. One broken
 * more than hit is let go. An edge is kept while its hits, each worth naming a port, outweigh naming its two ends and its breaks.
 * At a context with a kept edge whose role holds a register, the register's own letters and the sure one that ended it are told
 * while she follows them: its first by the binary places of the edge's hits, a kind of state each, and the rest as another. Where many places hear at once
 * she tells nothing (no told junction's tube learns on the card), and a place's letter is read once its flow has come, beside the
 * card's next moment, with the context it was told at: every place's own part on any core, then the edges, which touch their own
 * vertex's row alone, a class of vertices a core, each through every place in order. Symbols another holds (others: a raster's
 * kinds) are not hers to bind. Why by role: registers paired by role cost q across a cut, and q^m in the passage's own order
 * (lean/HolonicsResearch/Coupling/CartographicRealizability.lean, paired_code_good_chart_even_cut, _bad_chart_exponential). */
typedef struct { size_t *at, n, cap; } Row; /* a row of words that grows */
typedef struct {
    Row reg, hist, ctx, seg_ctx;   /* by role, each register's first letter's place in hist and where it ends (NONE: open); the
                                    * letters since the rest; the context now; the context the open span began at */
    Row shut, shut_ctx;            /* the last symbol's: each register a span it ended was read against (role, begun again), and
                                    * the context that span began at */
    Row told_at[1 + 1];            /* where many places hear at once, the context each of the last two moments was told at */
    size_t before;                 /* the registers in reach before the last symbol */
    size_t told, at, told_hits;    /* the register told, how far, and the hits of the edge that told it (NONE: none) */
    bool open, rested, apart;      /* a span is open; a rest came (the passage let go at the next symbol); the last symbol was another's */
} Reach;
typedef struct {
    Holarchy *h;
    Row *live;                 /* by an edge's vertex, the roles in order, each with its hits, breaks and whether kept */
    size_t n_rows;
    Reach *reach;              /* each place's registers, and the place heard, followed and told */
    size_t n_reach, here;
    Row waiting, ready;        /* where many places hear at once, each place and its symbol till the moment's flows come; and the
                                * moment before's with its flows (place, symbol, flow), read beside the card's next moment */
    size_t moment, ready_at;   /* the moments told, and the one ready was told at */
    const Row *settling;       /* the list being read and the moment it was told at */
    size_t settling_at;
    Row *weighs;               /* by core and class, what the core's places weigh at the vertices of the class (turn, vertex, at
                                * the context a span began at or not): each class met core by core, so in the places' order */
    size_t n_weighs, classes;
    size_t others, n_others;   /* set by the caller: symbols others to n_others past it are not hers to bind */
    bool (*rests)(const void *of, size_t sym); /* set by the caller: whether a symbol rests the passage (none: only a prompt's start) */
    const void *rests_of;
    Row resting;               /* where many places hear at once, by symbol, whether it rested the passage when the moment was told:
                                * the places' letters are read beside the card and beside what the caller's rests learn */
} Registers;
void holarchy_registers_init(Registers *r, Holarchy *h);
void holarchy_registers_free(Registers *r);
Knower holarchy_registers(Registers *r);

/* A saying's three calls. Cleared, holding no unit, every unit worth `rest`; unit u of level 0 laid, or laid again, with tilt
 * `tilt` (to 2^-16) and weight `weight` (NONE: its count); and what it says of the next letter where level 0's run stands at
 * `at`, a tilt to 2^-16 for each symbol below n_sym (false: nothing). On the cores. */
void saying_clear(Saying *s, size_t rest);
void saying_lay(Saying *s, const Holarchy *h, size_t u, size_t weight, size_t tilt);
bool saying_says(const Saying *s, Holarchy *h, size_t at, size_t *tilt, size_t n_sym);
void saying_free(Saying *s);

/* Questions that do not teach (on) or the world heard again (off). While she is asked, each symbol she hears is heeded at her
 * place: every level moves on as when she hears (simplex_heed), its certainty cutting its units and the level above heeding
 * them, the hold and the lendings take them, and each knower heeds it (Knower.heed); nothing is counted, credited or divided,
 * no class or kind is learned, and a turn shown to the rings joins no figure. A run never heard before is named, as a unit,
 * with no count (asked_names). A new prompt lets the last question's units go from the hold, so each question meets the
 * world as it was heard. Her bound is that listening, writing and learning are one step: this is for measuring her. */
void holarchy_ask(Holarchy *h, bool on);

/* One symbol of the world at the bottom level; units closed there go up. */
void holarchy_hear(Holarchy *h, size_t sym);

/* Places of the world heard at once, place[i] hearing sym[i], the places in order: a moment of the bottom level, and of each level
 * above for the units its places closed. */
void holarchy_moment(Holarchy *h, size_t n, const size_t *place, const size_t *sym);

/* Place k becomes the one she hears and writes from: its run, certainty and wave at every level, its units and its lendings. */
void holarchy_enter(Holarchy *h, size_t k);

/* Every level laid on the card: each level's moments are heard there, what the level above lends a place met first on its wave
 * and a place's stretches just before the ground; brought back (card NULL) to write. */
void holarchy_lay(Holarchy *h, Card *card);

/* The world's places heard: every place's lendings but hers let go, for she writes from where she is. */
void holarchy_heard(Holarchy *h);

/* A new prompt: every level's wave and run start again, and the hold's first class is the one the prompt's units score best. */
void holarchy_reset(Holarchy *h);

/* The unit being heard at each level, closed where the world has stopped, so writing starts on a boundary. */
void holarchy_close(Holarchy *h);

/* The top level deals a unit and the levels below spell it: writes its bottom symbols into out (room for cap) and returns how many. */
size_t holarchy_write(Holarchy *h, size_t *out, size_t cap);

/* One bottom symbol from the bottom's wave, every level moving on as when she hears; NONE where she has heard nothing. */
size_t holarchy_say(Holarchy *h);

/* A unit of level k as its symbols of level k, into out (room for cap); returns how many it wrote, or with out NULL its length. */
size_t holarchy_spell(const Holarchy *h, size_t k, size_t unit, size_t *out, size_t cap);

#endif
