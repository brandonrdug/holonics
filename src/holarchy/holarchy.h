/* holarchy.h: levels of the medium, each hearing the units of the level below (docs/CONCEPTS.md).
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
#include "hold/coset.h"
#include "simplex/simplex.h"
#include "holarchy/exposure.h"
#include "holarchy/prerequisites.h"
#include "holarchy/resonance.h"

typedef struct {
    size_t at, held, heard;
    size_t prev;        /* the most the wave before the last gave one port (masked) */
    size_t turned;      /* the symbols of the turned band heard in a row before the last (carry) */
} Run;

enum { CUT_FREE, CUT_WORD, CUT_SEP };
enum Interval { CONTACTS, DISTANCE, LEFT_FIRST, RIGHT_FIRST };

typedef struct {
    Simplex m;                        /* the level's medium */
    Runs runs;                        /* the runs heard as units */
    size_t *unit_node, n_units, unit_cap; /* each unit's last node */
    size_t *unit_gone, n_unit_gone, unit_gone_cap; /* units whose runs were let go (holarchy_compact): named again before new ones,
                                                    * so the level above does not grow a port for every word met again */
    size_t *unit_wait, n_unit_wait, unit_wait_cap; /* and those let go that wait to be named again until no edge or context of the
                                                    * level above holds their port: named again at once, a new word took up what
                                                    * the level above had learned of the old */
    size_t at;                        /* where the unit being heard has reached */
    size_t held;                      /* the most the last wave gave one port */
    size_t prev;                      /* and the wave before it (masked) */
    size_t turned;                    /* the turned band's symbols heard in a row (carry) */
    size_t heard, most;               /* the units this place has heard, and the most any place has */
    Run *places;                      /* every other place's: where its unit has reached, its certainty and what it heard */
    size_t n_places, places_cap;
    size_t cuts;                      /* units this level has closed */
    size_t stretched;                 /* the longest stretch it holds of what each place last heard (src/simplex) */
    Heard *out;                       /* what each place of a moment heard */
    size_t out_cap, *cut, cut_cap;    /* the places that closed a unit in a moment of n, the units from n on */
    size_t *begun, begun_cap, n_begun; /* the top's moment begun and not yet ended: its places, then its units (Fable's plan, work 5) */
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

struct Registers;
typedef struct {
    bool live, any, was_any;
    size_t kinds, space, was_space;
    bool rest[(size_t)1 << CHAR_BIT], was_rest[(size_t)1 << CHAR_BIT], sep[(size_t)1 << CHAR_BIT], bracket[(size_t)1 << CHAR_BIT];
} BinderSnap;

typedef struct Holarchy {
    Level *lv;
    size_t n, cap;
    size_t spelling_epoch;             /* invalidates ephemeral port addresses across compaction */
    size_t spell_cache_uid;            /* unserialized process-unique token invalidating TLS unit_spell cache */
    struct Registers *binder;          /* the binder knowing her letters (holarchy_registers), which reads her medium's counts */
    size_t *cut0;                      /* level 0's cut, the separators the binder's last two cuts agree on as the moment began: by
                                        * symbol below n_cut0, CUT_SEP where a run ends before and after it, CUT_WORD where it does
                                        * not, CUT_FREE (not the binder's to bind) where a run ends as its certainty halves */
    size_t n_cut0, cut0_cap, cut0_of;  /* and the binder's reading it was taken from */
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
    size_t lend_most;                  /* set by the caller: the longest a place's lending may grow (nought: as long as it hears; a
                                        * bounded medium's budget over its places, so the lendings are bounded with it) */
    size_t stretch_most;               /* set by the caller: the longest stretch a level above the bottom may keep (nought: as
                                        * long as its places hear; a bounded medium's, for a stretch keeps its last units at every
                                        * place on the card, and its counting grows with it) */
    size_t n_lending, lending_cap;
    Knower *knower;                    /* the knowers of the bottom level, in the order given */
    Knower *above;                     /* the knowers of level 1's units (holarchy_know_above; Fable's plan, works 3 and 4), the
                                        * binder's space and a raster's units not among them. Each hears each unit a place closes,
                                        * heeds a question's and follows hers, its place each place's; what one says comes to her
                                        * letters by a knower of the bottom's own (the program's) */
    size_t n_above, above_cap;
    bool knows_above;
    /* An optional batch method for a sole knower of the upper symbols.
     * Reads no state of the medium being updated on the card. */
    void (*above_moment)(void *self, size_t n, const size_t *place, const size_t *unit);
    void (*above_share)(void *self, Simplex *m); /* set by the caller: a share lent level 1 at her place, before it hears her unit */
    void *above_share_of;
    void (*below_share)(void *self, Simplex *m, size_t at); /* set by the caller: a share lent level 0 at her place, before it
                                                            * hears her symbol, `at` her run there (the letters of her unit so far) */
    void *below_share_of;
    size_t n_knowers, knower_cap;
    size_t *told, told_cap;            /* a saying: a tilt for each bottom symbol */
    size_t *tilts, tilts_cap, *said_state, said_cap; /* and many places' at once, a place and placed knower each (said_at: said) */
    bool *said_at;
    size_t *wrote, n_wrote, wrote_cap; /* while she says: level 1's units since the prompt began, those heard and then her own */
    size_t *wrote_in, wrote_from;      /* for each, the lendings that took it, a binary place each; where her own begin */
    size_t *beside, beside_cap;        /* what a knower lends beside the contexts: the ports, then their masses */
    /* By level 0 node, the units still represented through it, ending there, and in total. */
    size_t *through, *ended, counted_cap, units;
    /* The class held, told to the letters as she says (holarchy_voice): its paying units laid with their bags, by their counts. */
    bool voiced, saying, say_began;
    size_t last_unit;            /* the last unit level 1 heard or followed at her place (NONE: none yet) */
    size_t moments_apart, moments_many; /* the bottom's moments of many places begun on the card while the cores went on, and all */
    size_t turn_first, turn_kinds; /* a turned band: the kinds of one thing a ring turns over (a pixel's), from turn_first */
    size_t turn_period, heard_all; /* the first ring's period as of what the places have heard, all together (none: nought) */
    size_t (*carry)(void *of, size_t heard); /* the first ring's period as the rings had it on hearing that much in order (carry) */
    void *carry_of;
    size_t (*forbids)(const void *of, size_t sym); /* writing-only: closer retention in 2^-16 (one: untouched) */
    const void *forbids_of;
    size_t *forbid;
    size_t forbid_cap;
    size_t said_class, said_units, *said_drawn, said_drawn_cap;
    Saying said;
    Crossing crossing;                 /* ordered, temporary view of the same retained units */
    FiberedResonance res;              /* unified modality-agnostic Fibered Lubricity + Grand Canonical Resonance */
    struct LocalSpelling *local;       /* transitions within the intervals after those cuts */
    size_t *v_ground, *v_held, v_cap;  /* a saying's room: by symbol */
    bool many;                         /* the moment is of many places */
    bool read_structure;               /* placed knowers only read the spelling tree's structure during a moment */
    const bool *turn_read;             /* at her place a whole turn is awaiting its successor */
    void (*passed)(void *file);        /* set by the caller: called as each large part of the holarchy has been written to a file
                                        * or read from it (each level's medium, its runs, the counts by node): what has passed lets
                                        * go of the file's pages (nought: none) */
    bool masked;                       /* set by the caller: in a moment of many places, a run the separators do not end ends where
                                        * the certainty halved a symbol before, so no place waits on the card's answer to cut
                                        * (Neon's per-place masking, Fable's plan work 5: an experiment) */
    bool asking;                       /* what she hears is heeded: a question, from which nothing is learned (holarchy_ask) */
    size_t asked_from, asked_names;    /* where in what the hold heard the questions began; the units the questions named */
    CosetAtlas cosets;                 /* orthogonal transverse functional equivalence atlas (Stage 21.A) */
    Simplex coset_m;                   /* quotient Simplex over coset IDs for wave-conserving escape projection */
    size_t coset_last;                 /* last non-space unit coset seen at her place (NONE: none) */
    bool coset_escape;                 /* enable wave-conserving coset escape lending on lv[0] */
    void (*on_unit)(void *ctx, size_t unit, bool learn); /* Stage 35: single-place unit observer (UnitAge) */
    void *on_unit_ctx;
    bool rollout_probe; /* Stage 40: read-only lookahead probe (reads Lendings/said without mutating them) */
    BinderSnap binder_snap; /* Epoch 3.2: immutable pre-moment binder snapshot for race-free aside knowers */
    const bool *chord_skip; /* Epoch 3.4: warrant-guarded per-lane CondensedChord laminar skip mask (stream only) */
    size_t chord_skip_n;
    bool bulk_stream;       /* Epoch 3.4: true strictly inside athena_hear_stream bulk ingestion */
    size_t say_buf[SPAN_PLACES >> 1]; /* pending committed whole-unit bytes for holarchy_say */
    size_t say_len, say_pos;
    bool say_need_sep;
} Holarchy;

void holarchy_init(Holarchy *h, size_t levels);
void holarchy_bump_spell_cache(Holarchy *h);
void holarchy_free(Holarchy *h);
size_t holarchy_rebuild_cosets(Holarchy *h, const CosetModalFeed *modal);
size_t holarchy_unit_coset(const void *of, size_t unit);
size_t holarchy_online_coset(const Holarchy *h, const size_t *left_ctx, size_t n_left,
                             const size_t *right_ctx, size_t n_right);
bool holarchy_grow_level(Holarchy *h);
bool holarchy_transfer_price_earned(const Simplex *s, size_t *gain_q16, size_t *fee_q16);
bool holarchy_maybe_grow(Holarchy *h, size_t budget);
void holarchy_partition(Holarchy *h, size_t lanes); /* between independent partitions of the stream */
void holarchy_retire_places(Holarchy *h, const size_t *places, size_t n, size_t live_lanes, bool learn); /* retire only finished lanes */
void holarchy_adapt_places(Holarchy *h, size_t old_lanes, size_t new_lanes); /* adapt durable holarchy to a new live concurrency */
/* The card and the cores for the levels: the hold's growth on the card (else a length a core), and every level's sweeps over its
 * ports while she writes on the card. */
void holarchy_surfaces(Holarchy *h, Crew *crew, Card *card);

/* A knower of the bottom level, given before she hears: it hears what her place hears and its sayings are told to the wave. The
 * caller keeps what `self` points at. Where many places are heard at once it hears none of them; the caller gives it the world.
 * Each moment the knowers whose saying is a share (`beside`) are lent first, then the tilts are told in the order given: a
 * telling holds the flow as it stood when told, and one told before a share was lent would hold the wave without it. */
void holarchy_know(Holarchy *h, Knower k);
/* Columns reserved for independent shares grow downwards, in reverse
 * registration order. Only knowers with a share occupy a column. */
size_t holarchy_share_slot(const Holarchy *h, size_t knower, size_t state);
size_t holarchy_share_owner(const Holarchy *h, size_t slot);
void holarchy_know_above(Holarchy *h, Knower k); /* a knower of level 1's units */

/* The class she holds as she says, as a knower of her letters. Her writer from the top level down tilts level 1's mouth by the
 * class held, and a unit so dealt is spelled blind; her one writer says a letter a moment, so the class speaks in letters: for
 * each next letter its chance under the class over its chance under the ground, counted over the units that go on from the run
 * so far and, as often as the run is a whole unit, over the units that could begin. The class says which unit and the ground
 * says where a unit ends, for her units are cut both ways and a class that preferred one would glue her words. A unit's mass
 * under the class is how often it was heard times its bag (hold_bag), drawn down as she says it. A witnessed passage holds
 * the class up to the next observation. Otherwise a stretch's end deals the next class (hold_next). The class is hers to
 * fix and no guess for a tube to weigh. Set `voiced` and know it (holarchy_know(h, holarchy_voice(h))). At her place, on the
 * cores. */
Knower holarchy_voice(Holarchy *h);

/* Binding on units (reference/holarchy.py Binder): a passage's words and the stretches they fall in, and which word of the stretch
 * before comes again here. Units are cut by separators: the symbols before which her medium's contexts scatter most, read off her
 * own counts (each context of two symbols, b x, with the contexts y b x deeper than it: how widely their counts spread over y, as
 * the square of their sum over the sum of their squares), averaged over each pair's occurrences and ranked, the first k of them
 * taken where the units and their lexicon cost least in binary places; with the brackets the counters hold and the rests the
 * caller says (the steps'). The cut is read at each doubling of what the binder has heard, from as many symbols as there are pairs
 * of the kinds heard, till two cuts agree; where many places hear at once on the card, as the moment ends, its counts read
 * where it is laid. A stretch ends at a rest: the caller's, and each separator after which the next word lies nearer the
 * rest's than the space's (the space the commonest separator). A unit heard more often than the square root of all units is a
 * hub; any other is a register, kept with its role in its stretch, the hub before it and the one after (none where a register or a
 * rest comes next), and whether a bracket is open. Where a stretch ends, each of its registers against each of the stretch
 * before it is an edge's try, keyed by the hub before this one and that one's role, hubs and bracket, and a hit where their
 * letters are the same. As she says, a word begun is ended as the stretches before end it, one not said again here first; at a
 * word's start, the stretch before that shares most with this one, rarer units weighing more, gives its registers not said again
 * here, and the one whose edge was hit more often than not and most often for its tries is told, its letters and the symbol that
 * followed them: its first letter in a state by the binary places of the edge's hits, the rest in another. Where many places
 * hear at once she tells nothing, and each place's symbols are read in the places' order. Symbols another holds (others: a
 * raster's kinds) are not hers to bind. Why by role: registers paired by role cost q across a cut, and q^m in the passage's own
 * order (lean/HolonicsResearch/Coupling/CartographicRealizability.lean, paired_code_good_chart_even_cut, _bad_chart_exponential). */
typedef struct { size_t *at, n, cap; } Row; /* a row of words that grows */
enum { REG_AT, REG_LEN, REG_ROLE, REG_LEFT, REG_UNIT, REG_RIGHT, REG_OPEN, REG_BEFORE, REG_TICK, REG_NEXT, REG }; /* a register: where its letters begin in
                                       * the passage and how many, its role, the hub before it, its unit (NONE: none heard whole),
                                       * the hub after it (NONE: none), whether a bracket was open, whether one opens after it */
enum { EDGE_KEYS = 1 << (1 + 1) };    /* an edge's keys: the hub before the register here, and the register before's hub before, hub
                                     * after, and role (first or not) with its bracket */
enum { CONTACT_AGE, CONTACT_BRACKET, CONTACT_NEIGHBOUR, CONTACT_CUE, CONTACT_FIELDS };
enum { ROLE_AGE, ROLE_BRACKET, ROLE_STRENGTH, ROLE_ORDER, ROLE_SHARED, ROLE_FREE, ROLE_NEIGHBOUR, ROLE_CUE, ROLE_FIELDS };
enum { OFFER_LANE, OFFER_DEPTH, OFFER_CELL, OFFER_CUT, OFFER_OPEN, OFFER_LAST, OFFER_CUE, OFFER_FIELDS };
typedef struct { size_t from, to, shared, age, pivot, heard; } Overlap;
typedef struct { size_t u, lg; bool seen; } PreUnit; /* snapshot check for matched() across cores */
typedef struct { size_t k, after, nodes[CONTACT_FIELDS], n_nodes; } PreCross; /* pre-resolved r->cross node IDs */
typedef struct { size_t k, e; } PreEdge; /* pre-resolved r->edges edge ID (or NONE) */
typedef struct {
    bool active, has_begun, has_sec, has_nom_o, has_nom_cross, has_nom_edges, has_cond, has_end_node, has_end_cross, counted_done, laminar_done;
    size_t sec_node, sec_n, sec_best, sec_most, sec_tries;
    Overlap nom_o, end_o;
    PreUnit *nom_u, *end_u;
    size_t n_nom_u, nom_u_cap, n_end_u, end_u_cap;
    size_t nom_cue, end_cue;
    PreCross *nom_c, *end_c;
    size_t n_nom_c, nom_c_cap, n_end_c, end_c_cap;
    size_t nom_role_best, nom_role_sp, nom_role_after, nom_role_nodes[ROLE_FIELDS + 1], n_nom_role_nodes;
    size_t end_role_best, end_role_sp, end_role_after, end_role_nodes[ROLE_FIELDS + 1], n_end_role_nodes;
    PreEdge *nom_e;
    size_t n_nom_e, nom_e_cap;
    size_t cond_lane, cond_depth_p, cond_cell, cond_next, cond_cue, cond_nodes[OFFER_FIELDS + 1], n_cond_nodes;
    size_t end_node;
} PreReach;
typedef struct {
    Row hist, regs, stretch;           /* the passage's symbols since its rest; its registers; where each stretch's begin */
    size_t from, last, open, pending;  /* the unit begun (NONE: none), the hub last, brackets open, the register whose hub after is
                                        * still to come (NONE: none) */
    size_t units, second, second_before; /* the units of the stretch so far, its second unit (NONE: none yet), the stretch before's */
    size_t hub, hub_at;                /* a unit told as the stretch's second, from the stretch before's (NONE: none), and how far */
    size_t remaining, branches;         /* path share given its heard prefix, possible alternative openings */
    Review order;                       /* authority to use an order-specific forecast in this passage */
    Recent recent;                      /* last heard bits at variable contacts, for this place only */
    size_t told, at, hits, tries, y1, y2; /* the register told (NONE: none), how far, its edge's hits and tries; the last two symbols
                                           * heard */
    bool apart;                        /* the last symbol was another's */
    bool composed;                     /* part of the current spelling came from her own mouth */
    BitField own;                      /* completed registers with some part composed here */
    Row text;                          /* the place's last symbols heard, for the cut: from text_from on */
    size_t text_from;
    Row begun;                         /* while a word is begun, the registers it may end as (choose), four words each; not written */
    size_t begun_n;                    /* the word's letters they were found or narrowed for; nought: not yet found for this word */
    PreReach pre;                      /* derived per-moment trie resolutions across cores; not written */
} Reach;
typedef struct {
    size_t weight, word, most, posterior;
} Onset;
typedef struct Registers {
    Holarchy *h;
    size_t kinds;              /* set by the caller: the symbols bound are those below it (nought: none bound) */
    size_t *pair, *tri, *count; /* the binder's own counts of each pair and triple of symbols heard in a row at a place, and of each */
    size_t heard, seen;        /* the symbols heard, and the kinds heard at least once */
    size_t stride, kept;       /* the places whose text is kept (every stride-th), and the symbols kept in all: each place keeps
                                * as many of its last as a cut reads from (seen squared times its places), and the places
                                * kept halve as they hold twice that, so the cut reads a sample of bounded size, not the corpus */
    bool settled, wants;       /* two cuts have agreed; a cut is to be read as the moment ends */
    bool *sep, *rest, *was_sep, *was_rest; /* by symbol: the separators and the rests, and the last cut's */
    size_t space, was_space;
    bool any, was_any;         /* a cut has been read; the last one was */
    bool *agreed, any_agreed;  /* by symbol: a separator of this cut and the last, which level 0 cuts at; any such */
    size_t reads;              /* how often those have moved (level 0 takes them anew) */
    size_t *unit_n, unit_cap;  /* by node of level 0's runs (the units are level 0's: it keeps no trie of its own): how often a unit
                                * was heard whole there, and */
    bool *unit_seen;           /* whether a unit heard whole begins with its letters: a unit she has a name for */
    size_t n_units;
    Runs edges;                /* the edges, a tree of their four keys, each leaf's n where its hits and tries lie in tally */
    Row tally;                 /* by edge: its hits, then its tries */
    Runs seconds;              /* a stretch's second unit after the stretch before's: the units as keys, each node's n how often
                                * (the verb of a line from the verb of the line before: "gave" then "thanked") */
    Runs cedges;               /* the same keyed by the hubs' classes, where the caller gives them (class_of): an edge never hit */
    Row ctally;                /* by its units falls back to its classes' (Fable's plan, work 4) */
    size_t (*class_of)(const void *of, size_t unit); /* set by the caller: level 1's class of a unit of level 0, NONE for none */
    const void *class_of_of;
    Reach *reach;              /* each place's passage; `here` the one heard, followed and told */
    size_t n_reach, here;
    size_t others, n_others;   /* set by the caller: symbols others to n_others past it are not hers to bind */
    bool (*rests)(const void *of, size_t sym); /* set by the caller: whether a symbol rests the passage (none: only a prompt's start) */
    const void *rests_of;
    size_t (*bracket)(const void *of, size_t sym); /* set by the caller: 1 where a symbol opens a bracket, 2 where it closes one */
    const void *bracket_of;
    size_t *said;              /* by symbol, as the last cut asked: 1 opens a bracket, 2 closes one, 3 rests (the caller's) */
    /* The last cut's margins, for the dissection: the symbols by how much they scatter, the cost of cutting at the first k of them
     * (k from one, 2^-16 places), the k taken, and each separator's veto: of what follows it past one space, how much (in) begins
     * units as what follows the space does, of all (a separator stays while in passes half all). */
    size_t *cut_order, n_cut_order, *cut_cost, n_cut_cost, cut_k, *veto_in, *veto_all, veto_cap;
    bool tell_cuts;            /* set by the caller: each cut printed as it is read (the dissection's history of the cut) */
    bool cut_short;            /* the last cut's count stood at the most its search tried: no least found, so it settles nothing */
    /* A return is a share of its own, quoted from continuations it foretold.
     * One receiver per prefix length and level of support for the earlier edge. */
    Tube *offers;
    size_t offers_cap, offered, arrived;
    Exposure condition, role;
    struct Recurrence *recurrence;    /* derived from active places at a reading */
    Partition stationary;
    bool portable, coupled;
    Runs cross, links, encounters;
    Exchange *exchange;
    struct PairAddress *candidates;
    size_t candidate_cap;
    size_t n_exchange, room_exchange;
    enum ExchangeRule exchange_rule;
    bool conditioned, mute_prior, nearest;
    Prerequisites prior;
    Receipt *pending;
    size_t pending_n, pending_cap, proposed, jointly;
    /* Address recognition survives one ordinary census if it was
     * involved in a paid prediction that actually came true. */
    bool remember, roles, retain_counts;
    enum Interval interval;
    BitField honoured, previous, connectors;
    size_t *visits, visits_cap;
    Onset *onset;
    size_t onset_cap, published;
    Tube *rates;
    size_t rates_cap;
    size_t max_contacts, max_passage; /* room of the instance, zero leaves the laboratory unbounded */
    const char *traced;
    Reviews check_role;
    bool anchor, immediate, review, paths, grouped;
    bool earned, conditional, surplus, priced, boundary, continue_path, two_sided, witnessed;
    bool snap_apart, sec_dirty, snap_count, no_laminar;
    size_t laminar_fast, laminar_total;
    bool *seen_sym;
    size_t snap_edges_n, snap_cross_n, snap_role_n, snap_cond_n, snap_sec_n;
    BitField edge_born, sec_flip;
    const bool *ext_lane_binary;       /* caller-owned mask isolating CODEC_BINARY lanes from BoundaryCutter */
    size_t ext_lane_binary_n;
} Registers;
void holarchy_registers_init(Registers *r, Holarchy *h);
void holarchy_registers_set_lane_binary(Registers *r, const bool *mask, size_t n);
void holarchy_registers_free(Registers *r);
Knower holarchy_registers(Registers *r);
size_t holarchy_registers_edges(const Registers *r, size_t *hits, size_t *tries); /* how many edges, and their hits and tries */
size_t holarchy_registers_units(const Registers *r); /* how many units it has heard whole */
/* The binder written whole (io->out), or read back into one made as it was (holarchy_registers_init, the caller's fields set): its
 * counts, cut, margins, edges and every passage with its outstanding offers. The recurrence index is rebuilt from the
 * saved sequences. Experimental readers with external ownership are refused. */
void holarchy_registers_io(Io *io, Registers *r);

/* A saying's three calls. Cleared, holding no unit, every unit worth `rest`; unit u of level 0 laid, or laid again, with tilt
 * `tilt` (to 2^-16) and weight `weight` (NONE: its count); and what it says of the next letter where level 0's run stands at
 * `at`, a tilt to 2^-16 for each symbol below n_sym (false: nothing). On the cores. */
void saying_clear(Saying *s, size_t rest);
void saying_lay(Saying *s, const Holarchy *h, size_t u, size_t weight, size_t tilt);
/* Paired form, initialised with saying_clear(s, wave). Preserve both
 * amounts through each prefix. The unplaced remainder follows counts. */
void saying_pair(Saying *s, const Holarchy *h, size_t unit, size_t prior, size_t revised);
bool saying_change(const Saying *s, const Holarchy *h, size_t at, size_t *tilt, size_t n_sym);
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
/* Every level's medium kept within bounds: the bottom to `keep` vertices where it holds more, each level above by the same share,
 * their coldest leaves let go (simplex_compact), brought back from the card for it and laid again. */
void holarchy_compact(Holarchy *h, size_t keep);
/* Dissolve strictly unconfirmed (V_N <= 1) and zero-recoil (slope_q == 0) leaves across every level (ReturnQuotient semelparity). */
size_t holarchy_condense(Holarchy *h, size_t min_keep);
void holarchy_share(Holarchy *h);
/* The holarchy written to f between moments, and read back into one made as it was: hearing on from it is hearing on without it,
 * word for word. Every medium is brought back from the card for it and laid again; the knowers are the caller's to save. */
void holarchy_save(Holarchy *h, void *file); /* a FILE * */
void holarchy_load(Holarchy *h, void *file); /* a FILE * */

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
void holarchy_clamp(Holarchy *h, Choice *choice); /* cost and follow the next symbol as a writer, from a disposable question */
size_t holarchy_probe_drive(Holarchy *h, size_t *drive_out, size_t cap); /* Stage 37: exact full-Holarchy calibrated wave readout */
/* A wall: a unit of level 0 (a symbol of level 1) known to come, `near` (to 2^-16) the chance it comes now or next, its place
 * floating. At her place, the unit level 1 says next, each candidate (a unit heard after the last unit level 1 heard or said
 * there, and the wall) driven by its flow met by the flow that comes back to it from the wall (the wall's flow had she said it;
 * the wall's own, the whole wave) as near as the wall is near, and by the candidates' mean flow back as far as it is further:
 * a wall that may come later tells nothing of now. Level 1's mouth draws the unit from those drives by its carried remainder;
 * nothing takes the least cost. NONE where level 1 has nothing to say (Fable's plan after Neon's December 16 work, work 3). */
size_t holarchy_walled(Holarchy *h, size_t wall, size_t near, const size_t *first, size_t n_first); /* first: each letter's tilt
                                                                     * from the letters' knowers, to 2^-16, on a unit's first letter */

/* A unit of level k as its symbols of level k, into out (room for cap); returns how many it wrote, or with out NULL its length. */
size_t holarchy_spell(const Holarchy *h, size_t k, size_t unit, size_t *out, size_t cap);

#endif
