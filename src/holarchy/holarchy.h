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
 * Ahead. Level 1 lends down what it expects as well as what it last heard (`expects`): when it has moved on at her place, the
 * units its contexts above the ground give a share of the wave are laid on a tree of level 0's runs, each with that share,
 * and while level 0 hears a run those that begin with it are lent as the symbols that would come next, the last lent
 * junction, whose tube learns its worth as she hears. So what a level above knows of the next unit is in the letters' wave
 * when she hears and when she says. At her place, on the cores.
 *
 * Kinds. Level 1's units are heard by the kinds (src/kind), chosen again each time the units heard at her place double (`kinded`);
 * what the kinds' path and the rings expect next is lent to level 1's wave as a second path, a junction whose tube learns its
 * worth, when she hears and when she says. At her place, on the cores.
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
#include "kind/kind.h"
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

/* What a passage keeps (`passage`): in place of the lendings, the units said at her place since the prompt, each standing in a
 * class: the shortest of the stretches 1, 4, 16, ... (as many as the lendings have) that holds its last saying, and the binary
 * places of her count of it. A class's rate is how often a unit standing in it came back at the next moment over the moments
 * units stood in it, counted as she hears and read each time what she has heard at her place doubles (a class that has stood
 * fewer moments than the places of what she has heard, squared, reads its rarer neighbour's). Its form is found as she hears:
 * a summand where level 1's belief in its units as they return is below the ground's share of them (the unit before does not
 * know them, so a product would count its doubt), a factor otherwise. Summands are lent to her letters as a share, each
 * standing unit by its rate, held as the chance that the unit being heard is a returning one; factors are told as a tilt, a
 * unit's rate over its share of the ground; and as often as the run so far is a whole unit, the summands' share of a unit begun.
 * As she says, whether the unit begun is a standing one is dealt by its share as it is (a rate is not squared), and the unit is
 * then spelled inside that side, told whole, its first letter the letters' own; the unit she says stands as said, her count of
 * it unmoved. (Spent until she heard
 * again, a standing unit she drew brought rare words back no more often than the lendings.) When she hears again the passage
 * holds what she heard. */
/* A role as a wire between places (`wired`, one place). Her units at her place fall into stretches between rests: a unit holding
 * the rest's letter ends one. A unit's place in a stretch is counted in its kind, the i-th of its kind, and plainly, the i-th unit
 * of the stretch; a wire says the j-th of a kind (or the j-th unit) in a stretch is the i-th of that kind (or the i-th unit) in
 * the stretch before. Where the kinds are chosen again, every letter her units have held is tried as a rest and the wires counted
 * over the units heard: how often a wire's two places both stood, how often they held one unit, and what its hits save (the
 * places of naming the unit among its kind's, or among all the units heard) over the places of saying hit or miss. A wire is kept
 * where it saves more than its name, the places of the kinds three times and of the units heard, and a rest where its kept wires
 * save more than the places of naming it among the letters tried. A stretch longer than the places of the units heard is passed
 * over, and no unit past them counted; a prompt begins with no stretch before. As level 1 moves on, the kept wires whose second
 * place is the next of their kind take their shares of the kind's flow for the units at their first places, the kind's ring the
 * rest; then the plain ones whose second place is the next of the stretch, theirs of the whole (the steps' law over units, the
 * code a copy in place of a sum). */
typedef struct {
    size_t rest;                       /* its letter */
    size_t *kept, n_kept, kept_cap;    /* its kept wires: (kind, j, i, hits, tries), five a wire, by kind, then j, then i; the
                                        * plain places are the kind past the last */
    size_t *prev, n_prev, *cur, n_cur, cur_held, stretch_cap; /* the stretch before and this one: (kind, unit) pairs in order,
                                                               * this one's units, and how many of them are held */
    size_t *prev_n, *cur_n, kinds_cap; /* by kind, and the plain places last: how many each stretch holds */
} WireRest;

typedef struct {
    WireRest *rests, work;             /* the kept rests, by letter; the counting room */
    size_t n_rests, rests_cap;
    size_t *holds, holds_cap;          /* by unit: the letters it holds, four words of binary places and one: known */
    size_t *stats, stats_cap, saving;  /* the counting room; what the kept rests' wires save */
    size_t *met, met_cap;              /* the wires met at a moment: (kind, unit, hits, tries) */
} Wires;

typedef struct {
    size_t *last, *places_at, *class_of, unit_cap; /* by level-0 unit: its last saying at her place (one on: 0 none), the places
                                                    * of her count then, and the class it stands in (NONE: it stands in none) */
    size_t *pop, *came, *stood, *since, *above, *below, *rate; /* by class: the units standing in it, how often one came, the
                                                                * moments they stood and the units heard when last counted,
                                                                * level 1's belief in its returns above and below the ground's
                                                                * share (lg, to 2^-16), and its rate read last, to 2^-32 */
    size_t *seq, n_seq, seq_cap;       /* the units at her place since the prompt began: heard, then her own */
    size_t spans;                      /* the stretches a class runs to: 4, 16, ..., the longest of the lendings */
    Saying stand, summand, factor;     /* the standing units by their rates; the summand classes' by their rates; the factor
                                        * classes' with their tilts, weighed by their counts */
    size_t pi;                         /* the unit being heard: its chance so far under the letters' contexts, to 2^-32 */
    size_t side;                       /* as she says: the unit begun is dealt standing (1) or fresh (2); 0 not dealt */
    bool said;                         /* she has said since she last heard */
    size_t dealt[1 + 1], drawn;        /* as she says: the sides dealt, standing and fresh; the standing units she drew */
    size_t *port, *mass, lend_cap;     /* a share's room: ports and masses */
    size_t *begins, begins_cap;        /* as she says: by letter, a unit begun with it standing and fresh, to 2^-32 */
} Kept;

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
    size_t *wrote, n_wrote, wrote_cap; /* while she says: level 1's units since the prompt began, those heard and then her own */
    size_t *wrote_in, wrote_from;      /* for each, the lendings that took it, a binary place each; where her own begin */
    bool kinded;                       /* level 1's units have kinds, lent to its wave as a second path */
    Kinds kinds;
    size_t *kind_lent, kind_lent_cap;  /* what the kinds lend level 1: (port, share) pairs, then the ports and the shares apart */
    size_t *beside, beside_cap;        /* what a knower lends beside the contexts: the ports, then their masses */
    /* By node of level 0's runs: the units heard that pass through its run and that are its run; and how many it has cut. */
    size_t *through, *ended, counted_cap, units;
    /* The class held, told to the letters as she says (holarchy_voice): its paying units laid with their bags, by their counts. */
    bool voiced, saying, say_began;
    size_t said_class, said_units, *said_drawn, said_drawn_cap;
    Saying said;
    size_t *v_ground, *v_held, v_cap;  /* a saying's room: by symbol */
    bool expects, many;                /* level 1 lends down what it expects; the moment is of many places (nothing is then) */
    bool asking;                       /* what she hears is heeded: a question, from which nothing is learned (holarchy_ask) */
    size_t asked_from, asked_names;    /* where in what the hold heard the questions began; the units the questions named */
    Lending ahead;                     /* the units it expects next, their shares on a tree of level 0's runs */
    bool passage;                      /* what a passage keeps told the letters by class, in place of the lendings (one place) */
    Kept kept;
    bool wired;                        /* wires between places in kinds, lent with the kinds (one place) */
    Wires wires;
    const size_t *stops;               /* a trial (`stops=`): letters that close level 0's unit before and after them, the cut */
    size_t n_stops;                    /* by certainty kept between them; none, the cut by certainty alone */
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
