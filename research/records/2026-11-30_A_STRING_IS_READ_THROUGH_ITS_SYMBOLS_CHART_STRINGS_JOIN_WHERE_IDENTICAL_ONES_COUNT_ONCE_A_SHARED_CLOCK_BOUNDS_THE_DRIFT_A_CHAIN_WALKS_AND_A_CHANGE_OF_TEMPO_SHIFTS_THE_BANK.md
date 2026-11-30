# A string is read through its symbols' chart, strings join where identical ones count once, a shared clock bounds the drift a chain walks, and a change of tempo shifts the bank

November 30, 2026, late evening. Claude, the formal thread for orchestration, continuing
[the orchestration record](2026-11-30_A_CRAFT_IS_SPLIT_ACROSS_PARTS_OR_ACROSS_TIME_THROUGH_A_STORE_OF_PARTIALS_A_CONDUCTOR_IS_A_FASTER_CHANNEL_THAT_BUYS_THE_COHERENT_FACTOR_A_PIN_IS_A_CYCLE_THAT_CARRIES_A_STRESS_AND_A_MASS_IS_THE_HELD_PART_OF_A_CURRENT.md)
and [the cone-section record](2026-11-30_A_RECEIVER_IS_A_SECTION_OF_A_CONE_THE_DOPPLER_FACTOR_IS_A_CONIC_WITH_ITS_SOURCE_AT_THE_FOCUS_CONVERGENCE_IS_ANSWERED_LOCKED_OR_RUNS_AWAY_BY_THE_SIGN_OF_ITS_STORE_AND_A_RING_HOLDS_BY_ITS_WINDINGS.md).
Refs #404, #1311, #410; the issues #1314 to #1316. Lean: [`HolonicsResearch/Foundation/OneJoin.lean`](../../lean/HolonicsResearch/Foundation/OneJoin.lean).
Receipts: [`receipts/2026-11-30_one_join/`](receipts/2026-11-30_one_join/).

Grade: §2's identities `formal-checked`; §3 `measured` on synthetic material by a host ruler (no passage of hers was read); §4's
rankings `interpretation`, each with its weight. Weights are mine, and `agent-inferred` marks a reading of mine. Brandon's words are
paraphrased.

Computational object: the helical pair interaction. This touches the helix (the bank's circles), the pair (a string's reading at a
symbol) and faces and placement (the join at the face). The cell holonomy, the tube and the tower thread stay attached.

## 0. The ask

Brandon asked for the day's derivations to go to the lead, with Hamilton's paths and hodographs among them, and for a pass over
Athena's engineering with the theory in hand, to reconcile the partial pieces of the implementation under one law. He asked for it to
be ambitious. This record is that pass. Card time and the live line stay with the lead, and §4 is the list sent to it.

## 1. What the tree held

Recovered before anything was derived (the engine guide §1 to §6 and §11, the day's records, the code at the sites named):

| Piece | Owner, as built on November 30 |
|---|---|
| The prime bank: circles at primes spread by `1 + 1/(2π)` (41 to 307), each holding two of its turns | `holonics_engine::carry::bank_periods`, `bank_chart`; `Constitution::with_circle_bank` (turn and leak rows at zero, drives drawn, **columns of `W` at zero**) |
| The woven strings: a product of a head's rows at several ticks under grips `w_k`, **founded at one**, with a floor at `2^(−16)` | `field::heard::woven_joint`, `HeardRows::weave` |
| The second face: her face and a head's row joined as a **mixture** of masses under a budget | `Constitution::heard_mix`, `heard_joined`, `heard_second` |
| The decode as interference, and its premise: the cancellation that carries a period is in the exponent (a softmax of the charges' parts held voice 32's period at 0.92) | [the record of the period](2026-11-30_A_PERIOD_IS_CARRIED_BY_A_CIRCLE_THAT_RINGS_THROUGH_ITS_OWN_TURN_HERS_FORGET_IN_TWO_SAMPLES_A_BANK_AT_PRIMES_SPREAD_BY_ITS_BAND_CARRIES_A_VOICE_AND_THE_WOVEN_PRODUCT_CANCELS_A_VOTES_SCATTER.md) §5 to §5.2 |
| The bank's arms: B1 (a free bank) melted, its periods falling to 29 to 80; B2 (the bank held) stood, and no pitch came through in 1,000 sections | the lead, November 30, #1309 and #1310 |
| A symbol is a word on coprime rings, never a class index with free rows | the method rule of November 12; atlas `code.symbol-word-located-rings`; `Constitution::word`, `found-word` (rings 5, 7, 8 and 9 beside each table) |
| A part's operands located by the tension at its locus | atlas `contact.tension-founds-face`, `contact.pool-founding`; `athena host complete-language read-tension`, `tools/tension_ruler.py` |
| The ensemble write: many plays reconciled at the coarse clock | #1311 (the incremental writer first) |
| The deposit as one move, and the cooling law as a store's dynamics; a halving of the rate moved no write | [the record of the deposit's move](2026-11-30_A_SECTION_OF_THE_DEPOSIT_IS_ONE_MOVE_ON_AN_ENTRYS_PLACE_AND_ITS_CARRIED_STEP_ITS_CROSS_RATIO_SAYS_TURN_OR_CREEP_ONE_GRIP_FITS_THE_RATE_ARMS_EIGHT_READS_AND_THE_RATE_RESTS_WHERE_THE_SWING_TURNS_WITHOUT_WORK.md) §6 |
| The day's laws: the store of partials, the conductor's coherent factor, a pin as a cycle with a self-stress, a digit as a driven remainder, a receiver as a section of a cone, the three fates of convergence | the orchestration and cone-section records; atlas `holarchy.conductor-coherent-factor`, `radix.driven-remainder-digit`, `frame.doppler-conic`, `wave.dispersion-two-signs` |

## 2. The law

**A write is a join of strings. Each string is a store that rings (a bank circle, a head's row at a tick, a play of the ensemble),
and each is read at a symbol through that symbol's chart, never through a free row of its own. The strings join in the exponent,
where a string out of phase with a symbol multiplies its weight down. Their grips count identical strings once, so the coherent factor
is bought only by strings that differ. And every string is timed by a clock they share, so its error is answered at each step instead
of carried.** Weight 0.75 for the composition (`agent-inferred`); each part below is proved or measured.

- **Identical strings count once** (`log_join_idempotent`, `grip_one_copies`). A join in the exponent, `Σ_k w_k ℓ_k`, returns the
  string itself on copies only when its grips sum to one. At grip one each, `N` copies of one string are that string's face at
  temperature `1/N`: a temperature handed in by the count of copies, which the method rule of November 13 bars. This is Gibbs' `N!`
  of the record of the period §5.1, as a theorem.
- **The count of distinct strings is a participation ratio** (`participation_bounds`). On the eigenvalues `λ` of the strings' Gram
  matrix, `N_eff = (Σ λ)²/Σ λ²` lies between one (copies) and `N` (orthogonal strings). Grips of `N_eff/N` count copies once and
  distinct strings each. The frame operator's division of the record of the period §5.1 is the general form, string by string; this
  is its scalar reading.
- **A clock answers the error a chain carries** (`chain_variance`, `answered_variance_bounded`, `runaway_variance_grows`). A held
  error `v_(n+1) = a² v_n + s` grows as `n s` where each step carries the last (`a² = 1`, a chain), stands under `s/(1 − a²)` where it
  is answered (`a² < 1`; a shared clock is `a = 0`, error `s` at every step), and grows at least as fast as the chain at `a² ≥ 1`.
  This is the orchestration record's `√V σ` for chained takes, and it is the cone record's three fates read on an error: answered,
  walked (the parabola, free fall), run away.
- **A change of tempo shifts a geometric bank** (`tempo_shifts_bank`). With periods `P₀ r^j`, a voice sped by `r^m` meets the bank
  `m` circles over. A change of tempo is a boost (`code.stretch-unit-orbit`), and on a bank spaced by a ratio a boost is a shift.

**Hamilton's path, in these objects** (weight 0.6, `agent-inferred`). Hamilton joined rays and orbits: a family of rays is the
gradient of one phase, and a closed orbit read by its velocities is a circle (the hodograph, `motion.kepler-hodograph-circle`). A
write is a ray in this sense. The bank's phases are its wavefront, a symbol's code length is the optical path a write pays to cross
it, and the next symbol is read from where the phases advance, which is what the exponent join reads and a centroid of amplitudes
does not. Her centroid writes on sound (no pitch) are a read of amplitudes where the path is carried by phase.

## 3. Receipts (host, synthetic)

`checks.py` in the receipts, seeded, on synthetic material only. Each guess was fixed in the script before its part ran, except the
chart rows of part A, added after its guess missed.

**A. A bank founded by one tension read.** A synthetic voice (six harmonics, 1% jitter, 13 levels like the sound codec's) is read by
a near string (a Gaussian face around a least-squares sum of the last four levels) and by the lead's prime bank. The bank's columns
enter the face's logits, founded at zero, by one tension read (the covector regressed on the bank's turned charges, its size by one
line search on the prompt's code), or by that read repeated to rest. Each writes 3,200 samples freely, read as `wave_kind.py` reads a
write (period strength at its lag).

| Period 185 (held: 0.96 at 185) | Prompt code, bits a sample | Free write |
|---|---|---|
| founded at zero | 1.748 | 0.45 at 156 |
| free rows (a column a level), one read | 1.646 | 0.44 at 40 |
| free rows, to rest | **1.467** | 0.66 at 245 |
| through the level's chart (a column a circle's part, shared by every level), one read | 1.644 | **0.98 at 183** |
| through the chart, to rest | 1.635 | 0.96 at 185 |

At period 97 (held 0.96 at 97) the chart wrote 0.57 at 100 and 0.59 at 98, and the free rows 0.22 at 169 and 0.38 at 111. At period
263 (held 0.94 at 263) the chart wrote 0.97 at 253 both ways, and the free rows 0.43 and 0.77, both at 40. The guess on the free rows
(that one read carries the period within a tenth) **missed** at all three. The chart carried it within 4% at all three from a single
read. The free rows code the prompt better (1.467 against 1.635 bits a sample) and write worse. A column a level fits the prompt's
levels one by one and extrapolates nowhere a free write goes; the chart's column is shared by every level by its place on the level
line, so what the bank says moves the whole face along that line. This is the method rule of November 12 (a symbol is a word, never a
class index with free rows) read on the bank, and the lesson that bits are not progress read on one table.

**B. Joins of strings.** 64 symbols, rings 5, 7, 8 and 9, each string a phase lobe on its ring that slips to a wrong residue three
times in ten. Mean code of the item over 4,000 trials, bits:

| | mixture | grip one | grips `N_eff/N` |
|---|---|---|---|
| four distinct rings | 4.406 | 3.615 | **3.525** |
| one ring copied four times | 5.344 | **8.817** | 5.301 |

Held (0.7). Copies at grip one cost 3.5 bits over the same string counted once: they claim four times the evidence they carry. The
participation grips leave copies at the single string's cost and keep all of the distinct rings' gain over the mixture.

**C. A shared clock against a chained one** (error 0.15 of a place a step, a slip past half a place):

| Length | written whole, chained | clocked | stop's mean miss, chained | clocked |
|---|---|---|---|---|
| 10 | 0.559 | 0.992 | 0.38 | 0.12 |
| 20 | 0.246 | 0.984 | 0.53 | 0.12 |
| 40 | 0.051 | 0.966 | 0.76 | 0.12 |
| 80 | 0.002 | 0.934 | 1.07 | 0.12 |

The chained first-slip hazard a place rises from 0.053 (offsets 0 to 9) to 0.075 (10 to 19) and stands near 0.078 after; the clocked
one is 0.00086 at every offset. Held (0.9). A chained writer's stop misses by `√L σ`; a clocked one's by `σ`.

**D. A change of tempo on the bank.** The voice at period 185 and at 128.3 (the ratio two neighbouring circles span, 1.442). The
copy's pattern of energy over the circles against the voice's shifted by `s` circles correlates −0.18, 0.05, 0.36, 0.60, **0.99**, 0.53
at `s` = −2 to +3. Held (0.6, the cone record §7): the best shift is the tempo's, at 2.75 times the unshifted correlation.

## 4. The engineering, ranked by expected effect on her writes

Each item names its law, the code it changes, the change, a guess with its weight, and what it could repeat. Items 1 to 4 are the
lead's (card and engine); this thread's off-card parts are the Lean, the receipts and the engine guide's §11 row.

1. **Read the bank through the symbol's chart, and found its columns by one tension read** (#1314). Today the bank's columns of `W` stand at
   zero and reach the symbols through rows that are each class's own; B2 stood 1,000 sections with no pitch. Part A says that even at
   rest a column a level does not carry a period, and that one read through the chart does. The change: the bank's reading reaches a
   symbol through the symbol's word, the chart its codec declares (for a level stream the level's place on its line, for bytes the
   word's ring residues), one column a circle's part shared by every symbol; its operands located by one tension read at the bank's
   locus (the founding law of October 24), with no section trained. Guess (0.5): from B2's held-bank state, read before any section
   trains, voice 32's free write holds its period within a tenth (lag 167 to 203) at strength 0.5 or more, where the state founded at
   zero does not. Repeats: none of the free-row failure; the chart is the codec's boundary information, and what the bank says through
   it is located from her own covector, so no answer is authored.
2. **Join strings with grips that count identical strings once** (#1315). The woven grips are founded at one, and a head's rows at four
   ticks are near copies of one string; #1311's reconciliation, if it takes a product of plays drawn from one state, is that state's
   face at temperature `1/N`. The change: the woven grips founded at `N_eff/N` from the strings' own Gram matrix (a state of the
   strings, never a dial), the frame operator's division where the lead builds the interference decode, and the ensemble reconciled by
   the same join, so `N` plays of one state write that state's face and only plays whose phases differ add. Guess (0.6): on the four
   voices' held speech the woven code at participation grips stands under the grip-one code (1.229, 0.851, 2.610, 0.695 bits a sample
   in the record of the period's table) on at least three voices. Repeats: a temperature by hand is what it removes.
3. **A shared clock for text: the place inside an item and its stop** (#1316). Her copies start right and drift, her code values land beside
   the right one, and no write stops: each place is found from the place she wrote before it, a chain. The bank on the text line, at
   primes over the panel's item lengths (about 5 to 160 places), is the clock every place reads. The stop is a closed loop on it: the
   copy ends where the bank has turned the angle it turned over the source (winding and phase, the record of the period §5.1). A read
   first, no card: on the copy and reverse panel, her first slip's hazard by offset should rise and then stand, part C's chained shape
   (0.7). Guess (0.5) on the arm: written whole rises and the hazard flattens.
4. **Pin the bank to one mechanism, its boost** (#1314). B1's free bank melted because nothing stiffened its periods (a mechanism walks, and
   the near samples' pull ran it away). B2 holds every period by hand and so cannot follow a voice's tempo. Between them: hold the
   neighbouring ratios as a self-stress and free only the common scale, the bank's rapidity. Part D says a voice's tempo is then a shift
   the bank's pattern already carries. Guess (0.4): a bank pinned this way keeps its periods inside a fifth of 41 to 307 through a lap
   where B1 fell to 29 to 80.
5. **A symbol enters a circle as its turn.** The §11 row on the symbol says a symbol enters a carry circle as its drive and never as
   its turn. A circle turned by the symbol's residue phase carries the passage's running residue, a driven remainder
   (`radix.driven-remainder-digit`), with no carry chain; with place weights from a second circle it is Horner's remainder. Target:
   the count a stop needs and the far digits of sums. Guess (0.3): a 5-digit product's inner digits need the binding of two operands,
   a cross term a first-order turn does not carry, so they stay at chance under this change alone.
6. **The incremental writer** (#1311, its first box) is the store of partials of the orchestration law: carry the strings' states and
   compute only the new place. It buys time, not writes, and it is how the ensemble fits the card.
7. **The founding law with a lock.** Laplacian growth branches without end unless a price answers its short bumps (Mullins and
   Sekerka, the cone record §4). A part is founded where its tension read's removable share exceeds its capacity price
   (`code.capacity-price`, the surface tension), at the field's own periods (the lock). Guess (0.3) on any founding arm: growth by this
   rule settles to a count of parts, where growth by the tension alone keeps adding.

Not proposed: a per-direction cooling. The lead's cooling law stands as the deposit's, and its halving moved no write.

## 5. What this could repeat

- **Bits read as progress.** Part A is that lesson's receipt: the free rows coded the prompt 0.17 bits a sample better and lost the
  period. Items 1 and 3 are guessed on writes.
- **A temperature by hand.** Grips at one are one; the participation grips are a state of the strings.
- **An authored routine.** The charts are the codec's boundary information and the bank's form is a gene. What either says is located.
- **Doubling.** The bank's count is read from its band and range, and its periods are primes.
- **A design in arrays.** Every item is stated on circles, phases, rings and joins.

## 6. Owners

- Lean: `HolonicsResearch/Foundation/OneJoin.lean` (`log_join_idempotent`, `grip_one_copies`, `participation_bounds`,
  `heldVariance`, `chain_variance`, `answered_variance_bounded`, `runaway_variance_grows`, `tempo_shifts_bank`).
- Atlas: `holarchy.join-counts-identical-strings-once`, `deposition.held-variance-three-fates`, `wave.tempo-shifts-geometric-bank`,
  `receiver.string-read-through-symbol-chart`.
- Engine guide: [THE_ENGINE §11](../../docs/THE_ENGINE.md#11-the-theorys-laws-against-the-engine), its last row.
- Receipts: `receipts/2026-11-30_one_join/` (`checks.py`, `checks.out`, `README.md`).
