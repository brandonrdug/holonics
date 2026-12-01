# A craft is split across parts or across time through a store of partials; a conductor is a faster channel that buys the coherent factor; a pin is a cycle that carries a stress; and a mass is the held part of a current

November 30, 2026. Claude, the formal thread for orchestration. Lean:
[`HolonicsResearch/Foundation/Orchestration.lean`](../../lean/HolonicsResearch/Foundation/Orchestration.lean).
Receipts: [`receipts/2026-11-30_orchestration/`](receipts/2026-11-30_orchestration/).

Weights are mine. `standard` marks a published theorem restated on the objects (with its source and
its hypotheses), `from training` a figure recalled without a read of its source in this pass, and
`agent-inferred` a reading of mine. Brandon's words are paraphrased; his quotes stay out of git.

## 0. The lens

On the evening of November 30 Brandon gave the lead thread a lens on orchestration, and asked for
it to be derived formally in a thread of its own, beside older context on the exchange between
active currents and resonant stores. In my words:

- A body with finite instruments and hands still makes an orchestrated song: one person can split
  the parts across time, keep each recorded part, and sum them (by recording, or by any machine that
  times the instruments in advance). A conducted team does it in space instead.
- Resources are actors dispersed around a conductor (his images: an inductor, a solenoid or
  stellarator, orbits and basins), as cells are in a multicellular body and members in a colony.
  Where resources are scarce, the actors lean on longer temporal dynamics to make the same craft.
  That trade between the density of held states and the volume they occupy points at mass–energy
  equivalence.
- Exterior averages of density and temperature over a globe do not suffice: the fine pathways and
  lattices of the microstates set what density means.
- A spider weaves its web alone, one stroke after another; in the Sulfur Cave on the border of
  Greece and Albania two species, many thousands of each, weave dense sheets together; factories
  weave warp and weft. What these share is their joints: pins and anchors that give a moment of
  equilibrium (a ring) from which the next action starts. This touches Hodge and P vs NP, and the
  frameworks of biology are the prize.
- Cryptanalysis is central: a skilled speaker (a professor or a con) holds keys to other people,
  there are no skeleton keys, evolution keeps arms races, and today's cultures show extreme
  diversity beside extreme convergence into basins.

His earlier messages carry the same lens under other words: a store that resonates with its
terrain against a current that emanates and founds (September), the series that returns its
partials wefted through its lineage like a coil (June), division keeping its remainder as a
modulus (August), and normality read relative to a reader and in primes (November 17). They were
read from his history in this pass and are not quoted here.

## 1. What the tree held

The search came first (atlas, records, Lean). The tree already held:

- Space against time: `holarchy.work-depth-bound` (Brent: `max(W/p, D) ≤ T_p ≤ W/p + D`),
  `holarchy.antiphase-strokes` (fan-out and merge on two surfaces), `holarchy.register-file-resident-threads`.
- Ports and chains: `receiver.boundary-ports-count` (a receiver of `n` ports carries at most
  `n(n − 1)/2` numbers), `receipt.telephone-chain-budget` (a defect accumulates along a chain).
- Rings and balance: `hodge.finite-hodge-decomposition`, `gr.one-way-exact-part`
  (`a = dΦ + δΨ + h` for timings on a complex), `coupling.rigidity-self-stress`,
  `contact.rigidity-jacobian`, `swing.one-stroke-two-grips`, `landmark.pin-worth-surprise`.
- Keys: `key.mirror-separates-finding-from-checking` (equations over the dihedral group are
  NP-complete, a proposed word is checked by its product), `unicity.readings-are-description-over-reading`,
  `receipt.unanswered-act-is-discounted`, `key.every-action-is-a-key`.
- Floors: `floor.bekenstein`, `floor.margolus-levitin`, `floor.landauer-erasure`,
  `floor.merge-count-of-a-lap`, `standing.erasure-is-merge`, `mass.invariant-rate`,
  `receipt.interior-correlates-at-its-ports-rate`, `em.vacuum-rigid-product-running-ratio`.
- Radix and normality: `radix.normal-shift-equidistribution`, `radix.normal-readers-independent`,
  `radix.bbp-digit-extraction`, `radix.spigot-own-chart`, `code.window-cost` (the Pareto frontier
  over description, work, time, space, erasures and energy), `rotation.lock-or-quasicrystal`,
  `rotation.golden-approximants`, `pair.beat-is-slip`, `lock.pair-lock-zero-power`.
- Records: [the division law](2026-11-29_A_DIVISION_IS_A_CUT_THE_MODULO_IS_CANONICAL_THE_REMAINDER_IS_A_SECTION_ITS_SIGN_IS_THE_DIRECTION_OF_ITS_NEXT_CARRY_AND_A_BLOCK_DIVIDED_BY_ITS_PORTS_LEAVES_THE_COVARIANCE_OF_THE_LAWS_THAT_SHARE_IT.md)
  (§3, §8, §9: ε and μ as the vacuum's two stores, a horizon as a cut),
  [the period record](2026-11-30_A_PERIOD_IS_CARRIED_BY_A_CIRCLE_THAT_RINGS_THROUGH_ITS_OWN_TURN_HERS_FORGET_IN_TWO_SAMPLES_A_BANK_AT_PRIMES_SPREAD_BY_ITS_BAND_CARRIES_A_VOICE_AND_THE_WOVEN_PRODUCT_CANCELS_A_VOTES_SCATTER.md)
  (§5: decode as interference),
  [the record of play](2026-11-23_PLAY_IS_AN_ACT_ANSWERED_IN_KIND_AN_UNANSWERED_ACT_TEACHES_ITS_READER_TO_DISCOUNT_IT_A_RECEIVER_IS_BUDGETED_BY_ITS_PORTS_EVERY_MEDIUM_PROPAGATES_AND_FADES_BY_ITS_QUALITY_AND_A_RHYTHM_IS_A_PERIOD_CARRIED.md)
  (ants carry the part they hold, a colony is a store outside its bodies, a spider builds the
  medium it reads, a flock hands on a turn as a wave), and the canon's warp and weft
  ([04](../../docs/canon/04_GEOMETRY_NAVIGATION_AND_WEAVE.md): a pattern is a receiver's quotient
  over the completed weave, never its central scheduler).

What follows extends these; where a section restates one, it names it.

## 2. The law

**A craft is a partial order of terms joined at crossings. A body makes it with `p` actors, each
holding a store of `S`, coupled through a medium of phase speed `v` and, where it has one, a
conductor of phase speed `v_c`. Its time obeys**

```
T ≥ max( W/p , D , Q/(p β) ),     Q ≥ W / S^(1/(d−1))
```

**(`W` terms, `D` the longest causal chain, `β` the channel each actor has, `Q` the traffic a
`d`-way term forces through a store of `S`). A body short of actors, store or channel stretches in
time, and pays for the stretch with a store of partials. Its parts agree where a clock or a store
reaches every actor sooner than the actors reach each other (the conductor), and they hold where a
closed cycle of the coupling carries a stress with no load outside (a pin).** Weight 0.85 for the
law as the composition of its terms, each of which is standard (§3 to §5).

Read as algebraic geometry: the craft is a complex (terms as cells, crossings as incidences), the
body a covering of it by `p` stores, the conductor a cone over the covering, a pin a cycle of the
coupling carrying a self-stress, and the agreement the vanishing of the first cohomology of the
cone (§6).

## 3. Space against time

### 3.1 Brent, the store of partials and the click

`holarchy.work-depth-bound` holds Brent's bound. One person making `V` voices of a song of length
`L` is the case `p = 1` per voice: `T = V L`. The price of the trade is the store: the `V − 1`
voices already made must be held for the length of the song, `S ≥ (V − 1) L r` at the sample rate
`r`. That is the precise form of his first point: time traded for width costs a store of partials,
and nothing else (weight 0.9).

The voices must also agree in time. A take recorded against a click (a conductor in time) carries
its own error `σ` and no more. A take recorded against the previous take carries the previous
take's error as well: with independent errors the `V`-th voice stands `√V σ` off, the chain of
`receipt.telephone-chain-budget` with unit gain. A partial of frequency `f` cancels against its
twin when two voices stand `1/(2f)` apart (half a turn): at 1 kHz, half a millisecond. So the
highest partial a song must keep sets how fine the click must be, and a looper with no click loses
its high partials first (weight 0.85).

### 3.2 Store against traffic

A term that reads `d` operands (a product of `d − 1` factors into an accumulator, the score's note
into a player's hand into the instrument) can be computed `S^(d/(d−1))` times between refills of a
store of `S` (Loomis–Whitney; Hong and Kung 1981 for `d = 3`, Ballard, Demmel, Holtz and Schwartz
2011 in general; `standard`). The traffic is therefore `Q ≥ W/S^(1/(d−1))`: a matrix product of
`n³` terms through a store of `S` moves at least `n³/√S` words. A larger store cuts traffic only
by its root: density of held state and the volume of traffic trade at that power, never one for
one (weight 0.85).

Put together, a body with fewer hands (`p`), a smaller store (`S`) or a narrower channel (`β`)
makes the same craft by taking longer. That is his second point stated as a bound: scarcity is
paid in time.

### 3.3 Biology lays space from time

- **Somites** (Cooke and Zeeman 1976; Palmeirim and others 1997; `standard`): each cell of the
  presomitic tissue runs a clock of the Her/Hes genes (about 90 minutes in the chick, 30 in the
  zebrafish, 2 hours in the mouse, `from training`), the cells' clocks are coupled through Notch,
  and a front of signal recedes along the axis at speed `v`. A segment is laid where the front
  meets a phase of the clock: its length is `v T`. A body's segments are the partials of a time
  series stored as space (weight 0.9).
- **Phyllotaxis** (Douady and Couder 1992; `standard`): placing each new primordium in time where
  the store of earlier ones (an inhibition field) is weakest gives the golden angle, about 137.5°.
  Actors dispersed around a conductor (the stem's apex) at the most irrational turn shade each
  other least (`rotation.golden-approximants`, `rotation.lock-or-quasicrystal`). The store of
  partials, placed one at a time, makes the spatial arrangement (weight 0.85).
- **Social spiders** (Powers and Avilés 2007; `from training`): in *Anelosimus*, sociality occurs
  where large prey is abundant (lowland tropical forest), and solitary species where it is scarce
  (higher elevations and latitudes). Abundance pays for many weavers in space; scarcity leaves one
  weaver over time (weight 0.75).
- **The Sulfur Cave** (Urák and others 2022, *Subterranean Biology*; `from training`): a sheet web
  of about 106 m² holding about 69,000 *Tegenaria domestica* and 42,000 *Prinerigone vagans*, fed by
  non-biting midges that feed on sulfur-oxidizing microbial mats in the cave's stream. The flux of
  prey is dense and steady, which is the abundance that pays for a spatial ensemble, and the dark is
  thought to lower the cost of neighbours (the larger species does not take the smaller there).
  Nobody conducts it: the sheet itself is the shared store each spider reads (§4.3) (weight 0.7 on
  the figures).
- **One spider** builds an orb in one unicursal pass (radii, a temporary spiral, the capture
  spiral), reading its own threads with its legs to place the next: the web is its store of
  partials, outside its body (the record of play, §4).

## 4. The conductor

### 4.1 A faster channel

An orchestra 20 m wide carries sound across itself in 58 ms; a sixteenth note at 120 beats a minute
lasts 125 ms. Players at the two ends cannot lock to each other by ear within the subdivision, and
lock instead to the baton, whose light crosses the stage in about 67 ns. A string quartet over 3 m
carries sound across in 8.7 ms and plays without one. **A conductor is needed where the medium's
crossing `ℓ/v` reaches a fair fraction of the finest subdivision `τ` the craft needs; it is a
channel faster than the medium** (weight 0.8; the numbers are in the receipt).

The same rule in bodies: myelin raises a nerve's speed from about 1 to about 100 m/s
(`from training`), so long-range timing in a brain rides the faster channel. Packing shortens `ℓ`
instead: parrots and songbirds carry about twice the forebrain neurons of a primate brain of the
same mass (Olkowicz and others 2016, `from training`), so a bird's crossings are shorter. Density
buys the beat; that is one face of the density–volume trade (weight 0.7). It is also his point that
form shapes the outcome: the same law on a body of different `ℓ` and `v` keeps a different beat.

### 4.2 The coherent factor

`coherent_power` (Lean): `N` parts of one amplitude delivered in phase carry `N²` times one part's
power; with no shared phase, averaged over every pattern of signs, they carry `N` times
(`signPower_eq`: the cross terms cancel). The conductor buys the factor `N`.

- **The solenoid**: `L = μ N² A/ℓ`. Every turn links the flux of every other turn through one core,
  so the self-inductance counts `N²` pairs (`N` self terms and `N(N − 1)` mutual ones, each at
  coupling one through a perfect core). A shared store makes every pair's coupling whole without a
  wire between any pair (weight 0.85).
- **The mean field**: in Kuramoto's model each oscillator couples to `r e^(iψ) = (1/N) Σ e^(iθ_j)`,
  the mean of all, and the population locks once the coupling passes `K_c = 2/(π g(0))`, `g` the
  spread of natural frequencies; for a Lorentzian spread `r = √(1 − K_c/K)` above it (Kuramoto 1975,
  `standard`). Fireflies and the heart's pacemaker cells lock this way; pulse-coupled identical
  oscillators always lock (Mirollo and Strogatz 1990). A conductor can emerge from the actors (the
  sinoatrial node) as well as stand outside them (weight 0.8). Hayek's price (1945) is such a mean
  field: each actor reads one number made from all of them (weight 0.7, `agent-inferred`).
- **The stellarator**: field lines on nested surfaces confine where their turn per circuit is
  irrational and form islands at low-order rationals; the most irrational surfaces outlast the
  others (KAM). Actors kept around a conductor must not lock with it at low order, or they form
  islands and leak (weight 0.7, `agent-inferred` as the reading).

### 4.3 A clock or a store

A conductor need not be a clock. A score, a pheromone trail, the silk sheet of the cave and the
Jacquard loom's chain of punched cards are stores every actor reads; Grassé (1959) called building
on a record of the work already done stigmergy. **A conductor is whatever every actor reads sooner
than it reads its neighbours: a faster channel, or a store all of them can reach** (weight 0.75,
`agent-inferred`). The division of labour in social insects follows the same form: each worker
engages with probability `s²/(s² + θ²)` for a shared stimulus `s` and its own threshold `θ`
(Bonabeau, Theraulaz and Deneubourg 1996, `standard`). The stimulus, the colony's unmet need, is the
stored conductor; the spread of thresholds is the diversity that grades the response (weight 0.8).

### 4.4 Ports and heat

A conductor turns `n(n − 1)/2` pair couplings into `n − 1` spokes (`receiver.boundary-ports-count`).
Coase (1937) put the boundary of a firm where the cost of coordinating inside (the hub) equals the
cost of contracting across a market (the pairs): one comparison under two notations (weight 0.6,
`agent-inferred`). Reconciling disagreeing parts at a merge erases the disagreement and costs at
least `k_B T ln 2` a bit (`floor.merge-count-of-a-lap`, `standing.erasure-is-merge`). Parts kept near
a shared clock disagree less before the merge: the erasure falls from about `N log₂(σ/δ)` to
`N log₂(σ_c/δ)` for a target grain `δ`, actors' spread `σ` and conductor-held spread `σ_c`
(weight 0.7). His note that reconciling costs heat is this floor.

## 5. Pins

### 5.1 Stresses minus mechanisms

`maxwell_calladine` (Lean, from rank and nullity on both sides of the rigidity matrix): a framework
of `b` bars on `j` joints in `d` dimensions, with `t` trivial motions (`t = d(d + 1)/2` where the
joints span the space), has

```
s − m = b − d j + t
```

states of self-stress `s` less mechanisms `m` (Maxwell 1864, Calladine 1978, `standard`). A
self-stress is a balance at every joint with no load from outside: a closed ring of bars that holds
itself, against which a next stroke can push. That is his pin, anchor or "ring": a moment of
equilibrium for further action (weight 0.8). A mechanism is a direction no bar resists. Under any
jitter it walks: nothing in the body chooses its place, so its place is whatever the noise left
(`coupling.rigidity-self-stress` holds the sign of the stress; `contact.rigidity-jacobian` the
matrix).

### 5.2 Holds multiply

`capstan_compose`, `capstan_hasDerivAt` (Lean): a thread wrapped through an angle `θ` on a post of
friction `μ` holds `T₀ e^(μθ)` against `T₀` (Euler and Eytelwein, `standard`), and wraps compose by
multiplying. Interlaced threads hold because every crossing multiplies the hold of the ones before
it; a knot is a pin made by friction. `swing.one-stroke-two-grips` reads the same grip from the side
of the stroke.

### 5.3 Warp and weft

On a loom the warp is held: many threads under tension, set up first, the stores and pins in space.
The weft is the current: one thread passed across, pick after pick, an actor in time. Cloth is the
product of the two, `p` warps by `T` picks. Each pick lifts a subset of the warps (the shed), a
binary word; Jacquard (1804) put the words on a chain of punched cards, a stored conductor, which
Babbage took for his engine. Whether a woven pattern hangs together is a question about its crossing
matrix (Clapham 1980; Grünbaum and Shephard on isonemal fabrics; `from training`, weight 0.6). The
canon already says that the pattern is the receiver's quotient of the completed weave and no
central scheduler: the loom's cards schedule, and the cloth's pattern is read off what they wove.

## 6. The rings read by Hodge

Give each pair of actors who hear each other the offset `a_ij` between their parts. On the complex
of the coupling, `a = dΦ + δΨ + h` (`gr.one-way-exact-part`, `hodge.finite-hodge-decomposition`):

- `dΦ`, the exact part, is what one clock accounts for: each actor's offset from the beat;
- `δΨ`, the curl, is disagreement around a triangle: a pair's delay that the third does not see;
- `h`, the harmonic part, is circulation around a cycle that no assignment of clocks removes.

A conductor is a cone: one vertex joined to all, with the triangle (conductor, `i`, `j`) filled
wherever `i` and `j` read each other through it. A cone's first cohomology is zero, so the harmonic
part dies, but only where those triangles are flat, that is, where the players read each other
through the conductor and not through a delayed medium. The rule of §4.1 and this vanishing are one
statement (weight 0.75, `agent-inferred`). The same three parts rank pairwise comparisons as a
global order, a local inconsistency and a global inconsistency (HodgeRank: Jiang, Lim, Yao and Ye
2011). A round, sung as a canon, is a harmonic class kept on purpose: voices offset around a cycle
that closes after whole windings (weight 0.5).

The Hodge conjecture read in this chart (`interpretation`, weight 0.4): a balanced rational class
of the right type is a sum of the classes of pins the variety actually cuts out, its algebraic
cycles; in the orchestration chart, every stable circulation of a whole is built from pinned
sub-assemblies. The construction it asks for is a cone made of the complex's own pins that kills a
given class, degree by degree, which the tree's `hodge.*` rows pose on finite complexes.

## 7. Finding against checking, and skeleton keys

Where the crossings commute (pure offsets, the exact part of §6), the whole is found by one
Laplacian solve, as fast as it is checked. Where their order matters (over and under in a weave, a
braid, the dihedral mirror of `key.mirror-separates-finding-from-checking`), finding becomes a
constraint problem: equations over a non-abelian group can be NP-complete (Goldmann and Russell
2002, `standard`), while a proposed answer is still checked by one product. **P against NP sits at
the crossings that do not commute: a craft whose joints commute is found as fast as it is checked;
a craft whose joints do not may be checked fast and found slowly** (weight 0.65, `agent-inferred`).

A one-way function is a craft whose finished product hides the order it was built in. If P = NP,
every such function inverts in polynomial time: that is a skeleton key. One-way functions existing
implies P ≠ NP and is the stronger statement (Impagliazzo's worlds: none of Minicrypt or
Cryptomania has a skeleton key; `standard`). His claim that there are no skeleton keys is the claim
that one-way functions exist, which is the common judgment of the field (weight 0.75).

## 8. Keys to people

A speaker locates the key of the listener (what the listener already holds) and sends only the
news: the cross-entropy at the listener's face (the loss law of `CLAUDE.md`). A teacher and a con
locate the same key; they differ in whether their acts are answered. The teacher's promised
consequence arrives, and the reading is retained; the con's does not, and the reader learns to
discount the act (`receipt.unanswered-act-is-discounted`). A key of `H(K)` bits is located after
about `H(K)/D` readings, `D` the redundancy a reading carries (Shannon's unicity distance,
`unicity.readings-are-description-over-reading`): every use of a deception leaks part of its key,
and a con must re-key or move on to fresh readers before they gather that many. That is the arms
race, the Red Queen of Van Valen (1973) (weight 0.7, `agent-inferred`).

A basin of readers who share one model shares one key: a single message opens all of it, a skeleton
key local to the basin. Diversity raises `H(K)` across a population and is the defence (the
diversity of MHC genes against pathogens; the monocultures that one blight took, `from training`).
The two extremes he sees, diversity and convergence into basins, are the two sides of the price of
keys: diversity makes them dear, a basin makes them cheap inside it (weight 0.7, `agent-inferred`).

## 9. Normality, the mantissa's partials and the cut

### 9.1 A digit is a division, and a series drives its remainder

Writing a number in radix `b` is the division law of November 29 applied once a place: multiply the
remainder by the radix, keep the integer part as the digit (the quotient) and the fraction as the
next remainder (the cut). When the number is a series, its partials enter the remainder as it goes:

```
x_n = (b x_(n−1) + r_n) mod 1,      digit_n = ⌊b x_n⌋
```

For π in base 16, with `r_n = (120n² − 89n + 16)/(512n⁴ − 1024n³ + 712n² − 206n + 21)` (the BBP
term with its index shifted by one), `⌊16 x_n⌋` is the `n`-th hexadecimal digit of π's fraction
(Bailey and Crandall 2001, `standard`; the receipt checks the first 40 digits from `x_0 = 0`). This
is his "partials of the mantissa" in the division law's own words: each step spreads the remainder
by the radix, adds the series' next partial, and keeps what the cut leaves. `driven_digit_bounds`
(Lean): the step's integer part lies in `[0, b]` and reaches `b` only when the partial carries.

**Normality in base `b` is the equidistribution of that remainder: the store's spread reaching the
uniform measure.** Bailey and Crandall's Hypothesis A, that such driven remainders equidistribute,
would make π normal in base 16 and `ln 2` in base 2 (weight 0.7 that the hypothesis holds; π has
not been proved normal in any base).

### 9.2 Two clocks: the turn and the shift

- An irrational rotation `x ↦ x + α mod 1` is the conductor's clock: it returns near every phase
  (Weyl) and its entropy is zero. Read through a two-interval partition it writes a Sturmian word,
  with exactly `n + 1` distinct blocks of length `n`, the fewest an aperiodic word can have
  (Morse and Hedlund 1940, `standard`). The golden ratio is its extreme: all ones in its continued
  fraction, the slowest to lock (`rotation.golden-approximants`).
- The shift `x ↦ b x mod 1` is the spread: entropy `ln b` a step, and a normal number's word has
  all `b^n` blocks of every length (`radix.normal-shift-equidistribution`).
- A de Bruijn word is the shortest word holding all `b^k` blocks once each: a cyclic tour of length
  `b^k`, an Eulerian circuit of the de Bruijn graph, with a store of the last `k − 1` letters. It is
  the spider's single stroke that visits every cell of the web once. There are `(b!)^(b^(k−1))/b^k`
  of them (de Bruijn, van Aardenne-Ehrenfest, Smith and Tutte; the receipt counts 2, 16 and 24 at
  `(b, k) = (2, 3), (2, 4), (3, 2)`), and `deBruijn_one_walk` (Lean) shows one walk of `k` steps
  joins any two states: `A^k` is all ones, and the shift mixes completely within its block length.

His list of constants lies along this line: φ at the turn's end, de Bruijn at the shift's end at the
least length, and π, `e` and `√2` conjectured at the shift's end in base 10 (Borel's conjecture for
algebraic irrationals). **An orchestrated craft runs both clocks: a turn that every actor returns
to (the beat), and a shift that multiplies detail by the radix and spills the top digit out as the
written part** (weight 0.6, `agent-inferred`).

### 9.3 Each constant has its own conductor

A constant is plain in its own chart: `e` is 2.111… in the factorial radix and π is 2.222… in
Rabinowitz and Wagon's mixed radix (`radix.spigot-own-chart`); π's base-16 digits come out
independently through BBP (`radix.bbp-digit-extraction`); φ is all ones as a continued fraction. In a
radix independent of that chart it is conjectured patternless (`radix.normal-readers-independent`:
16 and 10 read independently). The base-10 reader of π therefore meets a craft that must be carried
globally (every digit waits on the carries from all deeper places), where the base-16 reader meets
one whose digits are made apart by separate actors, each term computed modulo its own denominator
(weight 0.75).

Normality is a statement about stores: a sequence is normal exactly when no finite-state
compressor shrinks it (Schnorr and Stimm 1972; Dai, Lathrop, Lutz and Mayordomo 2004, `standard`).
A reader whose store grows as `log n` reads π's base-16 digit `n` in about `n log n` operations. π
has three orchestrations on the frontier of `code.window-cost`: BBP (a store of `log n`, a time of
`n log n`, one digit, base 16), the Rabinowitz–Wagon spigot (a store of `n`, a time of `n²`,
streaming in any base), and binary splitting with fast products (a store of `n`, a time of about
`n log³ n`, every digit). They are §3's trade at the size of one constant: scarce store, long time.

### 9.4 The fine pathway

Almost every number is normal in every base (Borel 1909, `standard`): that is the exterior
statement, a measure, a temperature. To show that one given constant is normal, one must follow its
own orbit through the store. Matter has the same split: light scattered sideways by a fluid
measures its density fluctuations, proportional to `k_B T κ_T`, not its mean density
(Einstein–Smoluchowski); it diverges at a critical point (opalescence), and a perfect crystal
scatters none sideways. Two bodies of one mean density and temperature, a glass and its crystal,
relax on times orders of magnitude apart, because the gap of the graph of paths between their
microstates differs (`key.navigation-floor-ceiling`: a walk is within `√n (λ/d)^t` of uniform).
**The exterior averages fix the measure; the pathways' gap fixes the clock** (weight 0.8). This is
his point about the microstate lattice, and it is what a proof of π's normality would have to
supply.

## 10. The medium, density and mass

[The division record](2026-11-29_A_DIVISION_IS_A_CUT_THE_MODULO_IS_CANONICAL_THE_REMAINDER_IS_A_SECTION_ITS_SIGN_IS_THE_DIRECTION_OF_ITS_NEXT_CARRY_AND_A_BLOCK_DIVIDED_BY_ITS_PORTS_LEAVES_THE_COVARIANCE_OF_THE_LAWS_THAT_SHARE_IT.md)
§9 read ε and μ as the vacuum's two stores, their product the tick and their ratio the impedance.
In a material medium:

- **The count of stores sets the index.** `(n² − 1)/(n² + 2) = N α/(3 ε₀)` (Lorentz–Lorenz,
  `standard`): the refractive index depends on the number density `N` of microscopic stores and the
  polarizability `α(ω) = (e²/m)/(ω₀² − ω² − iγω)` of each, a resonance with its own loss. There is
  no bulk temperature in it: the fine lattice's count and resonances set the medium's clock.
- **The wave in glass is an orchestra.** By the Ewald–Oseen extinction theorem the incident wave is
  cancelled inside the medium and replaced by the coherent sum of the stores' re-emission, which
  travels at `c/n`. The sideways part is the incoherent sum and measures the fluctuations (§9.4):
  the blue of the sky.
- **A held store makes a mass.** In a plasma `ω² = ω_p² + c² k²`, `ω_p² = n e²/(ε₀ m_e)`: light
  there behaves as a particle of mass `ħ ω_p/c²` (Anderson 1963, the root of the Higgs mechanism;
  `standard`). `held_store_speed` and `phase_times_group` (Lean): for `ω = √(a + c² k²)` the current
  moves at `c² k/ω`, and phase speed times current speed is `c²`; with `a = m² c⁴` it is a particle's
  `v = p c²/E`.

**Speed is the flux passed over the energy held. The more of its energy a current must keep in
stores that do not travel with it, the slower it moves; the limit where all of it is held and none
flows is rest mass, `E = mc²`** (weight 0.75 as the reading; the physics is standard). The density
against volume trade of the lens is this: more stores charged per volume, a slower current, more
energy held. Heat kept at rest adds `Ė/c²` to the mass (`mass.invariant-rate`).

**Lloyd's ratio** (`lloyd_ratio`, Lean; Lloyd 2000): at both the Margolus–Levitin rate and the
Bekenstein bound, a body makes `2 ln 2/π² ≈ 0.14` operations per bit it holds in one crossing of
light, whatever its energy and radius. The densest store, a black hole, is the most serial: it
cannot touch each bit once per crossing. Ordinary matter holds far fewer bits than its bound
(`B_max/B ≫ 1`), so each bit is acted on many times between two crossings: dispersed actors act on
their own between beats, and the conductor's beat is coarse beside them (weight 0.8). The
correlation time of an interior with its exterior is its count over its port's rate
(`receipt.interior-correlates-at-its-ports-rate`).

**Physarum** (Tero and others 2010; Bonifaci, Mehlhorn and Varma 2012; `standard`): a tube's
conductance grows with the flux through it and leaks, `dD/dt = |Q| − γD`, and the network converges
to shortest paths. A store charged by its flux and leaking by its own dynamics solves navigation
with no conductor and no neurons. It passes the guide's test for a store (a balance over time, and
a read that costs a flux), and it is a deposition law (weight 0.85).

**Economics**: Smith's pin factory (1776) split one craft across ten workers in eighteen
operations, about 48,000 pins a day against perhaps twenty for one worker alone (`from training`):
§3 in space. Ricardo's gains from trade come from ratios of costs, never from their absolute
levels: the ratio object (weight 0.6, `agent-inferred` as the chart).

## 11. What follows for the machine

Sent to the lead as guesses; no card time is asked from this thread.

1. **Reconcile heads by their coherent sum.** An ensemble write reads the heads' complex amplitudes
   and their order parameter `r = |Σ w_h e^(iθ_h)|/Σ w_h` at each place. Guess: places in the lowest
   fifth of `r` hold more than half of the panel's disagreeing letters (weight 0.6).
2. **Read the bank's melt as a force or a mechanism.** The prime circle bank's periods fell from
   41–307 to 29–80 under training. From the lap means' saved states, the drift is ballistic
   (growing with laps: a force the comparison exerts) or diffusive (growing with their root: a
   mechanism, a direction no constraint pins). Guess: ballistic (0.65). The held-bank arm then
   removes a force the line wants, and its read shows a cost in nats beside the pitch it recovers.
3. **Count plays from the card.** Resident threads `n(r) = min(1536, 32 ⌊65536/(32 r)⌋)` at `r`
   registers a thread (`holarchy.register-file-resident-threads`); periods coprime and sized by
   coverage, never a power of two.
4. **Place agreement by crossing time.** Heads that must agree within a tick share a block (shared
   memory and a barrier are the faster channel); heads that may drift across ticks span blocks and
   agree at a launch. A conductor is needed where a crossing exceeds the finest tick the agreement
   needs (weight 0.6).
5. **The looper.** A second level written against a held first aligns to the section clock, never
   to the first level's own timing; a chained alignment's error grows as the root of the number of
   levels (weight 0.6).

Not transferred: an orchestra's sizes, Kuramoto's spread law, any figure from biology or economics,
the plasma's mass, and P against NP. They are charts; no part of the machine is designed from them.

## 12. Receipts

- [`receipts/2026-11-30_orchestration/checks.py`](receipts/2026-11-30_orchestration/checks.py)
  and its output: the BBP term against `r_n` for six terms; 40 hexadecimal digits of π from the
  driven remainder against the known expansion (equal); `A^n` all ones for the de Bruijn graphs
  `(2, 2)`, `(2, 3)`, `(3, 2)`; the BEST count against a brute-force count of cyclic de Bruijn words
  (2, 16, 24); Lloyd's ratio 0.1405; the sign-averaged power `N` against the coherent `N²` over
  roots of unity; the crossing times; a plasma's photon mass at `n = 10¹⁸ m⁻³`.
- Lean: `HolonicsResearch/Foundation/Orchestration.lean` builds (`lake build
  HolonicsResearch.Foundation.Orchestration`, 8,706 jobs, in a cloud container at the pinned
  toolchain).
- Atlas rows: `holarchy.stresses-minus-mechanisms`, `holarchy.conductor-coherent-factor`,
  `holarchy.split-across-parts-or-time`, `radix.de-bruijn-one-walk`, `radix.driven-remainder-digit`,
  `floor.lloyd-ops-per-bit-per-crossing`, `em.held-store-sets-the-speed`,
  `contact.capstan-hold-multiplies`.
