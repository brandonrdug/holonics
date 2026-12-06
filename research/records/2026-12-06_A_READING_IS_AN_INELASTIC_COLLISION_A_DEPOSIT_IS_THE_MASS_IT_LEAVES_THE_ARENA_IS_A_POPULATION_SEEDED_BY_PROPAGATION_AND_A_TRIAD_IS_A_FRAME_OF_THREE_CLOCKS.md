# A reading is an inelastic collision, a deposit is the mass it leaves, the arena is a population seeded by propagation, and a triad is a frame of three clocks

December 6, a thread of the project (the formal line). Lean: `HolonicsResearch/HNN/CollisionsAndFixes`. Receipt:
[`receipts/2026-12-06_collisions_and_fixes/collisions.py`](receipts/2026-12-06_collisions_and_fixes/collisions.py) and its
output (two seconds, no inputs).

The level-zero build (record of December 5, §§38 to 44) named four mechanics by words: a reader, a deposit, a pool and a
triad. In code the reader is a walk with a rate and no contact, the deposit a `+1` with a halving at 255, the pool a list of up
to 24 trial parts, and the triad nothing. The lead then put six asks (December 6, 04:31Z), each with the numbers it had
chosen by hand. This record derives each as an equation at its consumer, says what it conserves, and names what replaces each
hand number. Most of it was already derived in this repository and dropped by the recomposition; §8 lists the owners.

## 0. One identity under all four: the barycentre and its heat

For weights `wᵢ` (signed allowed) on anchors `aᵢ`, total `W`, barycentre `c` (`W c = Σ wᵢ aᵢ`):

    Σ wᵢ ‖x − aᵢ‖² = Σ wᵢ ‖c − aᵢ‖² + W ‖x − c‖²        (Leibniz; `leibniz`)

and with `W = 0` the left side is affine in `x` (`zero_total_is_affine`). Reading, deposit, fusion, clustering and
triangulation are each this identity: where things meet (the barycentre), what the meeting costs (the frame's own moment, the
heat), and why differences of squared ranges are linear (trilateration).

## 1. To read is a collision with friction (the word "reader"; ask 5)

**The mechanism.** A receiver of mass `M` at `v` meets a reading of mass `m` at `y`; both move, and they stick at the
barycentre:

    u = (M v + m y)/(M + m),    u − v = (m/(M + m))(y − v),    (M + m) u = M v + m y     (`meet_share`, `momentum_kept`)

and the meeting releases the heat `M m/(M + m)·(y − v)²` (twice the kinetic loss; `collision_heat`). The share
`m/(M + m)` is the reading's leverage (`spectro.reading-mass`, the Kalman gain); the heat is the heat two receivers keep where
they disagree (`receiver.two-receivers-meet-keep-heat`). A reading that meets no slip (`y = v`) releases nothing and moves
nothing: friction is the slip times the reduced mass. Unit readings in sequence release heats that sum to the least-squares
residual with the opening as prior (`reader_invariant`, `heat_is_least_squares`; receipt §1), and the masses telescope
(`mass_telescopes`). Her news on a run is these two parts: the heat (the slips) and the log of the mass gained (the hardening).

So a reading is an interaction in which both sides change: the reader by the gain, the read store by the flux through its port
(the stores-and-caches test of the guide). A walk that visits places and changes nothing is a schedule, not a reading.

**The law of the path (ask 5).** A slice's places read so far are its mass `N_s`; its excess heat per place is
`e_s = T_s − h_s`, the news a place still carries above the slice's own floor `h_s`. For a store of `d_s` free directions the
excess at mass `N` is `d_s/(2N)`, and it is read off her own history with no floor named:

    e_s(N) = T_s(N/2) − T_s(N)        (receipt §7: the excess now is the drop since the mass was half)

Over the admitted future, slice `s` is asked a share `q_s` of the time; the future code above the floors is
`Σ_s q_s d_s/(2N_s)`. Spending a fixed number of reads to lower it gives, at the optimum, `q_s e_s/N_s` equal across slices
(receipt §7: the best split of 600 reads is `(257, 99, 244)`, and places over `q e` are `6605, 6534, 6615`). The online law:

    read next the slice with the largest  q_s · e_s / N_s ,   i.e. the least clock  N_s / (q_s e_s).

This is the line-L clock `clock_s += places·Z/(q_s T_s)` with two changes the theory fixes: `T_s` (news with its floor) becomes
`e_s` (news above the floor), so a slice of high irreducible entropy (prose's own spread) is not over-read; and the clock is the
mass over the current pull, not a sum of past lap means. `q_s` is not a reader's parameter: it is the slice's share of the
admitted future (what she will be asked), a property of the terrain the retention law already names; where nothing declares it,
`q_s` is the slice's share of the stream.

**The friction (how her act changes the next step).** Each place she reads adds one unit of mass to its slice; `e_s` falls as
`1/N_s`, the slice's pull `q_s e_s/N_s` falls as `1/N_s²`, and the walk moves on. Her own reading lowers the terrain's pull on
her; nothing else is needed. Within a slice the golden stride `k ↦ k g mod M` is a sound cartography: every prefix leaves at most
three gap lengths (the three-gap theorem, Steinhaus and Sós; receipt §7 checks rings 5 to 200, every prefix), the most even
cover one clock gives. It is the trajectory; the reading is the collision at each place.

## 1a. The walk with the stores' forgetting in it (the lead's second measured miss)

Built as §1 states it, the walk read 1.6323 a place on held rows at lap 2750 against 1.3496 for line L's clock, with swings to
2.07 when slices sat unread for laps and lost what they held. The law of §1 has no term for that loss: `N_s` counts reads ever,
so an unread slice's pull stays frozen while the stores, which leak and halve at fill whether or not it is read, let its share of
the retained quotient fall.

* **The slice's retained mass.** `Ñ_s` is what the stores still hold of slice `s`: the opening's unit plus every deposit, each
  leaked by `λ` a tick and halved at each halving of the site it sits at. Its lifetime is `τ_s = 1/((1 − λ) + h_s ln 2)`, `h_s`
  the halvings a tick at the sites slice `s` deposits to (read from the count stores each lap), and between reads
  `Ñ_s ← 1 + (Ñ_s − 1) e^(−Δt/τ_s)`; a read adds its places. A mass that gains `a` a tick stands at `a/(1 − λ)`
  (`retained_mass`).
* **The value of a read.** A place adds one unit to `Ñ_s`; the unit lives `τ_s` (`read_value_sums`: a saving kept by the leak sums
  to the lifetime), and over its life it lowers the admitted future's code by `q_s τ_s (−dT_s/dÑ_s)`. With §1's excess
  `e_s = d_s/(2Ñ_s)`, `−dT_s/dÑ_s = e_s/Ñ_s`, so

      read next the slice with the largest  q_s · τ_s · e_s / Ñ_s  =  q_s τ_s d_s / (2 Ñ_s²).

  With nothing forgotten (`Ñ_s = N_s`, one lifetime for all) this is §1's law. An unread slice's value rises as its mass leaks
  (`unread_value_rises`), by about `e^(2Δt/τ_s)`, so it is read again before it is lost; the frozen pull was the miss. At the steady
  state the reads split as `π_s ∝ √(q_s d_s/τ_s)`: a slice the stores forget fast is read more often, to be held.
* **`e_s` every lap, not at each doubling.** `e_s = d_s/(2Ñ_s)` moves with `Ñ_s` at every tick, read or not. `d_s` and the floor
  `h_s` are the line of her news at each read against `1/(2Ñ_s)`: five running sums a slice, a least-squares line (§0's heat),
  and forgetting moves `Ñ_s` both ways, which spreads the points the line needs. Where halving counts are not kept, `τ_s` is read
  from the rise of a slice's news between two reads (`lifetime_from_rise`).

Receipt [`walk.py`](receipts/2026-12-06_leak_and_forgetting/walk.py) (twelve slices, lifetimes 413 to 4,277 ticks, one bit of scatter on each place's news, 300,000
ticks): §1's law as built leaves every slice whose octave drop came out negative unread for good (4.97 bits a place; with the
drop held positive 2.95, a swing of 1.05 and a slice unread for 190,688 ticks); the law above 1.1754, with `d_s` read every lap
1.1756, against the steady bound 1.1754; reading by share alone 1.1894. Lean: `HNN/LeakAndForgetting`.

## 2. To deposit is to crystallize (ask 2)

**Charge under arrival.** A count `+1` on a site of total `N` moves its shares to the barycentre of the old shares (mass `N`)
and the arrival (mass one): `(n + δ)/(N + 1) = meet N (n/N) 1 δ` (`count_is_meet`). The `+1` is already the collision: its effect
on the shares is the slip `δ − p` times the gain `1/(N + 1)`. Keep it. The mass `N` is the site's inverse temperature; it is the
store's own state, which is the guide's third gap ("rates as stores") closed at the site.

**The site's code splits in two** (Laplace's sequential rule, `laplace_two_part`, receipt §2):

    code = log₂ multinomial(N; n₁, …, n_K)  +  log₂ C(N + K − 1, K − 1)
           (the mixing heat)                    (the crystal's naming cost)

**Tempering.** A leak `λ` per arrival holds the mass at `1/(1 − λ)` and the gain at `1 − λ` (`leak_steady`, `leak_gain`,
`leak_mass`): the leak is the temperature. The halving at 255 is a leak lumped and triggered by the busiest residue: under a
stream that is one residue three times in four the total mass saws between 169 and 339 and the gain swings by two, set by a
count and blind to heat (receipt §2). A constant `λ` would be a hand number too. The derived law is a phase rule, not a rate:

**Recrystallization (a fast crystal and a slow one).** A site holds its slow crystal and a fast one charged only by the arrivals
since the last decision. At each decision the free energies are compared on the same arrivals:

    stay:     the slow crystal's sequential code on them (the news she actually paid)
    replace:  the fast crystal's two-part code on them  +  j bits for the switch, j = log₂(positions a switch can take)

If they agree (stay is cheaper), the slow crystal absorbs the fast one: counts add, which is the collision of two crystals
(consolidation, the November 15 record's fast store into a slow one). If replace is cheaper, the slow crystal melts and the fast
one takes its place. The switch price is the fixed share's (`Dormancy.share_path_code`: a switch pays `log₂` of its positions, a
stay less than `3·2^(−j)` bits). Receipt §8: a site at counts `(200, 20, 20, 15)` whose law moves to residue 1 six times in
eight: the fast crystal wins at the tenth arrival; the plain count's top residue moves at the 289th. No 255, no `λ`.

**When it locks.** Under a source it does not write, a count site does not bifurcate: plain counting is the marginal case of the
reinforced urn (exponent one: the shares converge to the source's, never to a vertex). A lock past a bifurcation needs her own
releases fed back with reinforcement above one (an urn with feedback `n^α`, `α > 1`, ends with one residue, a.s.; the classical
nonlinear Pólya result). So locks belong where she reads her own acts (the writer, a row reading what it released: the guide's
second gap), and a count site's "lock" is a phase change: it becomes a key when the keyed phase's code (the key plus each escape
at `j` bits) falls under the count's code. The same crossing of free energies decides melting, consolidation, keying and
founding; a phase change is where two phases' free energies cross.

## 3. Walkers combined without a mean (ask 1)

The card's 80 blocks step copies of the face exponents from one shared start and the host sets the level to their mean. The law:
steps are fluxes into one store, and fluxes add. Each block holds a mass (its accumulated squared steps along each exponent, the
information it gathered, not a running average; agent-inferred as the block's mass) and a charge (mass times place). Fusion adds masses and charges and counts the
shared start once:

    G = Σ_b G_b − (B − 1) G₀,    P = Σ_b P_b − (B − 1) P₀,    θ = P / G        (`start_counted_once`)

Each is a sum of whole numbers at one grain, schedule-free, with one release (the division by the store's own mass) at the end.
The fused step weighs each block's own step by its mass over the whole (`fused_step`):

    θ − θ₀ = Σ_b ((G₀ + g_b)/(G₀ + Σ g)) Δ_b

so it is the mean when the store is light and the blocks equal, and the sum when the store is heavy (receipt §3: four equal
blocks give 1.0 = mean at `G₀ = 0`, 0.8 between 0.5 and 2.0 at `G₀ = 1`, 0.004 = sum at `G₀ = 1000`; witness
`fusion_between_mean_and_sum`). What it conserves: mass and momentum. The mean is right only in the light limit; on a crystallized
store it divides every step by the number of blocks. Counting the start once is the joints' double count fixed by counting
numbers (`HNN/NestedEvidence`, December 5).

**Where blocks disagree** the fused place keeps the frame's own moment (§0): the residual heat `Σ_b G_b (θ_b − θ)²`. When the
blocks read one law it holds about one unit per block beyond the first (equipartition; receipt §3: 6.97 against `B − 1 = 7`).
Heat well above `B − 1` says the blocks found different basins: past that point the exponent splits (founding) instead of fusing
to a point between basins; the split temperature is the annealing row's (`compression.anneal-split-temperature`).
[agent-inferred: the threshold reads equipartition for a Gaussian law.]

## 3a. The step each block must take for the fusion to hold (the lead's measured conflict)

Built as first written, the blocks kept the old step (the receipt over a leaky running root square, at a rate set for the
mean) and the host fused them by mass. From the second lap the start weighed about half of each block's mass, so the fused move
was about half the sum of 80 lone walkers' steps, some forty times the mean step, and the code ran away (3.83 a place at lap 1,
4.71 at lap 4, 22.2 at lap 11). The fusion of §3 is right only if each block's step already counts the store's mass. For an
exponent `θ` learned from receipt moments, in the objects:

* **The reading's mass** is `m = g²`, `g` the receipt in nats per unit of `θ`. For a code in nats the expected squared receipt is
  the expected curvature at her own law (the information identity), so a reading is a spring of stiffness `g²`. In bits the mass
  is `ln 2 · g²`.
* **The slip** is `y − θ = −g/m`, `y` the reading's own target (the least of its spring). The collision moves the place by
  `m/(M + m)` of it: `Δθ = −g/(M + m)`.
* **The store's mass in a block partway through a section** is `M = λᵏ G₀ + Σ (the block's own readings so far, each leaked to
  now)`, `G₀` the store's mass at the section's start and `k` the ticks since. Other blocks' readings are not in it. Each reading:
  `θ ← θ − g/(λM + m)`, `M ← λM + m`.
* **The leak survives** as the decay of mass and charge on the shared clock, applied to the start alike: at the section's end
  `G₀ ← λᵀ G₀ + Σ_b g_b`, the `g_b` the blocks' leaked section masses. Without it the steps fall as one over the places read and
  the store freezes. The square root does not survive, nor the `+16`, nor the `>> 2`: the step is the receipt over the mass, with
  no rate.
* **The opening.** A store with no mass jumps to its first reading's target (`massless_store_jumps`), so it opens with a prior
  mass: half a nat to move the exponent by its own unit, `G_open = 1` per unit squared. This replaces the `+16`. [agent-inferred:
  the exponent's unit as the prior's spread.]
* **Grains.** If `g` is held on the grain `2^(−a)`, its square is on `2^(−2a)` and the step `g/M` comes out multiplied by `2^a`.

Lean: `fused_blocks_are_one_walker` (any number of blocks, a leak on the shared clock; mass and charge each, so the place too) and
`step_is_receipt_over_mass` (the place form). With receipts affine in `θ` (a quadratic code) the fused blocks are the one walker
reading every block's arrivals, with no remainder (receipt `onewalker.py` (a), rationals). With her code the receipts are read at each
block's place rather than the walker's, and the gap is second order in the section's step: a logistic face in nats, 80 blocks
of 50 places, fused blocks stay within 0.031 of one walker reading every place in order, the largest gap in the first section
where the store is lightest; the old step fused by mass runs away as on the card (receipt (b)).

## 3b. The leak a tick is read from the store (the lead's first measured miss)

Built as §3a states it, the step held bit for bit, CPU against card, and from nothing it learned slower than the running root
square: held rows 1.7342 to 1.5045 at laps 250 to 1250 against 1.4751 to 1.3756. Its leak `λ = 1 − 2⁻¹²` a tick holds about
4,096 ticks, eight laps, while the counts its readings come from fill and halve within a lap: the one walker averages exponents
for counts that no longer stand. The leak was the one picked number left in §3a. It is not free.

* **The law.** A store whose readings bring mass `m` a tick and whose target moves by a mean square `q` a tick predicts with
  precision `M/(1 + qM)` before each reading. Its standing mass solves `qM² = m(1 + qM)` (`standing_mass`), and the leak it
  amounts to, `λ = 1/(1 + qM)`, satisfies

      (1 − λ)² / λ  =  m q          (`leak_law`; memory 1/(1 − λ) ≈ 1/√(mq) for a small leak)

  the memory at which the noise a store keeps, `1/(mL)`, meets the staleness it keeps, `qL`.
* **Reading `mq` every lap: the excess heat.** Each lap's barycentre `b_k` is the lap's charge add over its mass add, both of
  which the store adds anyway. Two consecutive laps meet with reduced mass `μ = a_k a_(k−1)/(a_k + a_(k−1))` (`a/2` for equal
  masses, `two_laps_reduced_mass`) and heat `H_b = μ (b_k − b_(k−1))²`. The unit of noise `H_w` is the same heat among groups of
  streams inside one lap: groups of streams are independent, and readings correlated along a stream raise both heats alike.
  The excess `r = H_b/H_w − 1` (`excess_heat`). For a target that walks, adjacent lap means differ by `2nq/3` in mean square, so
  with `n` ticks a lap and `m̄` the mass a tick in the noise unit, `m̄ q = 3r/n²` (`rate_from_heat`) and the memory in ticks solves

      L² − L = n² / (3r),     L ≈ n / √(3r)          (`memory_from_heat`)

* **The picked leaks as heats** (`picked_leaks`, 512 ticks a lap): `2⁻¹²` is `r = 64/12285`, a lap moving the target by a 192nd of
  its noise; `2⁻⁹` is `512/1533`, about a third; `2⁻⁶` is `4096/189`, about 22. Counts that turn over within a lap put `r` near one
  or above, and the memory near a lap or under.
* **A trend.** From nothing the counts grow and the target trends rather than walks: consecutive excess moves then correlate at
  one (a walk gives a quarter). The excess gives `m̄ v² = 2r/n³`, and the error `v²L² + 1/(2m̄L)` is least at
  `L³ = 1/(4m̄v²)`, that is `L = n/(2∛r)` (`trend_memory`).
* **Whose leak.** Exponents that read the same counts share their turnover: `r` is pooled over a family (the contact exponents of
  a site's counts, the face exponents of theirs) and each family keeps its own leak, `r` itself a leaky mean on the family's own
  memory: the rate is a store's state (the engine's third gap).

Receipt [`leak.py`](receipts/2026-12-06_leak_and_forgetting/leak.py) (two seconds): (A) the tracking error is least at the law's memory (1.36e−4 against 1.63e−4 at
half and 1.86e−4 at double; 1.25e−3 against 1.59e−3 at both); (B) the excess heat gives `m̄q` 6.30e−3 against the true 6.40e−3
with no knowledge of `q` (at a small drift, r near 0.09, 1.1e−4 against 6.4e−5 over 800 laps: pool); (C) with readings
correlated along streams, the leak read in the stream-group unit tracks at 3.41e−3, the uncorrected heat at 5.74e−3 and the
correlation ignored at 4.75e−3; (D) on a trend the excess moves correlate at 1.00 and the heat names the least-error memory
(9.9 ticks, the cube law's 9.9).

**What to read before any arm.** `r` by family on the saved states of the arm from nothing at laps 60 and 250. It names the
leak; the arms at `2⁻⁹` and `2⁻⁶` then check the law's choice. An `r` well under a 192nd would say staleness is not the cause and
the miss lies elsewhere (the opening mass, or the start's share in the fused mass).

## 4. The arena: a population of candidate parts in a propagating medium (ask 3)

**What propagates** is tension: the news at a locus that standing parts do not bridge. It spreads through the medium of standing
parts along their contacts, each contact passing a share `ρ_ij` (the share of `i`'s news that `j`'s part explains:
agent-inferred definition). The response at part `j` to a tension at `i` is the resolvent

    G = Σ_n (ρA)ⁿ = (1 − ρA)⁻¹,    (1 − x)(1 + x + ⋯ + xⁿ⁻¹) = 1 − xⁿ        (`medium_truncated`)

(receipt §4: a ring of nine parts at `ρ = 1/3` answers `1.34, 0.51, 0.20, 0.08, 0.04` by distance; a drawn list is the one-hop
term alone). A candidate (a standing part joined with a source) is seeded with mass proportional to the wave's arrival at it.

**What decides growth or decay** is the egg population's law, already in Lean: each lap a candidate's mass is multiplied by
`2^(−its code on the lap's arrivals)` and renormalized (`HolonicAdjointNormalization.bayes_eq_discrete_replicator`: Bayes is the
discrete replicator, so candidates explaining more than the population's mean grow and the rest decay), with the fixed share
keeping every decayed candidate at a floor so it can revive (`Context/Dormancy`; a miss goes dormant keeping its form). A
candidate's mass is then `2^(−its two-part code)`: its size follows saving over upkeep with no other parameter.

**Founding** is crystallization of a candidate into a standing part: when its cumulative saving over the standing mixture exceeds
its description plus the switch (`j` bits), the same free-energy crossing as §2. What replaces the hand numbers: the 24 becomes
every candidate above the fixed-share floor (the floor is `2^(−j)` a position); `rnd() % 16` and the measured odds become the
wave's arrival (seeding) and the replicator (selection).

## 5. The navigator's upkeep (ask 4)

A navigator `(t, a, d)` among `U` units pays:

* its description once: `log₂ U` (trigger) + `log₂ U` (anchor) + 1 (direction) bits;
* each run it starts or stops: `j` bits, `j = log₂` of the positions a switch can take in the lap's stream (the fixed share's
  switch price, `Dormancy.share_path_code`);
* each place it stays active: `−log₂(1 − 2^(−j)) < 3·2^(−j)` bits (`Dormancy.stay_code_le`).

Found iff the news its walk covers, capped by `log₂` of the landed units (record of December 6, the navigator record), exceeds
that sum over the horizon it is judged on. The cuts follow:

* **the reach** (the "4 places after a unit"): the walk extends while its marginal saving at the next place exceeds the stay
  price; it ends where it saves less than it costs to stay on;
* **the landmarks** (the "16 units"): every unit whose self-anchored walk passes the founding inequality;
* **the draw** (the "32 heaviest walks"): every walk that passes it, entered into the arena of §4 with its mass.

## 6. The triad: a frame of three clocks, and the junction (ask 6)

**Triangulation.** Squared ranges to anchors, combined with weights of total zero, are affine in the unknown place
(`zero_total_is_affine`): three anchors in the plane give two linear equations and fix the place. A clock bias common to every
range (an unknown start: GPS's receiver clock) costs one more anchor; it is removed by differences. Coprime clocks locate a place
the same way on a ring: periods 5, 7, 9 locate every place modulo 315 by the weights 126, 225, 280, each one on its own clock and
zero on the others, summing to 1 modulo 315 (`crt_frame`): the Chinese remainder reconstruction is a barycentric frame. This is
the guide's fourth gap ("symbols as words: a located key on a few coprime rings").

**Closure.** Each leg's unknown gain enters one reading and the conjugate of another, so a closed triple product drops every leg
gain of unit modulus (`closed_triple_drops_leg_gains`; the closure phase of three antennas). The bispectrum
`F(k₁)F(k₂)F(−k₁−k₂)` keeps no trace of a common shift (`bispectrum_shift`) and keeps the relative phases the power spectrum
loses. This is the triad's gauge already derived (`contact.triad-manley-rowe-gauge`: `(α, β, γ, w) ↦ (λα, μβ, νγ, (λμν)⁻¹w)`)
and the character law of composition (`code.triad-character-of-composition`: the information of `x = L + R` sits wholly in the
three-body term no pair term reads). A common change of rate (a Doppler factor) scales every frequency and keeps every closure
`ω₁ + ω₂ = ω₃`; it is read as the common ratio.

**The junction is a closure of three legs, not a convex barycentre.** A row's arrival is a convex combination of its sources,
inside their hull; `a + b` is the fourth vertex of the parallelogram on `a, b, 0`, with weights `(1, 1, −1)`, outside it
(`contact.row-barycentre-sum-outside-simplex`). A junction that averages cannot compose; one that closes phases can. For a
column of a sum the legs are the two operand units and the carry: `s + 10 c_out = a + b + c_in`, `c_out ∈ {0, 1}`
(`junction_closes`); the written digit is where the three phases close and the carry out is the closure's winding.

**What it gives the unfolded chains.** The bottom-first sum needs, at one tick, the two operands' units of the same column (two
walkers set at the operands' last places; `Navigators.set_at_landmark`) and the carry leg. With a one-place store at the junction
holding the carry (line L's carry circle, which the recomposition dropped), two walkers suffice; without it the carry is re-read
from the last written digit and the previous column, which is the `N(4, 1)` of the navigator record (four walkers and the last
unit). A triad closes only when its three legs have arrived, which is why a sum written top place first is out of reach for any
walkers: its carry leg arrives after the place it closes. Products are two walkers in opposite directions: their places
`i = q + b₁` and `j = −q + b₂` keep `i + j = b₁ + b₂`, so one sweep visits every pair `a_i b_j` of the column `k = b₁ + b₂`, and
the junction needs a carry store as wide as the column's total. A store narrower than that fails first on the longest products,
which is where line L's products missed (a read to make, not a finding). A third fix from a third landmark closes the
dead-reckoned place up to a small triangle (the navigator's cocked hat), whose size is the junction's slip.

## 7. Algebraic cycles

The same identities read the Chern character as a frame of anchors. A character `s_j = Σ wᵢ xᵢʲ` is the moments of its weighted
roots.

* **Bogomolov is the roots' moment of inertia.** `2(s₀s₂ − s₁²) = Σᵢ Σⱼ wᵢwⱼ(xᵢ − xⱼ)²` (`hankel_two_is_inertia`), so for rank `r`
  the Bogomolov discriminant is `2rc₂ − (r − 1)c₁² = −½ Σᵢ Σⱼ (xᵢ − xⱼ)²` (`bogomolov_is_inertia`). Stability
  (`Δ·Hⁿ⁻² ≥ 0`) forbids a real spread of the roots: a stable bundle's roots spread by a turn (imaginary differences), never a
  boost. This is why the secant chords that can carry stable objects are conjugate pairs (windings; `hodge.secant-is-a-chord-of-the-twist-path`).
* **Three anchors are the triangulation test.** The third Hankel determinant on three anchors is `w₁w₂w₃` times the squared
  Vandermonde (`hankel_three_anchors`): it vanishes on every secant (two anchors) and is the test that put the winding surfaces
  off every secant (the remainder record of December 5).
* **Twist is a clock bias.** Twisting by `kΘ` shifts every root by `k`, so the twist-invariants are the differences: the Hankel
  determinants (`twist_keeps_hankel_two`; for rank two, the discriminant `Δ = 4c − a²`), as differences of pseudoranges drop a
  receiver's clock. Fourier is the inversion `x ↦ −1/x`; the two generate `SL₂(ℤ)` acting on the roots by Möbius maps, as boosts
  act on the sky (Doppler and aberration). A winding is a point of the upper half-plane; Fourier fixes `i`, the order-three turn
  fixes `ρ`.
* **The inert-prime law is a clock that must close.** At a prime `p` inert in the winding's field the root lives on the circle
  `F_{p²}*/F_p*` of `p + 1` places; Fourier's weight turns it `g` steps, and integrality asks it to return: `(p + 1) | g`
  (`InertPrimes.circle_law`). Every prime is a clock; twelve and twenty-four are the dimensions where every prime clock closes.
* **Next for the bundle at `i`.** It needs a symmetry to exist (expected dimension `−24 − ext¹`). The symmetry is the order-four
  clock that fixes its character, Fourier composed with the shift by two; the count to make is the deformation complex invariant
  under that clock (the closure of the clock's cycle, `¼ Σ_k Φᵏ`). Named here, not done.

The Pontryagin product is the algebraic triad: the addition cycle `{(a, b, a + b)}` in `A³`, which Fourier diagonalizes as
characters diagonalize composition (Mukai; Beauville).

## 8. What the recomposition dropped, and where it stands

| Mechanic | Already derived (owner) | In the recomposed build |
|---|---|---|
| Reading mass, gain, heat | `spectro.reading-mass` (`Transport/InformationSpectroscopy`), `receiver.two-receivers-meet-keep-heat` (`Foundation/Closure`) | walk with a rate; no contact |
| Receiver and receipt: both participants change | `Holarchy/Reception` (`JointLaw::interact`, retired Rust at `d5ed4adc1`) | absent |
| Annealing, split temperature, fast store into slow | `compression.anneal-split-temperature`, record of November 15 | halving at 255 |
| Egg population: Bayes as replicator, birth, dormancy, fixed share | `Compression/Landmark/Context/{Population,Birth,Dormancy}` | 24 drawn parts |
| Round-trip sum, matched reach, Doppler | `wave.round-trip-sum-doppler` (`Physics/Spacetime/Echo`), `wave.matched-friction-reach` | absent |
| Triad, its gauge, the carry circle | `contact.triad-manley-rowe-gauge`, `code.triad-character-of-composition`, engine `carry` (`HNN/TriadGauge`) | absent |
| Joints counted once | `HNN/NestedEvidence` | mean over 80 blocks |

**Grades.** Every Lean statement is proved-derived and formal-checked. The readings of them as the four mechanics are this
record's. Agent-inferred: the contact transmission `ρ_ij` as the share of news explained; equipartition as the split threshold of
§3; the decision period of §2 (a natural choice is each doubling of the fast crystal's mass). Classical inputs, cited and not
re-proved: the three-gap theorem; the nonlinear Pólya urn; deterministic annealing's split temperature; equipartition; the
Bogomolov inequality.
