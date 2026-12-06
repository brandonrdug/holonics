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

## 3c. Two crystals for an exponent's store (the lead's arms of the leak)

The lead's arms from nothing on the card (80 blocks of 24 streams, 512 ticks a section; held rows at lap 1250): leak `2⁻¹²` 1.5045,
`2⁻⁹` 1.4118, `2⁻⁶` 1.3818, against the running root square's 1.3756 (spread about 0.004). On one stream the order reverses
(51,746 bits at `2⁻¹²` against 52,409 at `2⁻⁹` and 63,277 at `2⁻⁶`; the root square 51,584). Its first reading (every
block starting the section from the shared mass, one walker taking one step a section) asked for a store with two roles, a law
every stream shares and the passages a block reads. Its own check then withdrew that reading: at a fixed structure (R's 40
standing contacts, founding off, 275 laps, runs agreeing to 0.0001) the collision at `2⁻¹²` reads 1.4063 against the root
square's 1.4052 and 1.4053, `2⁻⁹` 1.4239 and `2⁻⁶` 1.4262, the order of one stream; the reversal came from founding (a rerun
of the `2⁻¹²` arm from nothing read 1.5243 at lap 250 against 1.7342, with 58 parts founded by lap 50 against 40). The form
below stands for an exponent shared by blocks whose laws spread around one law, and its own instrument (the blocks' heat
against each other) says whether they do; the card's order is not evidence for it.

* **The two crystals.** The slow crystal is the shared law (mass `M_S`, place `θ_S`); the fast crystal is the block's own
  readings since the section began (mass `M_b`, charge `C_b`, barycentre `f_b = C_b/M_b`). The blocks' laws spread around the
  shared one by `1/A`.
* **What the face reads: their barycentre, not the switch's winner.** The block's two codes add to the barycentre's plus the
  heat of the meeting (`two_crystals_meet`), so the least code at the block is the barycentre of the slow law entered at its
  spread mass and the fast crystal. The slow law's own uncertainty adds in series: the block opens at
  `A_b = A M_S/(A + M_S)` (`opening_in_series`), and each reading takes §3a's step with the start's mass replaced by it:

      θ_b ← θ_b − g/(A_b + M_b + m),    M_b ← M_b + m,    C_b ← C_b + m y        (`block_step`)

  The winner would be right only if each block's law were either the shared one or unrelated to it. The blocks' heat against
  each other says which: a spread of excess shaped like the noise's is a spread, and the barycentre is its least code.
* **The spread is read among the blocks, at one time.** `H = Σ_b M_b (f_b − f̄)²` with `f̄` the blocks' mass-weighted mean:
  `H = (B − 1) + W'/A` in expectation, `W' = Σ M_b − Σ M_b²/Σ M_b`. Siblings in one section share the shared law's drift, so it
  does not enter. The spread is named only where its gain passes its naming cost, half a log of the degrees counted (§2's crossing
  of free energies); else `A` is without bound. One block names no spread. With readings correlated along streams, `H` is read in
  §3b's stream-group unit.
* **When the slow absorbs the fast.** At the section's end each fast crystal is an observation of the shared law with noise
  `1/M_b + 1/A`, so the slow crystal absorbs it with the reduced mass `ν_b = A M_b/(A + M_b)` (the collision of two crystals),
  below both (`absorbed_mass_below_both`) and short of `M_b` by `M_b²/(A + M_b)` (`absorbed_shortfall`). With no spread this is
  today's fusion; with a spread each block adds at most `A` a section, and the shared law cannot freeze into the average of 1,920
  streams.
* **The slow crystal's life.** It melts by §2's rule: when a fresh crystal's two-part code on the section's absorbed barycentre,
  `½ ln(1 + ν̄/G)` plus `j` bits, beats staying, `(κ/2)(f̄_ν − θ_S)²` with `κ = ν̄M_S/(ν̄ + M_S)`. Where the shared law also drifts,
  §3b's law read at the section's grain (`r` from the heat between consecutive absorbed barycentres; `(1 − λ_S)²/λ_S = 3r`, one
  where `r ≤ 0`) is its decay. **`LEAK_BITS` goes:** nothing leaks a tick; the fast crystal lives a section, the slow one until it
  melts or as its read drift says.
* **The opening mass.** A fresh exponent opens at its family's barycentre with mass `G = 1/σ_f²`, `σ_f²` the family's spread read
  the same way (its members' heat against each other at their own masses, less their noise). `G = 1` nat a unit squared is right
  only for a family spread by one unit; contact exponents with a p90 of 0.5 to 0.8 put `G` near 4 to 10, inside the 4 to 64 that
  read better on one stream.

Receipt [`crystals.py`](receipts/2026-12-06_two_crystals/crystals.py) (16 blocks of 24 streams, 512 ticks a section, the face's excess code ×10⁻⁴; leak `2⁻¹²`,
leak `2⁻⁶`, two crystals with the slow crystal's drift read):

| world | `2⁻¹²` | `2⁻⁶` | two crystals |
|---|---|---|---|
| one shared law | 0.462 | 1.904 | 0.165 |
| blocks spread by 0.3 | 841.8 | 236.5 | 6.74 |
| blocks spread by 0.01 (near the noise) | 1.415 | 2.193 | 0.771 |
| spread by 0.1, the shared law jumps by 1 halfway | 838.6 | 67.9 | 5.44 (one melt) |
| one block, shared law | 0.410 | 3.482 | 0.864 |
| one block whose law moves between sections | 3.071 | 3.791 | 2.908 |

One block is the one case the picked `2⁻¹²` wins: its drift is too small for 60 sections' heats to name, and that leak happens to
sit near the memory such a drift asks. Opening a fresh member (first 64 readings): `G = 1/σ_f²` is least at each spread (64.4
against 79.9 for `G = 64` at `σ_f = 0.1`; 412 against 471 for `G = 4` at 0.5; 684 against 723 for `G = 1` at 1).

**What it predicts.** Where the blocks' heat against each other names no spread, the form is today's fusion with the slow
crystal's life read instead of a leak picked; where it names one, each block follows its own streams inside the section while
keeping the shared law at mass `A_b`. Lean: `HNN/TwoCrystals`.

## 3d. The ruler named 550 ticks and the fixed structure prefers 2⁻¹²: lap noise common to every block

The lead ran §3b's ruler on the `2⁻¹²` arm: `r` 0.29 at lap 60 and 0.16 at lap 250 pooled over contacts (memories of 550 and 743
ticks, a leak near `2⁻⁹`), face rings 0.2 to 0.96 at lap 60; yet at the fixed structure `2⁻⁹` reads 0.018 worse than `2⁻¹²`.
Both of its explanations are one thing. The unit `H_w` is the heat among the 80 blocks inside a lap. Every block in a lap reads
against the same shared state (the same counts, the same exponents just fused), so a fluctuation of that state moves all
blocks' readings at once. The heat among blocks cannot see it; the heat between laps can, and the lag-one excess takes it for
drift.

**Read two lags.** For a walk under a common lap noise `J` (in the unit `H_w`), adjacent lap means differ by `qn(ℓ − 1/3)` at
lag `ℓ` in mean square, so the excess at lag `ℓ` is `V_ℓ = J + s(ℓ − 1/3)`: at lags one and eight (eight laps being the long
memory's span), `s = (V₈ − V₁)/7` is the drift and `J = V₁ − 2s/3` the common noise (`slope_and_intercept`). In the lap's whole
unit `1 + J`, `m̄q = 2s/((1 + J)n²)`; the memory then follows §3b's law. A common noise is not followed; a target that itself
jumps from lap to lap is, and only the face's code beside the reading tells those two apart. The fixed structure's order (the
long leak best) says the lead's intercept is noise.

Receipt [`lags.py`](receipts/2026-12-06_two_crystals/lags.py) (one exponent, 64 streams in 8 groups, 64 ticks a lap, 1,200 laps; tracking error):

| world | memory from lag one | memory from the slope | 64 / 512 / 4096 |
|---|---|---|---|
| walk only | 167 ticks, 1.36e−4 | 134 ticks, 1.34e−4 | 1.66e−4 / 2.44e−4 / 2.11e−3 |
| walk under a common lap noise | 28 ticks, 5.56e−4 | 208 ticks, 2.11e−4 | 3.11e−4 / 3.32e−4 / 2.32e−3 |
| common lap noise, no walk | 32 ticks, 4.64e−4 | 786 ticks, 2.69e−5 | 2.60e−4 / 3.96e−5 / 6.33e−6 |
| walk, target jumps each lap | 30 ticks, 4.24e−4 | 171 ticks, 4.62e−4 | 3.88e−4 / 6.69e−4 / 2.82e−3 |

**Read next on the card:** `V₁` and `V₈` on the fixed structure's `2⁻¹²` arm, pooled as before. An intercept near the lag-one
excess and a slope near zero say the long leak is right and could be longer; the slope names it.

## 3e. A trial's exponent in its one lap: the opening, and the cost founding must add back

Trials are stepped beside the machine for one lap and founded on what they save, so how fast a fresh exponent learns decides
which stand. The step for a light store needs nothing new: the collision step from an opening mass `G` is the posterior's place
at every mass. What decides founding is what the lap's saving carries. A trial pays to learn its exponents during the lap; a
standing part does not pay it again. For one exponent read `N` times, opened at its family's barycentre with mass `G`, the face's
expected cost of the exponent's error over the lap is

    R(G) = ½ ln(1 + N/G) − N/(2(G + N)) + σ_f² G N/(2(G + N))      (nats)

with `σ_f²` the family's spread. It is least exactly at `G = 1/σ_f²` (`trial_cost_stationary`), where the last two terms cancel
(`trial_cost_at_family_spread`):

    R = ½ ln(1 + N σ_f²)      per exponent, the half log of the readings in the family's own unit

**So:** a fresh exponent opens at its family's barycentre with mass `1/σ_f²` (§3c's last point, now derived from the lap's own
cost), and founding adds the learning cost back: found where `(S_lap + Σ_exponents ½ ln(1 + N_e σ_f²))/places` passes the upkeep
rate. A trial worth nothing then reads zero, not minus its learning; a slow-learning trial is no longer passed over for a lucky
fast one; and the founded set stops depending on the opening. (Superseded in part by §4b: on the card the learning is read out where the stores are
grown, by a mask or a placebo twin, not added back by a model; the opening at `1/σ_f²` stands.)

Receipt [`opening.py`](receipts/2026-12-06_two_crystals/opening.py) (20,000 trials, one exponent each, laps of 512 readings, family spread 0.3, upkeep 0.001
nats a place, a scatter of 0.05 nats on each place's saving; half the trials worth founding): read as measured, 11 to 17% are
founded and the founded are worth 1,615 to 2,321 nats a lap across `G` from 1 to 64; with the cost added back at `G = 1/σ_f²`
(11.1), 54% are founded, 66% of decisions are right and the founded are worth 3,192 (2,861 at `G = 1`, 3,158 at 4; at 64 the
heavy opening's misfit varies from trial to trial and adding its mean back mis-ranks: 1,625). The read learning cost matches
`R(G)` within 0.03 nats at every `G`.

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

## 4a. When a standing part rests (the lead's arena, built)

The arena is built as §4 states it, and its founding works: from nothing, three paired seeds, its held rows spread 0.013 at
lap 250 against the line's 0.054. Its standing parts' rest was the open piece. Rested by the old balance, begun afresh at
founding, they churned: about 116 founded and 84 rested, 0.018 worse at lap 750. Banking every lap's leave-one-out saving since
founding entrenched the first parts, whose early savings were large because the whole machine was poor then (two seeds 1.4207
and 1.4402).

* **A standing part is not a rival hypothesis.** It is a component the machine uses beside the others, so its state is the odds
  `L` (bits) that it should stand, not a share in the candidates' simplex. Each lap:

      L ← S − u + log₂((1 − α)2^L + α) − log₂(α2^L + 1 − α),    α = 2^(−j)

  `S` is its leave-one-out saving over the mixture without it, `u` its upkeep; the log terms are fixed share on its stand/rest
  switch, a two-state chain (`two_state_odds`). It rests where `L < 0`: founding's crossing run back on current evidence.
* **The switch caps what it carries.** For `0 < α < 1/2` the odds carried into a lap lie strictly between `α/(1 − α)` and
  `(1 − α)/α` (`switch_caps_odds`): at most about `j` bits of past evidence, whatever came before. The restarted balance carried
  none; the bank carried all.
* **The switch's price.** `j = log₂ K` where rest keeps the part's form dormant. Where rest releases its stores, reviving it pays
  §3e's relearning again, `Σ_e ½ log₂(1 + N_e σ_f²)`, and that is the hysteresis a crossing must pass.
* **Occam.** None beyond the upkeep if `S` is prequential (each place coded before its deposit, the part masked then): that code
  prices the learning, and the description was paid at founding. Read after the lap's updates instead, `S` is optimistic by
  `Σ_e ½ log₂(1 + n_e/M_e)` a lap.
* **Capacity and twins.** A candidate displaces the standing part of least `L` when its own odds pass that part's `L` plus its
  switch price. Leave-one-out underprices two parts that cover each other, so at most one part rests a lap and the rest read
  again.

Receipt [`rest.py`](receipts/2026-12-06_standing_parts/rest.py) (200 parts over 750 laps, each lap's evidence with a scatter of 300 bits, worths that change sign
at random laps, an opening bonus of 3,000 bits fading over 30 laps, 200 bits to relearn a released part; three seeds): net worth
of the standing parts less relearning, 24.5 Mbit for the restarted balance (right 0.707 of the time), 18.8 for the bank (0.591),
27.4 for the capped odds with no relearning price, 30.7 with it (0.815). Lean: `HNN/StandingParts`.

## 4b. Founding stalled under the arena: keep a trial's stores until its odds decide, and read its evidence where its sites are grown

Built with §4a's odds, the arena's first seed held 27 to 29 standing parts from lap 10 on, under a capacity of 40 (the line
fills 40 by lap 20): after lap 10 almost no candidate's odds crossed zero. A trial's whole-lap prequential saving carries the
learning of every count site it starts and every exponent it opens, and a trial not drawn again was taken off the card with
its sites emptied, so each draw paid that learning again and its evidence never amortized it.

* **Keep the stores until the odds decide.** A stepped trial stays on the card until it crosses to found or falls back to its
  entry; one that leaves goes dormant with its odds kept and its stores released.
* **The learning is not added back by a model.** This section first added each site's own Laplace increment
  `((K_s − 1)/2) log₂((N_s + n_s + K_s)/(N_s + K_s))` to a trial's evidence and to the standing parts' leave-one-out. On the
  card (the lead, three seeds from nothing, means at laps 250/500/750; line 1.5000/1.4196/1.3917, capped odds alone
  1.4581/1.4163/1.4039) it swamped the evidence: added at every deposit, seed 1 read 1.8371/1.8041/1.8014 with 153 founded
  and 114 rested; added in first fills only, 2.3818/2.3471 with 190 founded and 151 rested, about 16 bits a site over some
  70,000 fresh sites, 1.1 Mbit a lap against standing odds of 150 to 900 bits. Two premises failed.
  * The store halves at 256, so a site's count stays between 128 and 255 for good. Past its first fill its estimate never
    sharpens: its noise is a floor every standing part pays too, a rate and not a debt, and the increment credited it forever.
  * The face does not pay the site's own code. It reads the site through its exponent `θ_s` beside the other contacts, and to
    second order its excess over its mature self is

        (θ_s²/2) · v · Σ_x f(x)(1 − f(x))/p_s(x)      nats a place

    with `f` the face's own law at the place, `p_s` the site's law and `v` the count's inverse reach: `1/(W + K/8)` in the first
    fill (the face's prior is an eighth of a count a residue), and once halving begins `Σw²/(Σw)²` over the arrivals' halved
    weights, `(128/3 + m)/(128 + m)²` at `m` arrivals since the last halving, about 1/356 and not `1/W`. Where the other contacts
    make `f` confident, the cost shrinks.
* **No model is precise enough to add it back.** Receipt [`face.py`](receipts/2026-12-06_standing_parts/face.py) (2,000 sites
  of 16 residues, 1,024 deposits each, the lead's estimator and halving; θ at 0.2, 0.5, 0.8; diffuse places, and confident
  places of four kinds whose mean the site sees): in the first fill the law holds within half at `W ≥ 8` (2 to 51 percent) and
  overstates 2.4 to 2.9 times below; at the floor it holds within 14 percent at the reach and overstates 1.8 to 2.1 times at
  `1/W` (integer floor halving reads 1.2 to 1.6 times the law, from its rounding). A site's first 128 deposits cost the face 1.2
  to 1.8 bits at θ 0.2, 7 to 10 at 0.5 and 18 to 25 at 0.8, against the 23.8 the Laplace add-back credited; its next 768
  deposits cost 0.8 to 22 bits of floor against 41 credited. Summed over tens of thousands of fresh sites the transient is
  10⁵ bits or more a lap, while the odds it would move are a few hundred: a model would have to be right to a part in a
  thousand.
* **So the evidence is read where the sites are grown.**
  (a) A maturity mask: a trial's evidence counts only at places whose site has passed its first fill (`W ≥ 128`), and the same
  mask goes on the standing parts' leave-one-out. There a site's youth sits at the floor both pay, and it cancels. A trial whose
  contexts are rare gathers evidence slowly, which is right: its worth is small and slow to learn.
  (b) Where the mask leaves too little early, a placebo twin: the same trial structure on the source shifted by one lap pays
  the same youth on the same contexts and carries no signal, so the evidence is real less placebo, the learning cancelled
  whatever the face does with it, at the cost of a second trial slot.
  The one-time learning stays what a draw spends, the arena's exploration budget, which the Thompson draw by share prices; it is
  kept out of the odds. Until (a) is built the arena stays off, and the balance begun afresh is its stand-in.

Receipt [`learning.py`](receipts/2026-12-06_standing_parts/learning.py) reads a site's own learning, which the face does not pay
in full (a Laplace site, 16 residues, laps of 4,000 arrivals, 400 sites, no halving): laps 2 to 6 read 7.5, 4.4, 3.0, 2.4, 1.9
bits against the law's 7.5, 4.4, 3.1, 2.4, 2.0; the first lap 64.8 against 59.8.

## 4c. A part whose sites are rare by design: read it where it acts, and open each site at its parent

The mask, built (the lead, three seeds from nothing, held rows at lap 750: 1.4427, 1.4358, 1.4945 against the line's 1.3917),
thins the standing parts: seed 1 held 40, 40, 38, 30 at laps 20, 50, 200, 750, seed 2 held 34, 34, 28, 17. A deep contact (six
to eight sources) seldom has a site at 128 counts. It reads little masked evidence while it pays its full upkeep, so it rests,
and rest empties its stores. The line keeps those contacts, and they carry its held rows.

* **Evidence and upkeep are read over the same places, where the part acts.** A comparison is an agreement at one receiver
  over one partition; the mask read the evidence on a subset and the upkeep on the whole. Masking the upkeep as well would make
  a deep part free and freeze its odds. For a part whose sites are rare by design, youth is not a transient: it is the state the
  part stands in, so its cost belongs to the part's rate, standing or on trial. Receipt
  [`rare.py`](receipts/2026-12-06_standing_parts/rare.py) (20,000 child sites under 40 parents, children near their parent at a
  family spread of 20, drawn at Zipf rates by 20,000 places a lap, 120 laps, three seeds): the contact's saving keeps rising for
  the whole run, by 16 to 33 percent from lap 20 to laps 61 to 120, because rarer sites keep coming of age. There is no grown rate
  to mask to, and none to extrapolate to: a fit `S_∞ − D/k` on laps 2 to 16 reads the late laps 14 to 32 percent low (60 to 75
  percent for the uniform opening carrying the place alone).
* **So youth is made cheap, not priced away: a site opens at its parent.** A deep site's estimate is `(n + G q_P)/(W + G)`: the
  barycentre of its own frequency and its parent's law weighted by `W` and `G` (`parent_opening_is_barycentre`), the parent
  itself with no counts (`parent_opening_at_no_counts`), so a fresh site leaves the face where the parent leaves it when the two
  exponents sum to one (`fresh_site_leaves_the_face`). This is §3e's opening at the family's barycentre carried to counts, and
  §3c's two crystals at the family's scale: the parent's law is the slow crystal, the site's counts the fast one. In the receipt,
  against the lead's uniform opening `(8n + 1)/(8W + K)`:
  * with the deep term carrying the place alone (exponent 1): the uniform opening reads −7,418 to −8,037 bits in lap 1 and is
    still below zero at lap 5. Opened at the parent with the family's mass `G = 20` it reads +2,187 to +2,691 in lap 1; its debt
    over the first 20 laps falls from about 99,000 bits to 26,000 to 27,000; its late rate is 16 to 20 percent higher (5,140 to
    5,840 bits a lap against 4,273 to 5,025).
  * with the exponent at 0.6 beside the parent's 0.4: the exponent already pulls the site toward its parent, so the opening's
    mass falls. `G = 5` is best: +2,005 to +2,429 in lap 1 against −292 to −673, a debt of 23,000 to 24,000 against 42,000 to
    44,000, and a late rate 3 to 4 percent above the uniform opening; `G = 20` is 3 to 4 percent below it late and `G = 80` 23 to
    25 percent below. At a fixed exponent the face's best mass sits below the family's spread; §4e reads the mass from the counts instead.
* **A trial leaves when a candidate of higher share needs its slot, not at a level.** At the parent opening a worthwhile trial
  reads positive from its first lap, but at 0.43 to 0.47 of its later rate in lap 1 and 0.85 to 0.86 by lap 20, so an exit at a
  level drops it while it learns. The Thompson draw by share already prices the card's trial slots; that is the exit.
* **Upkeep counts live sites, and rest releases site by site.** An unvisited deep site reads its parent and needs no store (a
  step touches only what it reaches). A site whose own information over its expected arrivals, `r_s D(p̂_s ‖ q_P)` a lap, falls
  below its store's upkeep goes back to its parent at no loss, and the part keeps its form. Releasing a whole deep part pays its
  debt again: 26,000 to 27,000 bits over 20 laps at the parent opening, about 99,000 at the uniform one (this rule derived, not
  simulated).
* **The halving is not these sites' floor.** A rare site never reaches 256, so the halving, and §2's recrystallization that
  would replace it where sites fill, never acts on it. Its floor is the parent's law it opens at.

## 4d. The opening mass is read on the face, and a site is released by its own balance

The parent's opening joined the line (the lead, `G = 5`, `q_P` the parent site's own law; CPU and card bit for bit): at a fixed
structure, held rows at laps 250 and 500 read 1.3925 and 1.3708 against 1.4007 and 1.3720; from nothing, three paired seeds at
lap 750 read 1.3822, 1.3643, 1.3636 against 1.3962, 1.3798, 1.3990. The arena as §4c orders it read 1.3666, 1.4247, 1.3762
against the line with the parent's 1.3822, 1.3643, 1.3636 (spread 0.058 against 0.019), and stays off.

* **The mass's step.** With `u = ln G`, one per ring family, the site reads `l(x) = ln((n_x + G q_x)/(W + G))` and the face
  `θ_c l`. The term `1/(W + G)` is common to every residue and cancels in the face's normalizer, so at the drawn `y` the covector
  of the face's code is

      g = −θ_c (π_y − Σ_x face(x) π_x),    π_x = G q_x/(n_x + G q_x)

  the parent's share of residue `x`'s estimate, read at each place before its deposit. A site with no counts has `π = 1`
  everywhere and moves nothing; a grown one moves little. `u` takes the face's own collision step, `M ← λM + g²`, `u ← u − g/M`.
  Receipt [`opening_mass.py`](receipts/2026-12-06_standing_parts/opening_mass.py) (rare.py's world, 60 laps, `λ = 1 − 2⁻¹²`, `M`
  opened at 1): from `G` = 1, 5 and 40 the descent joins one path within the first lap, at exponent 0.6 to 6.4, 5.7, 5.2, 4.9 at
  laps 1, 5, 20, 60 (the sweep's best fixed mass is 5) and at exponent 1 to 19.5, 17.6, 18.2, 18.3 (best 20); its saving at laps
  41 to 60 is 4,994 and 5,616 bits a lap against the best fixed mass's 4,993 and 5,610.
  On the card, among contacts that share the place, the descent fell on every ring and lost the opening's gain (§4e).
* **The mass and the exponent pull the same way.** Both draw the site toward its parent, so stepped each on its own mass they
  can trade against each other. Where they do, the pair takes one collision step with a 2 × 2 mass, `M ← λM + g gᵀ`,
  `Δ = −M⁻¹ g` (not simulated).
* **Site-by-site release** is §4a's capped odds at a site's scale: a site keeps a leaky balance of what its counts save on the
  face against reading its parent (`l = ln q_P` at that place), less its store's upkeep, and goes back to its parent when the
  balance falls below zero. At exponent 1 the balance's rate is `r_s D(p̂_s ‖ q_P)` a lap.
  (§4g: no upkeep per idle lap in a table of fixed size; release past −4 bits, and the slot is decided at contention.)

## 4e. The opening mass is the family's spread, read from its counts

The descent of §4d, built (the lead; `ln G` per ring, the covector over the standing parent-opened sites with each site's
coefficient its exponent less its children's under `by_gain`), fell on every ring: `G` 3.67, 2.08, 0.37 at lap 50 and 1.91, 0.73,
0.08 at lap 500 on rings 5, 7, 9, and held rows read 1.3991 and 1.3759 at laps 250 and 500 against the opening at five's 1.3925
and 1.3708. With each site's exponent alone in place of that coefficient it fell to 0.41, 0.025, 0.000 by lap 50.

* **Young and grown sites want different masses at a fixed exponent, and the descent still finds the held best.** Receipt
  [`burst.py`](receipts/2026-12-06_standing_parts/burst.py) (rare.py's family read in documents of 2,000 places, each child's law
  drawn afresh in each document around its corpus law, spread `β`; one pass reads every mass of a grid, since the counts do not
  depend on it; exponent 0.6): sites under 32 counts read best at `G = 10`, sites at 128 or more best at the grid's floor 0.5, all
  places and 30 fresh documents read with no deposit both best at 5, at `β` = ∞, 30 and 10. The descent over every place ends at
  4.81, 4.70, 4.44; read only on a tenth of the documents, read with no deposit, at 4.81, 4.69, 4.35. A young-only read would take
  10 and lose overall; a mass that falls with the count would redo what `G/(W + G)` already does.
* **The split is the exponent's.** One exponent pulls a site toward its parent at every age, so at grown sites it flattens what
  their counts know and they ask the mass to sharpen them back. Freed, the split goes. Receipt
  [`spread.py`](receipts/2026-12-06_standing_parts/spread.py) (rare.py's world, 40 laps, two seeds; the face `ln q_P + θ(l − ln q_P)`
  with `θ` on the collision step): with the mass stepped beside it, `θ` goes to 1.03 and `G` to 18.3 and 19.9; with `G` fixed at 5,
  `θ` climbs only to 0.84 and the late laps read 5,216 and 4,957 bits a lap against 5,455 and 5,210.
* **So the mass is read where no exponent enters: the family's own counts.** Under a spread `G` a site's dispersion about its
  parent's law, `X_s = Σ_x (p̂_s(x) − q(x))²/q(x)`, has `E[X_s]/(K − 1) = (1 + v_s G)/(1 + G)` with `v_s = Σw²/(Σw)²` its inverse
  reach (`1/W` before any halving; `Σw²` kept as a second count, one a deposit, a quarter at a halving). Pooled over the family's
  `n` sites with `A = Σ X_s/(K − 1)` and `V = Σ v_s`, `A(1 + G) = n + G V`, so

      G = (n − A)/(A − V)                                                (`family_spread_from_dispersion`)

  read at each lap's end over sites of 16 counts or more, with no step and no mass. In the receipt it reads 20.2 and 23.0 (true
  20; sites under 16 counts pull it to 13 and 18, their few-count terms at small `q` being heavy), and with it `θ` goes to 1.05 and
  1.06 and the late laps read 5,456 and 5,209, level with the pair stepped together.
* **On the card** the exponents stay between 0.2 and 0.8 because contacts share each place. The falling mass is then the mass
  undoing that sharing at grown sites, which it cannot do. Two reads decide it there: the diet's news with deposits for the
  learned mass against five (if the learned mass wins there and loses on the held rows, the diet and the held rows want different
  masses, and the counts' read settles between them), and the counts' mass against five at one structure. Whether the counts'
  mass beats five rests on the exponents rising to meet it, which no receipt here reads with contacts that share a place.
* **Read on the card** (the lead; the counts' read per ring as each site passes 16 and 64 counts, before any halving, so
  `v = 1/W`): `G` on rings 5, 7, 9 reads 8.37, 7.43, 71.1 at lap 50, 5.26, 5.90, 21.6 at lap 250 and 4.14, 4.10, 19.6 at lap 500;
  held rows 1.3960 and 1.3726 at laps 250 and 500 against five's 1.3925 and 1.3708. The diet's news with deposits, laps 251 to 500:
  the counts' mass 1.0276, five 1.0276, the descent's 1.0228, the line without the opening 1.0354. The descent wins the diet by
  0.005 and loses the held rows by 0.005: the two reads want different masses, and five stays.
* **Why the two reads differ.** The halving makes every grown site a recency estimate, its last few hundred arrivals weighted by
  halves. Read with deposits, those counts hold the current document's own earlier places, and trusting them pays; read with no
  deposit on fresh documents, they hold other documents, and drawing them toward the parent's longer law pays. burst.py did not
  show it because its documents touch each deep site only a few times, where text repeats its own contexts. One mass cannot serve
  both; each site needs §2's two crystals: the halved counts as the fast one, what each halving drops gathered into a slow one
  opened at the parent with the counts' mass, the fast one opened at the slow one with its own mass read on the diet. The held rows
  then read the slow crystal and the diet both (derived, not simulated; one more count row on sites past their first halving).

## 4f. A site's balance in a byte, and both crystals in today's count words

Site-by-site release needs a balance at every site, and the card's stores leave no word for it (the lead: 4, 5 and 6 words a
slot on rings 5, 7, 9, a head then counts two to a word at 16 bits, about 8 GB, 1.1 GB free in a live run). The counts never pass
255, so they pack four to a word at 8 bits.

* **Packing loses nothing if no add is dropped.** An add refused at a count of 255 lands after the halving, never in place of it:
  the refused add is always the dominant residue of a nearly fixed site, and dropping it would bias each site where it knows most.
  At 255 halving first gives `(255 >> 1) + 1 = 128 = (255 + 1) >> 1`, so the packed store reads as today's bit for bit.
  (On the card it does, but costs a lap 244 ms against 137: an 8-bit count cannot take a plain atomic add, and the exchange
  retries under 1,920 warps. Set aside; §4g.)
* **The balance is a byte.** It is §4a's capped odds at the site's scale, which the switch holds within about `±j` bits: a signed
  byte at an eighth of a bit spans `±16`. Each place's saving is added with stochastic rounding keyed on the place's hash, which is
  unbiased and draws alike on the CPU and the card.
* **The switch is applied at a touch.** The switch of rate `β` then of rate `α` is the switch of rate `α + β − 2αβ`
  (`switch_composes`), whose contraction `1 − 2γ` is the product of theirs (`switch_contraction_multiplies`). So a site untouched for
  `n` laps takes one switch of rate `(1 − (1 − 2α)ⁿ)/2` and `n` laps of upkeep at its next touch, and needs only a lap stamp
  (a byte, read modulo 256: by then the odds have mostly returned toward even).
* **Both crystals fit.** At 8 bits a slot holds the fast counts (today's), the slow crystal of §4e (`K` mantissa bytes and one
  shared scale byte; it takes what each halving drops, `c − (c >> 1)` a residue, at its scale, and when a mantissa would pass 255
  the scale rises by one and every mantissa halves) and the balance: 12, 16 and 20 bytes on rings 5, 7, 9, which are today's 3, 4
  and 5 count words. Every arrival is then kept between the two crystals, and the scale carries the slow crystal's `W` that
  `G/(W + G)` reads. The stamp goes in the head's spare bits. The floor in the halving loses the odd halves (face.py's integer
  halving read 1.2 to 1.6 times the floor's law); stochastic rounding there, keyed alike, removes the bias, and with the slow
  crystal the dropped halves are kept anyway.

## 4g. Site-by-site release as built: the balance in the free half word, no idle upkeep, and the slow row's width

The counts at 8 bits read bit for bit on the card (16885, 16547, 17284, 16846 bits on the check's four paths; held rows at one
structure within the card's own repeat spread of 0.0016), but a lap cost 244 ms against 137: an 8-bit count under a plain atomic
add carries into its neighbour at 255, so every deposit became an exchange, retried by the 1,920 warps that write the shallow
contacts' few sites. Today's 16-bit layout already leaves the high half of the last count word free on every ring (5, 7, 9, and
level 1's 11 and 13, are odd), and the balance byte and the lap stamp byte live there with no change to the counts (the lead).

* **The slow row needs wide mantissas or none.** Under stochastic rounding at a high scale each dropped half lands as a draw at rate
  `2^(−e)`, so the mantissas are a thinned sample of the arrivals and the slow row holds about as much as their total. Receipt
  [`slow.py`](receipts/2026-12-06_standing_parts/slow.py) (`K` 9, 300 sites, 100,000 arrivals each; the reach a crystal's error is
  worth, `(K − 1)/(2 KL)`): today's halved counts reach 298 on a peaked law and 333 on a flat one; slow mantissas of 5 bits reach
  60 and 173, of 6 bits 118 and 353, of 8 bits 519 and 1,686, of 10 bits 2,325 and 10,947, of 12 bits 10,883 and 58,386. Five bits
  read noisier than the store they would stand beside; ten make the slow row worth its words. Before paying them, the form that
  costs none: two masses a ring, the descent's for reads with deposits and the counts' (or five) for reads with none, since §4e's
  split was measured between exactly those two reads.
* **A site pays no upkeep per idle lap.** A parent-opened site saves nearly nothing against its parent while young, so idle upkeep
  would release almost every rare site before its saving shows: §4c's starvation at the site's scale. In a table of fixed size a
  site's upkeep is the slot it denies another, paid at contention. The balance is the site's saving against its parent at each
  touch, after the switch over its idle laps (`α = 2⁻⁸`, its cap near 8 bits, matching the stamp's 256 laps; a fresh site at zero).
* **Release past a margin; the slot by contention.** A site goes back to its parent on its own only when its balance passes
  `−h`, `h = 4` bits (half the cap; agent-inferred): a young site hovering at its parent would cross zero on noise and lose its
  counts each time. Where two sites contend for a slot the higher balance after its idle switch holds it, a claimant counting zero,
  and a tie goes to the more recently stamped, so a young active site keeps its slot and one gone quiet yields.
  (Superseded by §4h: on the card this release is inert and this contention rule costs 0.03 to 0.06; the slot goes by count
  mass, read through the idle fade.)
* **A part still rests whole by its own odds**, since its upkeep is the reading it costs at every place it touches, which the sites'
  balances do not price; a part with no live sites saves nothing and rests as the limiting case. Rest no longer empties its sites:
  they stay with their odds fading toward even, give up their slots at contention, and a part revived within the stamp's range
  finds them where it left them, so §4a's relearning price falls to what contention took.

## 4h. A site's worth is what its counts hold for every reader, so the slot goes by count mass

Built and read at one fixed structure (the lead; R's 40 contacts, the parent's opening, founding off, 500 laps; the line's repeats
spread 0.0017 and 0.0016 at laps 250 and 500). The balance of §4g, kept in the free half word, took a plain reduction a touch at a
half-bit grain and a sweep at each lap's end through the switch (244 ms a lap against 155; the exact form, a switch at each touch,
cost 439). About 100 million touches a lap saved 0.006 to 0.007 bits each against reading the parent; at a lap's end 2,600 to 6,000
of 402 million balanced sites stood past −4 bits, and every slot held a balanced site by lap 250. Held rows at laps 250 and 500:
the balance read alone 1.3941/1.3730 and 1.3934/1.3713; release past −4 with today's displacement by least charge 1.3948/1.3730, no
change; release with §4g's contention rule 1.4265/1.4033 (carry rounded to nearest) and 1.4475/1.4339 (carry rounded by a draw),
with 0.33 to 2.0 million claims denied a lap.

* **Why the balance loses.** It prices only a site's own term against its parent. Under the parent's opening a site's counts are
  also every child's opening, so its worth is what its counts hold for every reader: itself and each child that opens at it. A
  site that agrees with its parent saves nothing on its own term and is still what its children stand on; the balance handed its
  slot to a one-arrival claimant. Count mass is the honest proxy for that worth, and the line's least-charge displacement already
  reads it (the lead's reading, taken).
* **So contention stays with count mass, read through the idle fade.** A site's claim at contention is
  `W (1 − 2α)ⁿ`, `α = 2⁻⁸`, `n` the laps since its stamp: the switch's own contraction (§4f), so a site touched this lap claims
  its whole charge, today's rule exactly, and one left untouched (a rested part's) keeps its slot against light claimants for
  about a hundred laps, its claim halving by about 90 and reaching `e⁻²` by 256. The balance and its release are dropped (inert,
  and about 60 ms of face reads a lap); the stamp stays, written by a plain byte store, since every writer in a lap writes the
  same value. A rested part keeps its sites under this rule.
* **Two masses at read time fail; a second read form must learn.** The descent's mass where a read deposits and five where it
  does not (the lead, one structure, 500 laps): held rows 1.4170/1.3799 at laps 250 and 500 against five's 1.3934/1.3702 and the
  descent's alone 1.3988/1.3760; the diet 1.0230 against 1.0224 and 1.0267. The exponents learned beside masses near 2, 0.7 and
  0.08 do not hold when the mass jumps to five. A slow crystal read alone at held time would fail the same way, its form being one
  the exponents never learned on. What closes the split is a no-deposit read with its own mass and exponents, stepped only on a
  slice of sections read with no deposit (one in sixteen; burst.py's slice found the held best): a few hundred values and about
  6 percent of the diet's deposits, no store memory. The slow row comes after it, read through that learned form, if it falls short.

## 4i. The face's scale moves on its logarithm, by a ratio whose logarithm is odd

The face reads `z = F Σ_c w_c ℓ_c` on each ring by reach, `F` the ring's shared scale and `w` each contact's own exponent (signed,
since under `by_gain` a parent's coefficient is its exponent less its children's). The face is unchanged under `(F, w) → (−F, −w)`
and under `(F, w) → (aF, w/a)`. On the card (the lead) a step carried the pair across zero: ring 0's face read negative at every
reach, and while `F` passed zero the ring's face was flat (one run's held rows read 7.52 bits an octet at lap 500, near uniform;
lap-250 spikes of 1.55 to 1.72 against about 1.46 in runs without the still read; three of five runs of the line ended negative).

* **A scale's coordinate is its logarithm.** `F = e^φ`, `φ` stepped on the covector `g_φ = F g_F`, which no move can carry to
  zero; the sign is the contacts' alone. Near small `F` the move slows by `F`, so the overshoot that crossed is gone.
* **The move is the Cayley ratio** `F ← F (2 + x)/(2 − x)`, `x` the step in `φ`: positive for `|x| < 2`
  (`cayley_ratio_pos`), undone exactly by the opposite move (`cayley_step_reverses`), rational, and second order in `e^x`. Its
  logarithm is odd in `x` (`cayley_log_odd`), so moves without bias leave `ln F` without drift; the linear form
  `F ← F(1 + x)` drifts by `ln(1 + x) = x − x²/2 + …`, and on the card, with a block's 24 warps adding moves read from one `F`,
  it collapsed `F` past reach 6 to 0.03 to 0.06 against the line's 0.3 to 0.45. Each warp's move is one place's step, applied
  by a compare-and-swap so the 24 places in flight compose as products, as the CPU's places do in sequence.
* **The gauge is fixed each section.** A move on `ln F` is scale-free and a root-square move on `w` is not, so the pair slid
  along `(aF, w/a)`: `F` past reach 3 fell to 0.005 to 0.1 while `w` rose to its bound of 16. At each section's close each ring's
  standing `w` are divided by their mean `|w|` and every reach's `F` multiplied by it, the face unchanged; each `w`'s running
  square takes the factor squared (its covector scales with `F`), `F`'s none (`g_φ` is invariant).
* **Read** (the lead; one batch, three seeds from nothing, 750 laps): held rows 1.3875, 1.3820, 1.3887 (spread 0.0067) against
  the line's 1.3859, 1.4254, 1.3842 (spread 0.041); at the fixed structure 1.3869/1.3629, level with the line. No run ended with
  a negative face. Founding's span across seeds closed sixfold: the crossings, landing in founding's window, were much of it. The
  fill-scaled upkeep, under the line in every seed on the old face, did not hold on top (1.3944, 1.4145, 1.3656), nor add deep
  contacts early; its earlier gain was likely founding against faces broken by crossings. The face on its logarithm joins the line.
  **Superseded in part (§4j):** six seeds, and three runs of one seed, each span 0.0152 by deviation; the 0.0067 was luck.

## 4j. Runs from nothing repeat only if the lap is the medium's one propagation time

**Read** (the lead; one binary, runs interleaved, held rows at lap 750, the line with the still read, the parent opening and the
face on its logarithm): seeds 1 to 6 read 1.3863, 1.4040, 1.3704, 1.3910, 1.3678, 1.3665 (deviation 0.0152); seed 1 twice more
read 1.3700 and 1.4004, and its three runs deviate by 0.0152 as well. One seed's runs vary as much as the seeds do: the span from
nothing is the card's interleavings, amplified by founding, and §4i's 0.0067 was luck. The difference of two runs deviates by
about 0.021, so six pairs resolve about 0.018 at two deviations and twelve about 0.012. The fill-scaled upkeep, paired over six
seeds, moved the mean by +0.001 and stays off. No run of the fourteen ended with a negative face.

* **Where order enters** (`level.cu` as merged). Counts are added by integer adds, the same in any order. Order enters where a
  step between the adds is not a sum: a site halves when one count reaches `FILL`, between deposits; a new site takes the slot of
  least charge in its window against whoever came first; a block's 24 warps step shared exponents with a last-writer running
  square, a last-writer place after the collision, and a compare-and-swap Cayley step; and every read sees other streams'
  deposits at the moment it happens. A site read alone has the same total code in every order of its arrivals (the
  Dirichlet-multinomial code depends on the counts only), so the scatter grows through the nonlinear steps: the face's mixture
  and step, halving, slot contention.
* **The schedule.** Each warp reads the settled store plus its own deposits of the lap, kept in a hash of its own; its own reads
  carry its row's recency, where copying lives. At the lap's end the deltas merge by integer adds (`merge_is_order_free`) and
  each touched site then halves whole until every count is under `FILL`. Halving between deposits is a release between the
  terms, and then the order moves the state: from `(254, 0)`, a deposit on the first symbol then the second gives `(127, 1)`, the
  other order `(127, 0)` (`halving_between_deposits_is_ordered`). Sites founded in the lap take their slots at the merge in a
  fixed order, key then stream; two streams founding one key make one site. The block's face steps once per place on the
  integer sums of its warps' `g` and `g²`, between two barriers. Sizes (agent-inferred, from the card's opening line: 1920
  streams, 512 places, 25 contacts): about 25M deposits a lap; a second copy of the count words, about 6 GB at rooms `2^27`,
  does not fit in the 1.2 GB free, while a hash of 16K entries a warp is about 250 MB.
* **What the stale read costs.** `S` streams that deposit `n/S` arrivals each on a site of mass `W + G`, each reading only its
  own, pay each its own learning: `(K − 1)/2 [S log₂(1 + x/S) − log₂(1 + x)]`, `x = n/(W + G)`, never negative since
  `(1 + x/S)^S ≥ 1 + x` (`stale_read_never_cheaper`); for small `x` it is `(K − 1)x²(1 − 1/S)/(4 ln 2)`, so a lap cut into `g`
  launches with a merge between costs a grown site `1/g` as much. Measured exactly (receipt `delay.py`, sites opened at their
  parent at `G = 5`; the formula overstates fresh sites by about a third), at `K = 7`: a grown site (`W = 2000`, 24 streams of 4)
  0.003 bits a lap; `W = 500`, 200 streams of 2, about 0.6 to 0.9; `W = 40`, about 20 to 24; a fresh site, 200 streams of 2, 190
  bits, 24 of 4, 34, 4 of 6, 4. The price lands on fresh sites that many streams touch in one lap: a trial's first lap, and the
  laps where the terrain switches. A trial's first-lap evidence reads low by it. It is measured (one lap from a saved state both
  ways, saving by contact, trials apart), never added back to the trial's odds (§4b's lesson).
* **No law reads another stream within a lap.** Every place is still predicted before it is seen; founding judges at the lap's
  end; the face across blocks already merges only there. The schedule gives the medium one propagation time, the lap, the same
  for every stream, in place of the interleavings' random delays, and it makes each founding verdict readable at small sizes.
  The atlas already holds the law it builds: a job reads the state at a named crossing and joins at a later one, the same at
  every relative speed (`holarchy.crossing-join-schedule-free`); adds need no barrier, and only a release that decides on the
  whole waits for one (`holarchy.coordination-free-monotone`): here the halving, the slot contest and the face's step.
* **Not built now** (the lead, its record §58): two runs of one seed already differ at lap 1 in a fifth of the stores' live words,
  in 25 contacts' exponents and in the face. The build is a day's, and it costs cross-stream recency and a trial's first-lap
  evidence; founding verdicts are judged in batches of twelve instead, and the schedule comes back if founding needs resolution
  under 0.012. A diff slot by slot counts a site placed in another slot of its window as a difference; a diff by contact and key
  separates the stores' content from their placement (agent-inferred).

## 4k. Twins share their credit: a place's reading tips by the two-point Shapley share

**Read** (the lead; the four particle contacts standing by command from lap 1, X, against the line, L; six paired seeds, one
batch): held rows at laps 250, 500, 750 read X 1.4143, 1.3801, 1.3663 against L 1.4615, 1.4031, 1.3789 (X under in six, five,
three seeds). At lap 750 X stands 14, 4, 2, 16, 4, 7 long octet products (contacts reading both units 2 and 3 behind) against L's
30, 26, 32, 27, 29, 31, and founds 7 to 20 contacts that extend the particles, most in laps 2 to 4; within X, held code follows the
long products (16 and 14 read 1.3402 and 1.3595, 2 reads 1.3925). The guess sent before the read (under by 0.005 to 0.01, long
products fewer) held. At the fixed structure the particles and the long products both stand by command and read 0.019 under; from
nothing, a long product's trial is priced by its saving beside the particles that already stand, which cover part of its places,
so the twins' credit goes to whoever stood first.

* **One credit for every part.** A trial's saving beside the standing mixture is its leave-one-out in the set that holds it, so a
  trial and a standing part take their evidence from the same rule. Upkeep, odds and the switch are unchanged.
* **The group at a place is its reading tips:** the parts, standing or trial, whose sites hold the place and none of whose
  descendants (by the `by_gain` references) hold it. A trial descends from what it extends and takes its parent's place among the
  tips; ancestors stay out, since along a chain each leave-one-out is already its increment (`HNN/NestedEvidence`); siblings are
  tips and share. A tip is removed as leave-one-out removes it, falling back to its nearest holding ancestor, and the group's
  saving `J` is the code with every tip removed less the code with all.
* **The share.** The game is `v(A)`, the saving of the tips in `A` restored over all removed; the fair share is Shapley's.
  Leave-one-out plus equal shares of the surplus, `ℓ_c + (J − Σℓ)/m` (the rule first sent), adds one amount to every tip of the
  group, so it lifts the group above upkeep without changing which twin ranks lowest (`equal_shares_keep_the_order`). The
  two-point form `(a_c + ℓ_c)/2 + (J − Σ_d (a_d + ℓ_d)/2)/m`, `a_c` the tip's saving alone, is Shapley's share exactly for two tips
  (`two_point_is_shapley_at_two`) and for three (`two_point_is_shapley_at_three`), at one more read a tip, each `O(K)` from the
  per-contact terms leave-one-out already holds. On simulated log-linear faces with twin tips (receipt `credit.py`, all subsets,
  `K` = 5, 7, 9), per place: two-point within 0.03 to 0.05 bits of Shapley at eight tips, equal shares 0.04 to 0.11 at three to
  eight, leave-one-out 0.20 to 0.39; summed over 300 places, a configuration's least-credit tip is Shapley's in 60 to 100% of
  configurations under the two-point form and 40 to 90% under the other two. A first form with a multiplicative rescale and a
  floor at `J ≤ 0` was worse than equal shares; a place's `J` is often negative, and the residual is shared additively.
* **Judged first by structure:** standing long products at lap 750 under group credit against X's 2 to 16 and L's 26 to 32, a
  count far outside the scatter; the held rows need twelve pairs. Group credit changes the line's founding among its own octet
  twins too, so the line with it is an arm of its own.

**Scored** (the lead's record §61). The line with group credit stands 33, 29, 30 long products at lap 750 against the line's
27, 24, 29, and joins the line. The particles with group credit stand 9 (guess: at least 20): a miss. Group credit prices twins
fairly among parts that enter by founding; it does not seat a long product beside parts that stand by command from lap 1.

## 4l. A write keeps a part with the volume of its cell, so bits are summed over closed parts and never averaged over places

(Lean, `HNN/WriteKeepsAFace`; receipt `receipts/2026-12-06_write_keeps_a_face/write_closure.py`.)

**The law.** Her writer releases each place from her face. Laid on the torus of the release's phases, the writes that follow a
given part are a cell, and the cell's volume is the product of the face's masses on the part's units: `2^(−B)`, `B` the bits she
pays over the whole part on the true row (`write_keeps_part`). The cells of the alternatives tile the torus. Two sums of bits are
therefore lawful and no third:
- **along a part**, bits add (the chain rule; the part's action), and the keeping multiplies;
- **across alternatives**, volumes add: a face that several parts share (a row's length, a wave's period, an answer's value) has
  the volume `Σ 2^(−B)` over the parts in it, and a panel's expected whole count is `Σ_parts 2^(−B_part)`.

A mean of bits over places is the logarithm of no cell. Over a panel it understates the whole count
(`whole_count_at_least_mean`, Jensen), and the two move apart: on 176 parts whose bits spread from 0.3 to 14 (receipt, part 2;
set by hand), the mean is 8.23 bits, `176 · 2^(−mean)` is 0.59, and the whole count is 7.97; lowering only the parts over 8 bits
by 3 moves the mean to 6.63 and the whole count to 8.51.

**Held.** A part is kept in most writes exactly when its bits sum to under one (`kept_in_most_writes_iff`), which is the reading
of a lock on the writes: a row that still mixes pays a little at every place, and `n` places at `b` bits with `n b ≥ 1` are kept
in at most half (`thin_bits_lose_a_long_part`). A face that leaks `ε` a place holds no part much longer than `1/ε`, however sure
each place reads. On the lead's figures (its record §60, `PARTS_750.txt`) the images' flat places, 2,579 of 4,096, hold 186 to
382 bits across fourteen runs, 0.07 to 0.15 bits a place: 28 flat places are 2.0 to 4.1 bits, written whole in 6 to 25% of
writes. Her written rows ran 28 in 4 of 12 (its §61).

**Her writer's clocks** (`Clocks`, `TURNS`). Each ring's clock is a rotation, so its successive phases are tied: eleven steps
of ring 5's clock, three of ring 7's and twenty of ring 9's come back within 0.011, 0.013 and 0.006 of a whole turn. Where the true digit moves from place to place the release
keeps what a draw keeps (receipt, part 4: 0.600, 0.361, 0.221, 0.048 against 0.602, 0.362, 0.218, 0.047). Where it stands
still (an image's flat places, a wave's held samples), one clock's misses come at three spacings (Steinhaus): 11, 61, 72 places
on ring 5's clock, 3, 70, 73 on ring 7's, 20, 71, 91 on ring 9's, at a miss mass of 1/32; a miss is followed by another 3, 11 or
20 places on in most cases, and no stretch of 96 still places is kept in any stream where a draw keeps 5%. Her written image rows
and sound cycles carry this beside her face; the true rows' bits do not.

**The read to take** (sent to the lead): by kind, for each closed part of the panel, its bits `B` on the true row and the one
place that holds most of them; the count under one bit; `Σ 2^(−B)` beside the count she writes whole (the two agree where the
writer is faithful, and their gap on still kinds beside moving kinds is the clocks'); and for a face the data fixes (a row ends
at 28), the bits of that face alone, `Σ −log₂` of her mass on the true unit's class. Arms are told apart by the parts that cross
one bit, named.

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
