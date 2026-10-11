# The tick is a wave digital network of Holon words, and not the midpoint of its Holarchy

Refs #73 #63 #62. October 11. L5b of
[the library endgame](2026-10-11_THE_LIBRARY_ENDGAME_ONE_CATEGORY_OF_HOLONS_ONE_MOTION_AND_NOTHING_FROZEN.md)
(§3b "The morphodynamic circuit is a wave digital filter", §5 C1, §6 L5): the claim that **the HNN tick is the
exact midpoint advance of the field's Holarchy in which each contact's one-tick delay is a unit element**,
which was to be "tested as an exact equality, not assumed". Grades follow
[the epistemic grades](../../docs/canon/EPISTEMIC_GRADES.md). Source at the branch
`claude/wave-digital-20261011` from `5d4062e8b`. Every reading is exact, and the numbers below are pinned in
`hnn::tests::wave_digital`.

## 1. Result

[counterexample; implemented-exact] **The claim as written is false.** The tick is not the midpoint advance of
`Field::holarchy`. At no admittance of the two-ring family is it (§3.5), no onto linear chart relates the two (§3.3),
and on every field of plain rings with a contact its map on the waves is not a Cayley transform at all (§2.4). Four
independent exact readings refute it: the support, the spectrum, the exact defect and the phase advance (§3).

[proved-derived; implemented-exact] **The classical theorem holds in the half where its hypothesis is true.**
Fettweis's trapezoidal statement is exact for the ring's node, where the arrivals enter as exogenous efforts
(§2.2), and the tick is the *ordered composition* of the Holons' own midpoint words (§2.3). The contact's
one-tick link is a unit element, which is exact transport and not a discretization (§2.4). The tick is that
composition, a scheme of its own: it conserves the wave power `P`, not the Holarchy's energy, and its
oscillation is slower than the midpoint's by an exact positive amount at every admittance.

[agent-inferred] **What this changes in the endgame record.** C1 for the HNN is the composition law of §2.3, a
declared scheme, and not equality with `ReferenceHolon`. §1 ("The HNN tick realizes it [the exact implicit
midpoint] locally"), §3b's last two sentences and §6 L5b's acceptance state the refuted equality and must be
read as §4 of this record states them. The loaded ring (G2) needs the node law of a resonator-bearing ring (§5), not the join.

## 2. What holds, exactly

### 2.1 The junction is the scattering chart of the Kirchhoff node

[proved-derived; implemented-exact] The ring's junction is the parallel adaptor. On one coordinate, port `p`
(the storage port first, then each incident contact end) has conductance `G_p`, meets the node as the wave
`a_p` and leaves it as `o_p`. Its bond is

```text
e_p = (a_p + o_p)/2,   f_p = G_p (a_p − o_p)/2          (the Thevenin source of electromotive force a_p behind G_p)
```

and the bond lies in the Kirchhoff structure of one node (`DiracStructure::kirchhoff` of the column of ones:
common effort, `Σ_p f_p = 0`) exactly when `o = 2v − a`, `v = Σ G_p a_p / Σ G_p`. The unit waves give `ports`
independent bonds, so the scattering's image is the whole node (Potter's correspondence of a Dirac structure
with its scattering involution), and `⟨f, e⟩ = 0` is the `W`-isometry. Owners: `hnn::propagation::{kirchhoff_node,
node_bond, JunctionLaw::scatter}`; test `the_junction_is_the_scattering_chart_of_the_kirchhoff_node` (a
three-ring chain, ring 1 with three ports of conductance `2`; a perturbed outgoing wave leaves the node).

### 2.2 The node's anchors are the midpoint words of the node Holon (the trapezoidal half)

[proved-derived; implemented-exact] **The reference circuit of the ring.** The stub is a capacitor of mass
`C_r = hY_r/2` per coordinate (its trapezoidal companion resistance is the port resistance `1/Y_r`, a part of
the ring), the node's state is its potential, the anchor `v_r`, and each incident contact end is a Thevenin
port: the arriving wave `a_(r←a)` is the electromotive force behind the conductance `G_a`. That Holon is
`JunctionLaw` (`PortHolon::medium` with `Ω = 0`, `R = (Σ G_a) 1`, `B = [G_a 1]`, descriptor mass `C_r`):

```text
C_r (v⁺ − v) = h Σ_a G_a (ā_a − v̄),   v̄ = ½(v + v⁺),   ā_a = ½(a_a + a_a⁺)
```

With `v = (Y s + Σ G a)/(Y + Σ G)` and the stub's reflection `s⁺ = 2v − s`, one line gives the tick's anchor
`v⁺ = (Y s⁺ + Σ G a⁺)/(Y + Σ G)` as

```text
Y (v⁺ − v) = Σ_a G_a (a_a + a_a⁺ − v − v⁺),
```

so **the next anchor of the tick is the node law's midpoint word at the average of the arrivals at the two ends
of the step.** The arrivals are exogenous to the node. This is Fettweis's theorem for the one place where it
applies: a reactive element in a Kirchhoff node, whose instantaneous variables at `n` and `n + 1` both
satisfy Kirchhoff's laws, so their average does. The law is for the plain storage ring (`K_r = 0`, `W_c = 0`),
and `JunctionLaw::of` refuses another. A ring whose wave the element rotates is the stub with a Cayley two-port in
series, `b⁺ = (I − ½K)⁻¹(I + ½K) a`; its lumped input admittance is `Y (σ − K/2)(I − σK/2)⁻¹` with `σ = hs/2`,
a lossless gyrator-coupled oscillator whose Holon is owed (#62). `RingElementLaw` is its stage law.

### 2.3 The tick is the ordered composition of the Holons' own midpoint words

[proved-derived; implemented-exact] From a wave state `(s, a, u, w)`:

1. each junction scatters (§2.1);
2. each contact advances by its transit Holon `ContactTransitLaw` (L5a) on the **held** outgoing waves `α = ιᵀ o`
   of this tick, and its reflected waves `α_g − (2/G)ω`, `α_h + (2/G)ω` are the next arrivals;
3. each stub reflects, `s⁺ = 2v − s`;
4. the nodes' anchors are the node Holons' midpoint words at the average of the arrivals before and after.

Test `the_tick_is_the_ordered_composition_of_the_holons_midpoint_words` equates the word's tick with this
composition in every storage wave, every arrival and every contact state, and each ring's next anchor with
its node law's midpoint word, over four ticks from a nonzero state, with contacts that store, stiffen and
dissipate on a three-ring chain. Each stage's balance has residual zero, and the word's wave power closes as
`P⁺ = P − dissipation` at every tick. The composition is ordered (contacts, then nodes) and the nodes'
inputs come from the contacts' prediction: it is a Gauss–Seidel co-simulation of the Holons, and the
contact sees the junction's outputs at the beginning of the step, not their average over it. That is where it
departs from the midpoint of their join.

### 2.4 The contact's link is a unit element

[proved-derived; implemented-exact] A contact with no storage, stiffness or dissipation passes the two
outgoing waves of a tick crossed into the next tick's arrivals (`a_(g←a)⁺ = o_(h→a)`, `a_(h←a)⁺ = o_(g→a)` on
the channel; off it each wave reflects to its own ring). That is a delay of one tick at characteristic
admittance `G_a`, a unit element, whose delay is exact transport. With the rings' admittance equal to the
contact's (`Y_r = G_a = 2`) the whole map is of order **four**, `T⁴ = I` on all 20 coordinates (test
`a_bare_contact_is_a_unit_element_and_the_tick_is_of_order_four`): the unread contact states return with the waves.

[proved-derived; implemented-exact] The **common waves of a channel alternate in sign**: with equal arrivals `α`
at the two ends of a channel and each stub at `s = −(G/Y)α`, every node potential vanishes, the contact
exchanges nothing, and the tick returns `−x` exactly, for any contact. So `−1` is an eigenvalue of every field
of plain rings with a contact (test `the_common_waves_of_a_channel_are_the_eigenvalue_minus_one`); an element that
rotates the stub's wave rotates these modes too, and the claim is for the plain ring.

## 3. What fails: the tick is not the midpoint of the Holarchy

The reference is `Field::holarchy`'s whole: a lumped Holarchy whose rings are capacitors (storage `½|x|²`, here
unit, so `C_r = hY_r/2 = 1` is the matched value `Y_r = 2`, `h = 1` of every library fixture) and whose contacts are
series branches `(C_a, K_a, D_a)` joined by equal effort, opposite flow. The medium of every reading is the
smallest field: two plain rings of period 2 (width `4`), one contact on one node (channel width `2`, `G_a = 2`),
lossless, with `C = diag(1, 4)`, `K = 1`, `D = 0`. The tick `T` is `20 × 20` on the waves, the midpoint `M` is
`12 × 12` on the Holarchy's coordinates, `ψ` the `12 × 20` chart of node potentials, `u`, and `z = cᵀw`.

### 3.1 The first tick differs (the smallest counterexample, both read exactly)

From a unit stub wave in the first ring (`s = e₀`), on the first channel coordinate:

| | `ψ(x⁰)` | tick `ψ(x¹)` | midpoint `Mψ(x⁰)` |
|---|---|---|---|
| node potential, ring 0 | 1/2 | 5/14 | 5/14 |
| node potential, ring 1 | 0 | 1/7 | 1/7 |
| `u` | 0 | **2/7** | **1/7** |
| `z = cᵀw` | 0 | **4/7** | **2/7** |

The contact's state is moved twice as far by the tick at this first step. [agent-inferred] Its drive is the full
outgoing wave `o = 2v − a = 1` behind its port resistances, held over the step, where the midpoint's loop sees the
average of the node potentials. The wave states `(s₀, s₁, a₀, a₁, u, w)` of the same coordinate, tick by tick:

| tick | `s₀` | `s₁` | `a₀` | `a₁` | `u` | `w` |
|---|---|---|---|---|---|---|
| 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| 1 | 0 | 0 | 5/7 | 2/7 | 2/7 | 4/7 |
| 2 | 5/7 | 2/7 | −12/49 | 12/49 | 26/49 | −4/49 |
| 3 | −12/49 | 12/49 | 271/343 | 72/343 | 156/343 | −24/343 |
| 4 | 271/343 | 72/343 | 156/2401 | −156/2401 | 348/2401 | −1320/2401 |

Over the next ticks the node potentials differ too:

| step | tick: ring 0, ring 1, `u`, `z` | midpoint: ring 0, ring 1, `u`, `z` |
|---|---|---|
| 2 | 23/98, 13/49, 26/49, −4/49 | 17/98, 16/49, 16/49, 4/49 |
| 3 | 187/686, 78/343, 156/343, −24/343 | 181/686, 81/343, 81/343, −90/343 |
| 4 | 2053/4802, 174/2401, 348/2401, −1320/2401 | 2273/4802, 64/2401, 64/2401, −376/2401 |

**Energy.** The tick conserves the wave power `P = 1/2` at every tick (`TickBalance`), and changes the Holarchy's
energy `E(ψx)` from `1/8` to `109/392`, by `15/98`. The midpoint keeps `E = 1/8` at every step. The two schemes
conserve different forms, as the staggered tick does (`wave.staggered-not-midpoint`).

### 3.2 The support

On a chain of three plain rings the tick leaves ring 2 exactly at rest (storage, arrivals, anchor zero) after one
tick, and moves it at the second: one contact hop per tick (`wave.lattice-cone`). The midpoint's global solve
reaches ring 2's first coordinate at once, at `1/48`. A midpoint solve would change the propagation's support.

### 3.3 The spectrum, in no chart

[counterexample; implemented-exact] The characteristic polynomials are chart-free:

```text
charpoly T = (x − 1)⁸ (x + 1)⁸ (x² − (6/7)x + 1)(x² − (30/19)x + 1)
charpoly M = (x − 1)⁸ (x² − (2/7)x + 1)(x² − (26/19)x + 1)
```

`T` has the eigenvalue `−1`, eight times; the Cayley transform `(I − ½hA)⁻¹(I + ½hA)` never does, and `M + I`
is invertible. So there is no generator `A`, local or not, with `T` its midpoint on the wave state. The oscillating
pairs differ: `cos φ = c/2` is `3/7` against `1/7` and `15/19` against `13/19`. Since the Holarchy does not
contain the conductance `G_a` and the tick's spectrum depends on it, equality could hold at most at isolated `G_a`;
§3.5 shows it holds at none. No onto linear chart `Φ` with `ΦT = MΦ` exists, since the spectrum of `M` is not contained in
that of `T`.

### 3.4 The defect, and where the two agree

The chart defect `ψT − Mψ` is nonzero. The largest `T`-invariant subspace on which it vanishes has dimension `14` of
`20`: the fixed points (`8`) and the sign-alternating common waves that read zero potential (`6`). On the other `6`
(the contact's oscillating sector and its alternating partner) the tick and the midpoint disagree at some tick.
**The equilibria agree**: `ψ` maps `ker(T − I)` onto `ker(M − I)`, both of dimension `8`. Fettweis's `s = 0 ↔ z = 1`
holds, as the DC solution of the circuit.

### 3.5 The phase advance, exactly, at every admittance

[proved-derived; implemented-exact] For two identical plain rings at the matched capacitance `C_r = hY/2`, joined
by a lossless contact `(C, K)` of conductance `G`, put `u = h/G`, `y = h/Y`, `K̃ = h²K`. The oscillating pair of the
antisymmetric sector is `x² − c x + 1`, with `c` the trace of the sector:

```text
c_tick = [4C − K̃ + 4u − 8uy/(u + y)] / [2C + 2u + K̃/2]            (8uy/(u + y) = 8h/(Y + G))
c_mid  = [2C − 2y − K̃/2]            / [C + y + K̃/4]                (the Cayley of ω² = (2/C_r + K)/C)
c_tick − c_mid = (8C y² + 8u²y + 2u²K̃) / ((u + y) D_T D_M),   D_T = 2C + 2u + K̃/2,  D_M = C + y + K̃/4
```

which is positive for every positive `C`, `Y`, `G`, `h` and `K ≥ 0`. **The tick oscillates strictly slower than the
midpoint at every admittance**, so the rotation angle never agrees, and no declared port admittance repairs the
equality. At the refutation's medium the difference is `4/7` and `4/19`. The identity is read exactly on a grid in
`the_tick_oscillates_slower_than_the_midpoint_by_an_exact_amount`. (One tick moves the antisymmetric potential by
`Δ(v₀ − v₁) = −4ω/(Y + G)`: the exchange sees the node capacitance `h(Y + G)/2`, each contact end adding `hG/2` to
the ring's `hY/2`. The conductance is a coupling of the tick, and the Holarchy has no such term.)

## 4. The theorem's form here, and its conditions

[agent-inferred] **The reference network** of a field at a cut is not the Holarchy of its join. It is the
discrete network of the Holons' words:

- **node `r`:** `JunctionLaw_r`, the Kirchhoff node with its common effort `v_r`; the stub is a capacitor `hY_r/2`
  whose companion resistance `1/Y_r` is part of the ring;
- **contact `a`:** `ContactTransitLaw_a`, the series adaptor of the lumped `(C_a, K_a, D_a)` and the two
  connection ports of resistance `1/G_a` each. These resistances are part of the contact's Holon (its `R = D + (2/G)1`), and
  they are not physical dissipation: the contact's balance `E′ − E + hω*Dω = (hG/4)(|α|² − |α_out|²)` charges them to the waves;
- **link:** the contact's reflected waves are the next tick's arrivals, a unit delay at conductance `G_a`;
- **ring element:** `RingElementLaw` (the Cayley rotation), and the loaded resonator after it.

The theorem in this form: **the tick is (nodes at the averaged arrivals) ∘ (contacts at the held outgoing waves),
every stage the midpoint word of its Holon, every link a unit delay.** Conditions:

1. the node law is exact for the plain storage ring, at any `Y_r`, any `G_a` and any number of incident contacts;
2. the contacts are the midpoint words of the L5a law for every `C_a ⪰ 0`, singular included;
3. the composition is exact for the exact solve; a charted solve adds the stages' reported residuals;
4. **the equality with the midpoint of the join holds at no admittance in the family tested** (§3: the two-ring
   lossless field, whatever `Y`, `G`, `C`, `K`, `h`), and for every field of plain rings with a contact the tick
   is no Cayley transform on its wave state (the eigenvalue `−1`), so it has no conditions to state. Its failure is not a defect of the law: it is the schedule, the contact's input
   held over the step against its average, with the delay in the link.

[agent-inferred] **Why the classical theorem did not carry over.** It states two things. Lumped reactive
elements with instantaneous adaptors are the trapezoidal rule of the circuit, which is §2.2. Delays that are
unit elements (commensurate lines) are *exact*, so they are neither lumped nor discretized, which is §2.4. A
wave digital filter built from both is neither, and the lumped circuit that would have the same trapezoidal
rule needs a delay-free connection between each parallel and series adaptor, which requires
one of the two ports to be reflection-free. The tick's ports are not (`G_a` is a physical conductance, the valve),
so the delay is inserted, and the delay is the difference.

## 5. The loaded ring (G2)

[definition] `holarchy/mod.rs:153` refuses to join a loaded quartic element, and the executed tick never needs the
join: it glues by waves. The loaded resonator (`hnn::ring`, `LoadedParametron`) is the ring's stage after the
element: `N ω = C w + h e − h(K u + ∇Q(u))`, `N = C + h(D + Y⁻¹)`, `(u, w)⁺ = (u + hω, ω)`, the returned wave
`s⁺ = e − 2ω/Y`, with the element's output `e` as its drive (atlas `hnn.loaded-ring-stage`). Its stage law is
`ReferenceHolon` at `Scheme::QuarticKickDrift` over `LoadedParametron::holon`, and `∇Q(u)` is evaluated at the
beginning of the step. What each reading of the equality needs:

1. **The tick's own schedule (§2.3) for a loaded ring** needs two stage laws, both existing (`RingElementLaw`, then the
   loaded law), and a node law whose storage is the resonator's one-port in place of the plain stub. That node law
   (the anchor's word at the averaged arrivals, in the kick/drift scheme) is **not proved here**:
   `JunctionLaw::of` refuses a ring with a declared resonator, as it refuses a rotating one. This is the smallest
   missing term: the node Holon whose storage relation is the loaded parametron, with its wave port `e_P = e − ω/Y` as the ring's
   stub port.
2. **A join-level equality** (which §3 refutes for the plain tick, so it names a scheme that has one) needs, with the
   element relation kept blockwise:
   - `Holon::interconnect` to retain the `LoadedParametron` as a block of the whole's element relation: today
     `Holon.loaded_parametron` is one `Option` slot, so two loaded rings cannot both be retained;
   - the whole's scheme per block (midpoint for the quadratic blocks, kick/drift for the loaded ones), with
     `ReferenceHolon` solving the **linear** Dirac system and each loaded block's effort `∇Q(u)` at its start state
     moved to the right side, which kick/drift permits because it is explicit in `u`;
   - the balance adding each block's drift defect (`LoadedParametron::executed`'s `integration`) as the scheme term.

The Dirac join stays linear and the nonlinearity stays in the element, as the endgame says. It changes `Holon`, the
join's element carriage and the reference law, so it is not small, and no consumer needs it before the schedule
question of §3 is settled: it is not implemented here.

## 6. Consumers, receipts and refusals

Owners changed:
- `hnn::propagation::law` gains `JunctionLaw`, `kirchhoff_node` and `node_bond` (additive; exported from
  `hnn::propagation`). Nothing in `holon::law` or `holon::dirac` changed.
- `hnn::tests::wave_digital` (new, ten tests): `the_junction_is_the_scattering_chart_of_the_kirchhoff_node`,
  `a_rotating_ring_has_no_junction_law`,
  `the_tick_is_the_ordered_composition_of_the_holons_midpoint_words`,
  `a_bare_contact_is_a_unit_element_and_the_tick_is_of_order_four`,
  `the_common_waves_of_a_channel_are_the_eigenvalue_minus_one`,
  `the_tick_is_not_the_midpoint_advance_of_the_fields_holarchy`,
  `the_midpoint_reaches_the_far_ring_where_the_tick_does_not`,
  `the_spectra_are_the_exact_oscillation_formulas`,
  `no_chart_makes_the_tick_the_midpoint_of_the_fields_holarchy`,
  `the_tick_oscillates_slower_than_the_midpoint_by_an_exact_amount`.

Refusals kept:
- `JunctionLaw::of` refuses a ring with `K_r ≠ 0`, `W_c ≠ 0` or a loaded resonator: the node of a rotating ring is the
  owed Holon of §2.2, and the resonator-bearing ring's is §5's first term;
- `JunctionLaw` refuses `interconnect` and `receive`, as the other stage laws do: the join of a node and a contact is
  the reference law on the joined Holarchy, which is a different scheme (§3);
- no `Scheme` variant is added. The whole tick as a `HolonLaw` with a declared wave-digital scheme (conserved form
  `P`, defect against the Holarchy's energy `15/98` at the impulse) is the next piece, and it needs the node
  and contact words composed over a Holarchy, not a fourth integrator in the trait.

Receipts (`receipts/2026-10-11-wave-digital/`; five build jobs, four test threads, its own target directory). The first
full build of the crate in a fresh target was unmeasured, planned at one to three minutes with a guard of 1800 s; the
guard is a stop, not a wait.

| run | projection and guard | measured wall | peak resident set | result |
|---|---|---|---|---|
| `cargo test -p holonics --lib --no-run` (fresh target) | unmeasured, 1 to 3 minutes; guard 1800 s | 33,577 ms | 3,457,884 KiB | ok |
| `hnn::tests::wave_digital` (10 tests, after an incremental rebuild) | guard 900 s | 11,905 ms (tests 390 ms) | 3,361,176 KiB | 10 passed |
| related laws: `wave_digital`, `hnn::tests::propagation`, `holon::conformance`, `holarchy` | guard 900 s | 21,232 ms (tests 11,840 ms) | 2,557,328 KiB | 112 passed |
| `bash tools/gate.sh`, first run | guard 2400 s | 56,219 ms | 2,825,660 KiB | check, guard-lints, guard-doctests ok |
| `bash tools/gate.sh`, final state | guard 900 s | 17,382 ms | 1,201,872 KiB | check, guard-lints, guard-doctests ok |

The ratios of measured wall time to guard are `33577/1800000` (the build), `11905/900000` (the new tests),
`21232/900000` (the related laws), `56219/2400000` and `17382/900000` (the gate). No limit was raised.

## 7. Lean obligations for #62

1. Beside `HNN/Propagation.junctionScattering_involutive`: the Potter correspondence. For `G_p > 0`, the bond
   `(G_p(a_p − o_p)/2, (a_p + o_p)/2)` lies in `kirchhoff(1_N)` iff `o = 2v·1 − a`, `v = Σ G a/Σ G`; the unit waves are
   independent.
2. `HNN/Propagation.node_anchor_midpoint`: `Y(v⁺ − v) = Σ G(a + a⁺ − v − v⁺)` from the two participation sums and
   `s⁺ = 2v − s`; hence the midpoint word at the averaged arrivals (`Holon/Element.midpoint_balance` for the
   descriptor mass `hY/2`).
3. `HNN/Word.tick_is_composition`: the word's tick equals the ordered composition of §2.3 (definitional).
4. `HNN/Word.common_waves_alternate`: the sign-alternating common waves, and `Holon/Cayley`: `(I − A)⁻¹(I + A)` has no
   eigenvalue `−1` for a finite-dimensional `A` with `I − A` invertible.
5. `HNN/Word.phase_slower_than_midpoint`: the rational identity of §3.5 and its positivity.
6. `HNN/Word.tick_not_midpoint_support`: the three-ring witness (`1/48` against `0`), as `wave.staggered-not-midpoint`.
7. `HNN/Word.fixed_points_are_equilibria`: `ψ` maps the tick's fixed points onto the Holarchy's equilibria (the DC
   half of Fettweis's theorem).

## 8. Recorded failures checked

- **An authored routine standing in for learning.** None. The laws are the executed stages and touch no learning.
- **A located cause carried unrepaired into a new consumer.** The mismatch G9 located (the tick re-implements the stages) is
  repaired at the owner for the junction, and the remaining gap (the whole tick as one declared scheme) is named by
  its measurement: `E(ψx)` changes by `15/98` at the impulse where the midpoint's does not.
- **A fixture as the goal.** The pinned readings witness the laws and do not define them: the formula of §3.5 is read on
  a grid of admittances, hops and media and on three media of the real tick, and the eigenvalue `−1` holds for every
  field of plain rings with a contact, not only the fixture's.
- **A sum replacing its series.** The defect is reported as its series (the first tick, four ticks, the spectrum,
  the invariant subspace), never as one number.
- **A design thought in the programming language.** The reference network is stated in Holons, ports, Dirac structures
  and waves; the state chart `ψ` is the participation anchor, a physical potential.
- **A refusal answered with a larger limit.** No limit was raised, and the failed equality was not repaired by tuning
  the chart.
