# The ring element returns through its live columns (October 12)

**Issues.** #73 (the HNN), #62 (formal obligations), #63. **Grade.** [definition; agent-inferred] for the
column law and its coordinates; [proved-derived; formal-checked] for the element's material tangent
(`HNN/Word.reaction_stage_material_adjoint`: a conditional pairing, checked at `7ba84db1c` by the sole
validator with its actual HNN and Framework consumers; receipt §"The Lean counterpart's check"). This grade
is the conditional pairing's only: it grades no Rust consumer, no lattice publication and no retention. The owner map and the acceptance are
Codex's (mailbox, `next-library-mechanism-20261012`); this record gives the law each pin implements.

## 1. The element's material variation

The generic reference deposit (`Reference::deposit` → `reference::compose` → `compose_ring`) reads the
ring element's families from the reverse return's element ticks `(x̄_t, u_t, c_t)`, with
`u_t = X̂ᵀ s̄_(t+1)` through the executed solve (`port::ElementTick`):
- the passive factor, `∂ℓ/∂f = −(K̄ + K̄ᵀ) f` with `K̄ = Σ_t u_t x̄_tᵀ`;
- the contrast port, `Σ_t u_t c_tᵀ`;
- the slices, `σ_ρ Σ_t [⟨x̄, v_ρ⟩u − ⟨u, v_ρ⟩x̄]` and `σ_ρ Σ_t [⟨u, u_ρ⟩x̄ − ⟨x̄, u_ρ⟩u]`;
- the sheet classes, `Σ_t ⟨u_t, A_ρ x̄_t⟩`, which the standing reads through the contrast map.

The missing term was the element step's forward variation in its material. The step is
`(I − ½K)s′ = (I + ½K)b + W_c c`, with `K = −ffᵀ + Σ_ρ σ_ρ A_ρ` and `A_ρ = u_ρv_ρᵀ − v_ρu_ρᵀ`.
Differentiate it in the material at fixed `b` and `c`:

```text
(I − ½K) δs′ = ½ δK (b + s′) + δW_c c = δK x̄ + δW_c c,      δs′ = X̂ (δK x̄ + δW_c c)
```

The executed solve `X̂` also owns the homogeneous part, `δs′ = X̂(2δb + W_c δc) − δb`, so no inverse is
rebuilt. Paired with a covector `s̄` on the output this is `⟨X̂ᵀs̄, δK x̄ + δW_c c⟩ = ⟨u, δK x̄ + δW_c c⟩`,
the reverse reading's `u x̄ᵀ` and `u cᵀ`. Both readings pass through the same executed solve, so they agree
exactly. On a chart the executed `X̂` is not `(I − ½K)⁻¹`. There the law is the exact law's variation read
through the executed solve, as the reverse reading declares, and the chart's equation residual stays the
step's own explicit term.

Owners:
- `hnn::propagation::element_variation` (the law);
- `HNN/Word.reaction_stage_material_adjoint` (its Lean counterpart: the implicit material tangent and its
  pairing with `u = (I − ½K)^(−*) g`). It generalizes `HNN/Word.reaction_stage_adjoint`, whose slice
  forcing `Σ δσ_ρ A_ρ x̄` is one case.

Each raw direction moves `K` by rank at most two, so the forcing is formed as a vector
(`variation::ring::element_forcing`):

| Coordinate | Forcing `δK x̄ + δW_c c` |
|---|---|
| passive `f[i][j]` | `−(e_i ⟨f_j, x̄⟩ + f_j x̄_i)` |
| contrast `W_c[i][j]` | `e_i c_j` |
| slice `u_ρ[i]` | `σ_ρ (e_i ⟨v_ρ, x̄⟩ − v_ρ x̄_i)` |
| slice `v_ρ[i]` | `σ_ρ (u_ρ x̄_i − e_i ⟨u_ρ, x̄⟩)` |
| sheet `σ_ρ` | `A_ρ x̄ = u_ρ ⟨v_ρ, x̄⟩ − v_ρ ⟨u_ρ, x̄⟩` |

## 2. The ring columns: one more law of the same owner

The ring columns are `holon::variation::TickColumns` with a new `ColumnLaw`, `variation::ring::RingColumns`:
`J_(t+1) = T_t J_t + b_t(d)`.
- `T_t` is the Word's own signed tick.
- `b_t` is `X̂(δK x̄ + δW_c c)`, added at ring `g`'s element output before its loaded resonator reads it as
  its drive (`prediction::physical_signed_tick_driven`).
- The resonator's step is linear in drive and state, so the sum is the superposition. No second state
  engine runs.

The executed tick hands the column law the element's own midpoint and contrast:
- `ExecutedTick::{element_midpoints, element_contrasts}`;
- the Word's `Passage` now carries each ring's contrast as its junction handed it to the element, so a
  recording Word's reconstructed tick and a live Word's hooked tick read the same values.

The station read of every population is one function, `gain::station_read`, factored from the held run:
- the anchor's tangent at the receiving ring under the tick's junction weights;
- rotated by the current's lift;
- read through the producing receiving map.

## 3. Pin 1: equality evidence

The test is `variation::ring::tests::zero_element_columns_return_the_within_word_ring_pullback_entry_by_entry`.
Its fixture is the held-gain fixture: two pumped, loaded rings and one contact. The test adds a nonzero
passive factor, contrast port and slices on both rings, giving 136 raw coordinates. At each actual opening
(Rest, then the first Word's carry received under no absorption and under complete absorption), and under
each nonempty compared partition of the two stations:
1. every coordinate's column starts at zero;
2. the columns advance in the Word's live tick and are read at every station;
3. `A(U)ᵀg` equals `compose_ring`'s pullback entry by entry, as exact rationals.

That is 9 cases × 136 coordinates. The nonzero entries per family are counted in the receipt. Where the
second station is compared, every family returns nonzero at every opening. From Rest, the first station
alone reads a zero ring return on both sides: the receiving ring is at rest, and the source ring's elements
reach it through the contact only later. The test asserts that zero as such, rather than counting it as
evidence. Measured read: 11,006 ms wall; the transient service's rounded peak summary is `11.5M`, and the exact byte peak is the seal's (receipt `2026-10-12-ring-columns`).

This is equality evidence only. The generic reference deposit still reads the reverse sweep, and no
consumer of the ring columns exists yet. Nothing here is tape-free.

## 4. What the consumer needs beyond the pullback

`compose_ring` produces more than the raw entries, and the deposit consumes each of the following.

**Passive and slices.** Each is a `FactorStep` with its gradient, the window energy `Σ_(t∈W) |x̄_t|²` and the
covector scale `max_(t∈W) |u_t|_∞`:
- The energy is a live sum over the element window (`Diamond::element_window`), read from the tick's
  executed midpoint, as the contact's channel energies are.
- The covector scale is a reverse quantity. `u_t` is the covector on the element's forcing at tick `t`.
  The forcing stream `F_t` reaches the stations by a linear map `Φ`, so
  `Σ_t |u_t|² ≤ κ²_g ‖g‖²` (`Holon/Deposition.adjoint_stream_gain`) with `κ²_g` the stream's gain.
  The contact's ceiling `c′_a` is the precedent: `c′_g = ⌈√(κ²_g ‖g‖²)⌉`, a ceiling and not the exact
  maximum. Contact four-versus-six showed that equal raw gradients do not imply equal updates: a looser
  ceiling certifies a smaller step. The ring outcome is to be measured and reported as such.

**Contrast port.** It is a `LinearStep` whose samples are `(c_t, −u_t)` over the window.
`NormalLaw::prepare` reads, from these samples:
- `ΔH = Σ c cᵀ`, a live Gram sum;
- `G = −Σ u cᵀ`, the forward columns;
- `D = G X̂ᵀ`;
- the alignment `Σ⟨g_t, D f_t⟩ = ⟨G, D⟩` and the moves `Σ|D f_t|² = tr(D ΔH Dᵀ)`, both from the aggregates;
- the covector scale `max|u_t|_∞` and the residual share `Σ_t |u_t|_∞ ‖c_t‖₁`, both covered by the same
  stream ceiling times live sums.

Its chart warm start (`SolvedChart::deposited`) reads each feature on the lattice, so a sufficient reading
needs that refinement from the successor Gram. Individual samples would be fabricated and are refused.

**Sheet classes.** These are the forward columns of the sheet coordinates. The standing reads them with
every ring's window energy and covector scale.

## 5. The consumer path and the fixed acceptance of the next pins

The chain is unchanged (Codex's read on 95218fb0a):
1. `ExecutionPort::compare` for `Reference` reuses the contemporary Word, binds the return to its
   `Comparison`, composes and stages the `Deposit` under the resident's issuer.
2. `ExecutionPort::deposit` binds the arrival to the staged handle, reads `Successors::of` and the actual
   reread, and publishes once the ledger accepts.

The ring join changes only where the ring parts come from. The ring population advances in that Word's live
tick, bound to its producing material, receiving map, phase, clock and opening, and refuses an unsupported
transport (charted or split operands, saturation) before any mutation. The other loci still read the
reverse sweep, so no tape-freedom is claimed.

The acceptance is fixed before the build:

**Pin 2a: the factor families and the sheet classes.** On the pin-1 fixture at every opening and mask:
- The forward ring entries equal the reverse entries.
- The live window energies equal the reverse energies.
- `c′_g ≥ max|u_t|_∞` on every ring, reported as an exact ratio with its binary enclosure.
- The staged deposit publishes through `ExecutionPort::deposit` with its reread.
- The published constitution, the continuing remainder and carried state, the rebase and the next Word's
  perception are compared with the reverse control's. Each family's landing is reported for both sides.
  Equal updates are claimed only where they are measured.

**Pin 2b: the contrast port's sufficient reading.** `NormalLaw` prepared from `(ΔH, G, Σ‖c‖₁)` and the
ceiling, with its chart refined from the successor Gram. The same comparison against the sample path:
- the Gram and the cross term equal;
- the certificate readings either equal or ceilinged, reported;
- the landings reported.

## 5b. Pin 2a: the exact Reference chain

**Production scope (found before the build).** Every declared field carries the rule's lattices.
`Field::with_exact_word` is test-only, and `Word::open_received` builds `Operands::at_cut_charted`. The
Reference chain therefore runs lattice Words in production: charted solves, primal splits with carried
remainders, and a reverse adjoint that is itself split on its lattice (`port.rs`: `split(lattice, X̂ᵀs̄,
carried.elements)`). Pin 2a is the exact control. On a lattice Word the forward ring parts are not opened,
so the composition keeps the reverse ring parts. The join is complete only with the lattice law (pin 2c),
which must explain every forward-minus-reverse entry by the actual released adjoint remainders and carry
that certificate through publication.

**The consumer.** The ring population rides the Reference Word:
1. `PendingRatio::read_riding` opens a `RingRun` on exact unsplit operands at the unrun Word. Both the
   refine's read and the compare's fresh read use it, and the kept read carries it through `keep` and
   `resume`.
2. It advances in every full tick and reads every station, the last junction's included.
3. `Word::pull_back` transposes it onto the comparison's covector into `RingReturns`. These carry the
   producing commit, current, receiver, receiving map and every ring's raw factors.
4. `compose_return` refuses a mismatch (`RingReturns::binds`).
5. `compose_ring_forward` takes the passive, slice and sheet entries, the live window energy and the
   per-return covector scale. The contrast samples still come from the reverse element ticks; that is
   pin 2b.

The deposit is staged by the issuer and published by `ExecutionPort::deposit` (`Successors::of`, the actual
reread, the ledger), unchanged.

**The first measurement, a failed gate.** The covector scale was first a ceiling,
`c′_g = ⌈√(κ²_g‖g‖²)⌉`, with `κ²_g` from `FiniteContactSpans` and an element injection
`‖X̂_g‖² × max loaded phase bound`. Two residents ran three cycles each, through the whole chain: A rode
the rings, and B was the reverse control.
- Every forward entry and energy equalled the reverse reading of the same Word.
- Every ceiling lay in `[2^9, 2^13)` above the reverse scale.
- The certified steps of the ring factor families fell to `η ∈ {1/128, 1/64}`.
- **A landed 0 of 12 ring factor family-steps; B landed 5 of 12.** A's standing steps vanished too.

The ceiling froze the ring factor families: the contact four-versus-six regression in a stronger form. The
cause, read at its owner (the constitution's header, "The factor families' certified step"; the normal
law's "Why the target"): `c = max_t |g_t|_∞` is the per-return lattice assumption `‖wηg‖∞ ≤ 1` that the
chart-release bound needs. It is a per-tick maximum, so no aggregate replaces it, and a ceiling over it
scales `η` down by the same factor.

**The repair: the element-forcing population.** At each tick `t` of a ring's element window before the
last station, one unit forcing `X̂e_i` per element coordinate enters the element output. This is the ring
column law's forcing at a unit direction. The later signed ticks carry it to every later station. Paired
with `g` it is `u_t[i] = ⟨s̄_(t+1), X̂e_i⟩`, the reverse reading's element adjoint exactly. So
`c_g = max_(t∈W)|u_t|_∞` is read and not bounded.
- Cost: at most `n·|W|` columns per ring, each replaced at every tick and dropped after the last station,
  plus their station rows. None is a record of a past state.
- This can exceed the reverse record's per-tick storage by a factor up to `n`. It is stated, not hidden.
- The span injection added for the ceiling is retired with it.

**Fixed acceptance (asserted).** At every compare of A, the test oracle composes the reverse reading of
the same Word beside the forward return. Every entry, every energy and every covector scale must be
equal. The two residents' staged deposits, deposit readings, published constitutions, carried changes
and compared faces must be equal at every cycle. The forward ring families must land.

**The repaired measurement.** The acceptance holds at all three cycles: Rest, then two carried openings.
- The oracle reads equal entries, energies and per-return covector scales for both rings at every compare.
- The staged deposits, deposit readings, published constitutions, carried changes and compared faces of
  A and B are equal.
- The ring factor families land 5 of 12 on both sides: `Element(1)/Passive` at cycle 0, and
  `Element(1)/{Passive, Slices}` at cycles 1 and 2.

The population's work, read at each compare:

| Cycle | Parameter columns | Forcing columns | Column-ticks (admitted) | Peak column bits | Station bits |
|---|---|---|---|---|---|
| 0 | 136 | 8 | 284 (432) | 220,921 | 29,186 |
| 1 | 136 | 12 | 292 (444) | 659,906 | 172,394 |
| 2 | 136 | 12 | 292 (444) | 1,362,137 | 392,666 |

The column bits grow with the carried exact values across cycles; they are read and not capped here.

The column-ticks are as corrected at pin 2c (Codex's source reading of `92ee88d8b`). At `92ee` each forcing
column was carried through its birth tick by the law that injects it, but that transport was not charged,
so the reading was short by the 8, 12 and 12 births (it reported 276, 280 and 280). Pin 2c charges every
newborn transport before any column moves.

**What this does not claim.**
- The ring population and the forcing population grow with the parameters and with the Word. They are not
  a bounded-state realization, a retention quotient, or a memory gain over the reverse record.
- The other loci still read the reverse sweep, and the contrast samples still come from the reverse element
  ticks.
- Every declared field runs lattice Words, which keep the reverse ring parts. The join's completion needs
  the lattice law (pin 2c) and the contrast's sufficient reading (pin 2b).
- No existing exact-word Reference test reads ring landings: 173 of them passed under the ceiling that
  froze the families. The landing comparison here is the only check of that outcome.

## 5c. Pin 2c: lattice Words

**The declared covector.**
- A lattice Word executes charted solves and splits every transient onto its lattice with a carried
  remainder. A split has no derivative (it is piecewise constant), and a recalculated chart is not the
  executed one.
- Both readings therefore use the executed **straight-through** map: the executed charts, with each split
  read as the identity. The reverse reading transposes it, and the ring columns follow it forward.
- The ring population rides every Word whose tick is linear in its state: no saturating resonator and no
  recording (`RingRun::admits`). The lattice Word is admitted.

**The executed charts as exact matrices.** A chart's carrier applies only operands whose integral chart
fits its 64-bit word (`chart::operand`), and the exact columns pass it within the first cycle. The
population therefore transports through the existing `Operands::unsplit` (with
`ResonatorOperands::unsplit`). It reads every ring, contact and resonator chart as its exact matrix,
keeping the executed junction weights; it also clears the transient lattice, which the signed tick never
reads. These are the same executed maps, applied to any rational. The word still executes its charts on
its lattice.

Pin 2c first added a second conversion, `executed_exactly`. Codex's source review found it duplicated
`unsplit`, and it is retired.

**The residual identity.** Every reverse entry is `Σ_t ⟨û_t, forcing_t(d)⟩`. Here `û_t` is the reverse
reading's element adjoint, which on a lattice Word is split with its own carried remainder (`port.rs`,
the element step's `split(lattice, X̂ᵀs̄, carried.elements)`). Every forward entry is the same sum with the
exact `u_t = A(F_t)ᵀg`. That `u_t` is zero at every tick off the window before the last station, by
causality: no path reaches a station in time. Hence, for every raw coordinate `d`:

```text
reverse(d) − forward(d) = Σ_t ⟨û_t − u_t, forcing_t(d)⟩
```

exactly. The split residual is bound to its producing tick by `t`, and to its material and clock by the
forcing at that tick's executed midpoint and contrast.
- On an exact Word, `û_t = u_t`, and the two returns are equal (pin 2a).
- The test oracle checks the identity on every coordinate at every compare, on both kinds of Word, beside
  equal window energies.

**Measured** (the lattice test, development read): the element fixture on its declared lattices, three
cycles, A riding and B the reverse control.
- The identity holds on all 136 coordinates at all six ring compositions. The split residual moved 379
  entries, so the check is not vacuous.
- The covector scales differ by the split. At cycle 0, ring 0 reads `37/1024` in reverse against the exact
  `3937321741106728136178788075/108938723457113464191122931712`.
- The staged deposits and deposit readings differ.
- **The published constitutions and the carried changes are equal at every cycle**, and the ring factor
  families land 5 of 12 on both sides: the deposit's lattice rounding absorbs the difference on this
  fixture.
- Population work at cycle 2: 136 parameter and 12 forcing columns, peak column bits 792,024 (below the
  exact Word's 1,362,137: the primal lattice values bound the denominators).

**Scope.**
- On a lattice Word the forward return is the exact straight-through covector, and the reverse is its
  split reading. Neither is a derivative of the split or of a recalculated chart.
- The publication equality is a measurement on this fixture, not a law. The forward and reverse deposits
  differ, and a fixture whose steps sit at a rounding boundary may publish differently. The landing
  comparison is the check.
- The contrast samples still come from the reverse element ticks (pin 2b).
- Riding is now the default for every Reference read whose Word is linear, the production lattice Words
  included. Its cost (the populations above) is paid at every such read and is read in the suite's receipt.

## 5d. Pin 2b: the contrast port's samples, read forward

**Decision (agent-inferred, October 12), against the sufficient form planned in §4–§5.** The certified
step's lattice scale needs the per-return covector `u_t`, so the element-forcing population is already
present. Per window tick it holds `n·S` station readings, while a contrast feature is only `n` values. A
Gram-and-cross reading of the contrast port would therefore save no memory. It would also have to replace
the chart's order-dependent per-feature warm start (`SolvedChart::deposited`, Sherman–Morrison at the
chart's lattice), so the published chart could move, and the device's normal-law mirror (which reads the
samples) would need a new path.

So the contrast samples are read exactly forward instead: one per element-window tick, with
- the feature `c_t` the junction handed the element, read live;
- the covector `−u_t` from the forcing population.

Nothing is fabricated. On an exact Word they are the reverse samples exactly. On a lattice Word they differ
by the residual identity of §5c, sample by sample. `compose_ring_forward` now reads no element tick of
the reverse return: in a non-test build it does not touch `back`. The test oracle checks the samples
against the window ticks' features and the exact covectors.

**Measured** (development reads):
- **Exact chain:** A = B at every cycle (staged deposits, readings, constitutions, carries, faces).
- **Lattice chain:** the same families land with the same `η` on both residents at every cycle, and every
  ring's published passive factor, slices and contrast port are equal. Ring 0's contrast normal law
  separates below the lattice from cycle 1 on. Its internal state differs, and at cycle 2 one carried
  remainder entry (`Element(0)/Map/5`) differs: the exact covectors' moves, absorbed under the lattice.
  The constitutions therefore compare unequal while every published ring material is equal.

**No lattice remainder certificate.** On a lattice Word, publication consumes the exact straight-through
covector, read forward. No adjoint split occurs in it. `CertifiedStep` (`ηC ≤ a`, `ηc ≤ 1`, with `a`
checked) already certifies the published step's descent on that covector. A certificate bounding its
distance from the split reverse reading would protect no consumed quantity, so none is built.

The test oracle's identity is a total-covector comparison. It explains every returned entry by
`û_t − u_t`, but it does not decompose that difference into the reverse stages' local carries (the element
step's, the loaded returns', the transits'). The earlier obligation to explain the difference by the
released adjoint remainders' propagation is narrowed to this total identity. The decomposition belongs to
the reverse reading, which the ring families no longer consume.

What `CertifiedStep` certifies is the declared local step on the declared straight-through covector. It
does not certify a derivative of a recalculated chart or a primal split, nor a finite decrease of the
quantized actual score. The field's primal work balance is a separate reading.

This follows Brandon's lens (October 12): a certificate is needed where a computation's behaviour is not
understood, and it stays where a computation consumes it, such as the certified step or a chart or
balance bound. A check of agreement with a reading nothing consumes is ceremony.

**Scope.** The ring element's families (passive, slices, sheets, contrast) now compose from the forward
return on every linear Word. The other loci still read the reverse sweep: the receiving map's reads, the
source ports and moment, the resonators and the contacts. The reverse sweep still runs and still produces
element ticks, which only the test oracle reads. There is no tape-free claim.

## 5e. M2 read forward: the ring population on a recorded Word

**Place.** Brandon's restored design (the R6 contract, `2026-10-11_R6_CONTRACT_…`) returns the paired
comparison into the joined field's material through the recording's scatter law. That return is its M2,
"the conditional transpose", which `port.rs` still refuses. On a recorded Word the reverse return does not
exist, so the ring families can learn from a paired comparison only through the forward return. This is
the first step of the usable Athena path (§7).

**The law.** R6 states it as a transpose:
- the pressure is exterior data, `δa = 0`;
- the recorded ring's material is excluded (`Π_int′`), so `δb = 0`;
- only the edge from the field's element output into the recorded resonator returns zero.

Read forward, the same law is:
- at the recorded ring the circulator terminates the element output, so its forcing is absorbed;
- that resonator's drive variation is zero;
- the recorded ring's coordinates are not opened;
- every other part of the tick is the ordinary signed tick.

Owners:
- `prediction::physical_signed_tick_driven(…, absorbed)`;
- `ExecutedTick::recorded`, the ring a recording drove at that tick;
- `RingRun` admitted on recorded Words with the recorded ring excluded, which then composes no step.
No transpose is built.

**Oracle and measurement.** A recorded Word refuses its reverse, so the oracle is the exact finite
difference of the Word's own station reads. The fixture is the element fixture on the exact law, with the
recorded source ring unpumped (a recording drives an unpumped port) and a declared storage injection.
- For passive, contrast and both slice coordinates of the free ring, the error falls by at least `2^9`
  when the step falls by `2^10`.
- For the contrast coordinate the numerator is unchanged and the denominator grows by exactly `1024`.
- Perturbing the recorded ring's own element material moves no station read.

**Scope.** This is M2's forward law, not yet its consumer. Recorded compare and deposit (R6's M2b) still
refuse. The next step builds a recorded Word's return forward: rings, contacts (the existing contact
column law), the receiving reads, and the opening costate from the opening-state population, with
resonator materials withheld and typed.

## 5f. M2b: a recorded Word's compare and deposit through the forward return

**The return, built forward.** A recorded Word has no reverse, so `Word::pull_back` builds its return
from the forward owners (`port::recorded_return`):
- the rings' element families, from the ring population that rode it (the recorded ring excluded);
- the receiving reads `(P^τ v_R(e_j), g_j)`, from its own stations.

The source ports and the moment, the loaded resonators and the contacts are **withheld**, typed
(`port::Withheld`, on the return and on the `Pullback`). Their composition takes no step, their pullbacks
are absent rather than zero, and no locus of theirs is reached. Nothing is fabricated.

**The resident.**
- The recorded read lets the population ride (`PendingRatio::read_recorded_riding`).
- The resident deposits only when the deposit leaves the recorded ring's element and resonator unmoved.
  The recording's continuing point is that ring's exact trajectory, so a deposit that moves it is refused
  before any change.

**The successor reads the same recorded passage** (repaired after Codex's review of `c62ebd3f4`). At
`4c700273e` the deposit's successor re-read (`Arrived::reread`, the read that `Successors::admitted` and the
first-law ledger consume) ran the ordinary read. A recorded refine's moment is empty, so that read was
undriven: it certified a different physical read from the one compared. The repair binds the recorded
passage through the existing consumers:
- A recorded refine keeps its **exterior passage** (`reference::RecordedPassage`) with its pending slot:
  - the recording's opening (the carry it continued, or the declaration it bound);
  - the pressure amplitudes its Word consumed, one scalar per consumed tick of one Word;
  - the recording carry the producing Word left.
- The compare carries the passage into its arrival.
- `Arrived::reread` reads the same opening and recording, with the same pressure at the same clock, through
  the successor (`PendingRatio::read_recorded_on`). It refuses a re-read whose recording does not reach the
  producing end carry. The recorded ring's material is excluded from every deposit, so an authentic re-read
  reaches it exactly. The collapse's re-read uses the same branch.
- A recorded compare whose kept read was dropped (a clone, or a deposit since its refine) now reads its
  passage again at the published constitution instead of refusing. The kept Word is therefore a function of
  the slot's counted operands, as the slot's accounting states.

The passage is the participating source boundary's exterior input for one comparison: the recorded
counterpart of the pending ratio's moment copy. Its lifetime is its slot, then its arrival until the next
compare replaces it. Its bits are counted in `Resident::state_bits`, and so are the resident's recording
carry's (state and remainders), which were omitted before. A resident holding a recording is refused at
save, so a restored arrival is unrecorded. It is not a record of the field's states. No later Word reads it:
the recording continues from the resident's own carry.

**Regression (asserted)** in `a_recorded_compare_deposits_its_ring_families_through_the_forward_return`:
- the passage carries nonzero pressure;
- the deposit moves the receiving map;
- the published successor's re-read equals a fresh recorded refine of the same opening, recording and
  pressure on the successor, and differs from the ordinary undriven read;
- the later recorded slot reaches the same recording point as the same two slots read on the predecessor
  without the deposit, and its face differs from theirs.

**Measured** on the recorded resident: the chain field on its lattice Words, the port on its own `2^(−32)`
lattice, one slot from rest.
- The compare and the deposit run through the library's own chain.
- The three families are withheld, typed, and no recorded-ring locus is reached.
- A free ring's contrast step is staged. Only the receiving map lands: within one slot from rest the free
  rings' features are too small to move.
- The next recorded refine continues the standalone port's trajectory exactly.

**What lengthens memory on this path** (Codex's consumer check, October 12). The recorded ring hears
pressure alone and its material is excluded, so its ~33-sample carrier memory (the self-audit's) is not
reachable. The memory the comparison can reach is the free rings':
- their element passive factors (damping) and slices (rotation), reached now;
- their loaded resonators' `C`, `K`, `D` and pump, still withheld.

The resonator gains are therefore the next prerequisite. Their forward law is the same column law with
the loaded tick's material forcing `2dC(w − ω) − h dD ω − h dK(u + hω/2)` at the executed tick
(`HNN/Ring.loaded_tick_material_variation`, formal-checked).

## 5g. The adjoint-only sweep retires the forcing population

**The cost it removes.** The per-return covector `u_t = X̂ᵀs̄_(t+1)` (§5b) was read by the element-forcing
population: one column per element coordinate at each window tick, each carried forward to every later
station. That is `n·|W|` columns per ring, each followed for up to `T` ticks, so `O(n·T²)` column-ticks
per Word. At the bank's scale it would dominate the parameter population that produces the actual
gradient.

**The law.** The signed tick is linear in its state, and its map `T_t` depends only on the operands and
the pump phase at the clock `opened_at + t`, never on the past primal. So one covector is carried
backward through `T_tᵀ`, from the last station's injection `P^(−τ)Rᵀg_last` read through the junction's
transpose, with each earlier station's covector injected at its junction. Every window tick's
`u_t = X̂ᵀs̄_(t+1)` is read off the carried covector at the element stage. The sweep needs no record of
the passage, no inverse of a tick and no reconstruction of a past state, so it is not a reverse sweep's
tape. It costs one state-sized covector and `T` transposed ticks per return.

**Owners** (each the transpose of the forward stage it pairs with):
- `propagation::transit_transpose`, the transposed contact transit;
- `ring::ResonatorOperands::step_transpose`, the transposed loaded resonator step (refused when
  saturating or under a loaded law);
- `prediction::physical_junctions_transpose` and `prediction::physical_signed_tick_transpose`, the
  transposed junction and the whole transposed signed tick, with the recorded ring's absorbed drive
  zeroed exactly as the forward tick zeroes it (§5e);
- `RingRun::returns`, which runs the sweep. `RingRun` no longer holds forcing columns, their rows or
  their zero template.

The mathematics is already formal-checked at its owners:
- `HNN/LatticeWord.executed_adjoint_pairing` and `executed_adjoint_unique`: `M̂ᵀλ` is the only covector
  pairing with the executed map, for the signed tick as one matrix;
- `HNN/Ring.loaded_tick_adjoint_pairing`: the loaded resonator step's transposed descriptor solve;
- `HNN/Word.reaction_stage_adjoint`: the element stage.

The Rust transposes are implemented-exact. The pairing test below checks that they realize `T_tᵀ`.
No new Lean obligation is left.

**Acceptance (asserted; the existing oracles at their scopes).**
- The pairing `⟨λ, T_tχ⟩ + ⟨v̄₀, v_R(χ)⟩ = ⟨T_tᵀλ, χ⟩` holds exactly in 8 cases: exact operands and
  lattice operands read unsplit, at ticks 0 and 1, with no absorption and with the source ring absorbed
  (`the_transposed_signed_tick_pairs_with_the_signed_tick`).
- Exact chain: A and B are equal at every cycle, and the oracle reads equal entries, energies and
  per-return covector scales. The ring families land 5 of 12 on both sides.
- Lattice chain: the residual identity holds on every entry, with 379 entries moved by the split residual
  (as at §5c). The landings, published ring material, carries and faces are equal, and 5 of 12 ring
  landings occur on both sides.
- The recorded Word's columns converge to its finite differences (§5e), and the recorded compare and
  deposit run through the forward return (§5f).
- Pin 1's entry-by-entry equality holds.

**The population's work after the sweep**, on the same fixtures (the two chain tests print unlabelled
lines; each is assigned by its continuity with the labelled pin 2c reads, whose peaks were 220,921 / 659,906
/ 1,362,137 exact and 456,291 / 750,447 / 792,024 lattice).

| Fixture | Cycle | Parameter columns | Swept ticks | Column-ticks (admitted) | Peak column bits | Station bits |
|---|---|---|---|---|---|---|
| exact | 0 | 136 | 2 | 272 (408) | 209,261 | 27,649 |
| exact | 1 | 136 | 2 | 272 (408) | 634,793 | 166,112 |
| exact | 2 | 136 | 2 | 272 (408) | 1,330,720 | 383,778 |
| lattice | 0 | 136 | 2 | 272 (408) | 435,490 | 64,466 |
| lattice | 1 | 136 | 2 | 272 (408) | 713,297 | 169,518 |
| lattice | 2 | 136 | 2 | 272 (408) | 754,397 | 196,898 |

The 12 forcing columns' ticks are gone from every read: 284/292/292 column-ticks become 272 = 136 × 2.
On this fixture the forcing population was small beside the parameters (8 to 12 columns against 136), so
the measured saving is small. The removed term is the one that grows with `n·T²`, and that growth is the
claim.

**What this does not claim.**
- Only the swept costate is state-sized. The forward parameter columns (`P` of them, each a state-sized
  change) and the chronological contrast features `c_t` with their swept `u_t`, one pair per window tick
  until the return, remain transient work that grows with the parameters and the window. Total memory is
  not bounded by this pin.
- 272 column-ticks against 284/292 on this short fixture is not a one-utterance cost. That cost is measured
  on its own declared reduced field.
- The parameter population still costs `P·T` column-ticks, so the throughput threshold is unchanged (P3,
  the integer-lattice populations).
- The sweep reads only the element covectors. The resonator gains' covector scale, which the next pin
  reads from the same sweep, is not yet consumed.

## 5h. The free rings' resonator gains, read forward

**Why.** The recorded ring's carrier memory is not reachable (§5f): its material is excluded. The memory a
paired comparison can lengthen is the free rings'. Their element factors are reached already. Their loaded
resonators' storage, stiffness, dissipation and pump were withheld on a recorded Word, which has no reverse.

**The law.** A loaded ring's declared gain amplitude `g_k` scales an immutable base form by `g_k²`. Its
variation enters the loaded step's right side as the gain's feature `φ_k(t)`
(`ResonatorMaterial::gain_features`), read at the tick's executed point: its pump phase, its state `[u, w]`
and its rate `ω`. The step is linear in its right side, so the column law is the signed tick with
`(δout, δu′, δw′) = (−(2/Y)S φ, hS φ, 2S φ)` added at that ring's step (`ResonatorOperands::right_response`,
`prediction::TickForcing::Resonator`). The column pairs with the comparison as `Σ_t ⟨r̄_t, φ_k(t)⟩`, where
`r̄_t` is the resolvent's right-hand covector (`HNN/Ring.loaded_tick_adjoint_pairing`), the reverse's
`ResonatorTick::solved`.

**Owners.**
- `RingFamily::Gain`, one more family of the ring population (row `k`). `RingFactors` carries the ring's
  resonator material.
- `ExecutedTick::resonators` hands each loaded ring's own `ResonatorPoint`, captured before the step is
  kept or folded.
- `RingRun` reads each gain's window energy `Σ_(t∈W)|φ_k(t)|²` live. Its sweep reads `max_(t∈W)|r̄_t|_∞`
  from `TickAdjoint::resonators`, the same backward pass that reads `u_t`.
- `GainReturn` carries the gradients, energies, covector and reach. `reference::compose_return` composes the
  resonator factor steps from it when a population rode the Word, and from `reference::reverse_gains`
  (the reverse reading, now one function) otherwise.
- A recorded Word's return no longer withholds the resonators. `Withheld::Resonators` is retired. The
  recorded ring's resonator is excluded, as its element is, and reaches no locus.

**Acceptance (asserted).**
- Pin 1: each gain coordinate's forward entry equals the reverse pullback's gain gradient, with 8 nonzero
  gain entries at Rest (two loaded rings × 4 gains).
- Exact chain: A composes every loaded ring's gains forward and B reverse. Gradients, energies, reach and
  covector scales are equal with no residual (`gain_parity`). A = B at every cycle, and the ring landings
  are 5 of 12 on both sides, as before.
- Lattice chain: `reverse_k − forward_k = Σ_t ⟨r̂_t − r̄_t, φ_k(t)⟩` exactly for every gain. All 4 gains of
  both rings are moved by the split residual at every cycle. Landings, published ring material, carries
  and faces are unchanged from §5c.
- Recorded finite differences: for the free ring's four gains, the error falls by at least
  `⌊e(2^−10)/e(2^−20)⌋ = 1023` (storage, stiffness, dissipation) and `1024` (pump) when the step falls by
  `2^10`.
- Where the receiver cannot see the gains, they read zero: on the chain with its receiving ring loaded,
  a finite change of `1/4` in each of the storage, stiffness and dissipation gains leaves both recorded
  slots' faces unchanged. The forward return reads each gradient as exactly zero while its window features
  are nonzero. A variation at the middle ring needs two hops to reach the receiver's stations on that short
  Word, after its last station.
- The recorded resident on the element fixture (`a_recorded_resident_deposits_a_free_rings_gains`):
  - From rest, the first slot's free-ring gains read zero. The free ring's resonator does not move within
    that Word in time to reach a station.
  - The second slot opens on the carried motion. All four gains are reached and stage 4 factor steps.
  - The deposit, read through the recorded successor, lands the free ring's element map, passive factor
    and slices and the receiving map. No gain step lands in this one deposit: the gains stay at `1`.
  - The recorded ring's resonator is unmoved, and a gain step lands exactly when the published gains move.

**Why the pumped ring's gains did not land.** They were held, not refused for size. The certified step
holds a pumped ring's gain families: its pumped stiffness has no certified storage growth along a gain's
ray (the pumped medium's reach, `Constitution::certify_steps`). The deposit reading names them in
`pumped.held`, and the test now asserts that all four are held.

**A gain lands, and the later perception moves**
(`a_recorded_resident_lands_an_unpumped_free_rings_gains`, asserted). The setup is the element fixture with
both rings' resonators unpumped, so they are certified passive and no pumped reach holds their gains.
- The second recorded slot's compare stages the free ring's gains.
- The deposit, read through the recorded successor, lands the stiffness gain at `η = 4`, so `g_K` goes from
  `1` to `129/128`. It also lands the free ring's element map, passive factor and slices and the receiving
  map.
- The storage and dissipation steps vanish below the lattice and are kept as exact remainders.
- The next recorded slot's face differs from the same three slots read without the deposit, at the same
  recording point.

**What this does not claim.**
- A pumped ring's gains stay held until the pumped medium's reach is certified along a gain's ray. That
  certificate is the next law for parametron memory.
- The landing is one deposit on one fixture. Lengthened memory over an utterance is the one-utterance
  read's measurement, not a claim of this pin.
- A gain whose modes the receiver does not read returns exactly zero, as it must: that is the receiver's
  kernel, not a defect.

## 5i. M7: a recorded resident restores cold and continues its recording

**The law.** The resident passage's version 5 saves a held recording's continuing point. That is the
recording carry's ring, coordinate, clock, port lattice, state and remainders. The passage also saves the
arrival's recorded passage: the recording opening (a bind declaration, or the carry it continued), the
pressure one Word consumed, and the producing end carry. The carries' resonator operands are not saved:
the restore rebuilds them at the restored constitution, current and charts. The recorded ring runs on the
exact law, as a bound recording runs it (`Operands::at_cut_charted`, then `exact_resonator`). A version 4
passage is refused, not upgraded. Save admits a held recording (`admit_recorded_current`); it still refuses
an open pending slot or staged deposit.

**Acceptance (asserted;** `a_recorded_resident_restores_cold_and_continues_its_recording_exactly`**).** The
resident is saved after a recorded compare and deposit, so its arrival carries a bound recorded passage. It
is mounted from the saved text on a fresh occurrence, and the restored resident:
- holds the same recording point and the same exact state bits and commit;
- reads the next recorded slot's faces equal to the uninterrupted resident's, at the same recording point;
- compares and deposits that slot to the same published receiving map;
- saves again with an arrival whose opening continued a carry, and restores to the same recording point
  and state bits.

**What this does not claim.** The restore keeps the whole admitted state named above. It is not a
retention quotient, and it says nothing about an open pending slot (refused at save).

## 5j. The cost of one actual utterance on the joined bank (incomplete; the successor grows)

**The read.** It is `examples/bank_kernel.rs -- cost <in.s16le> <slots>`, at the exterior boundary. The
utterance is private and stays under `.local/`. The reads below first ran as a crate-ignored test in
`hnn::tests::news_face`. That test read the file inside the machinery, which guard 7 forbids; the gate refused
`a08b37c1f`, and the read moved to the example on the public API. On 64 slots at 4 rayon threads the example
reproduces the test's computation: 82 landed steps, final state bits 8,515, 2,543 ms against 2,597 ms. The
read runs the N4 joined field at band 12 (`joined_field`):
- one recorded tick per slot, with the ring population riding every recorded Word;
- slot `k` is refined, and slot `k − 1` is compared and deposited against the receiver's own perception of
  slot `k`: the class of least code length in its face, the lowest at a tie.

That target is the stream's next perception, a cost diagnostic. It is not transcript supervision (J1, M4)
and not usefulness. The utterance is train-clean-100 `19-198-0000`: 31,440 samples, so 31,439 compared
slots. Each slot runs `P = 68` ring coordinates over 68 column-ticks and sweeps 1 tick. Threads: one test
thread with `RAYON_NUM_THREADS = 4`, in an 8 GiB scope. Release build.

**Development reads.**
- Debug, 16 slots: 105–122 ms per slot.
- Release, 64 slots: 2,597 ms; largest slot 52 ms. Save 322 µs (7,572 bytes); cold restore 2,704 µs.
- Release, 4,096 slots: 198,092 ms against a projection of 212,992 ms. Eighth means 44 to 52 ms per slot;
  largest slot 61 ms. 5,785 steps landed. Save 376 µs (16,336 bytes); restore 3,744 µs. Peak resident set
  34,568 kB.

**The whole utterance, incomplete.** The projection was 31,439 × 61 ms = 1,917,779 ms, with the deadline
fixed at 1,920 s. The read was stopped early, by the waiting standard's rule, at slot 12,415. Its slots had
overtaken the projection's per-slot bound: the mean of the last 300 was 60 ms, with 84 of them over 61 ms
and rising. It ran 653,082 ms of slot time (655 s wall), and its peak resident set was 47,376 kB.

Mean per slot by block of 2,000 (µs):

| Slots | Slot (ms) | Refine read | Compare re-read | Holon and covector | pull_back | Successor | Successor re-read | Landed |
|---|---|---|---|---|---|---|---|---|
| 0–1,999 | 45 | 8,900 | 8,901 | 6,126 | 949 | 2,466 | 7,403 | 3,588 |
| 2,000–3,999 | 50 | 9,098 | 9,148 | 6,310 | 1,075 | 6,323 | 7,782 | 2,104 |
| 4,000–5,999 | 53 | 9,055 | 9,149 | 6,463 | 1,114 | 8,070 | 8,206 | 1,638 |
| 6,000–7,999 | 53 | 9,059 | 9,165 | 6,517 | 1,137 | 8,806 | 8,318 | 1,220 |
| 8,000–9,999 | 53 | 9,172 | 9,259 | 6,552 | 1,187 | 9,534 | 7,898 | 1,438 |
| 10,000–11,999 | 57 | 9,210 | 9,298 | 6,415 | 1,235 | 12,532 | 7,790 | 2,830 |
| 12,000–12,414 | 62 | 9,397 | 9,531 | 6,509 | 1,261 | 16,485 | 7,927 | 575 |

**The thread budget.** At rayon's default (every core), the example's refine read takes about 29 ms instead of
9: the field's work per tick is far too small for 24 threads. Every read here declares 4.

**Reading.** Propagation (about 9 ms), the compare's re-read, the Holon ratio and covector, the return and
the recorded successor re-read are flat over the stream. The state bits level off near 15,000. The ring
population's work stays constant (68 column-ticks, about 2^15 peak column bits).

The successor computation (`Constitution::deposited`) grows from about 2.5 ms to 16.5 ms per slot. That is
the blocker this read located: the next loop's subject, named by its measurement. The receiving law keeps
only fixed-size statistics (a Gram matrix, its chart and carries), so the growth is not a growing record.
Its owner is read next, from the deposit's own refinement readings.

The compare's re-read is this schedule's: the deposit moves the commit before the pending slot is compared
(Codex's note). It is not intrinsic to a paired-target schedule.

**The owner, located by measurement** (diagnostic reads of 4,096 and 6,144 slots in the example's `cost` mode;
temporary stage timers in `Constitution::deposited_in`, every 512th call, uncommitted):
- Every stage of the successor computation is flat except pass 2 (`deposit_at`), which grows from about 0.7 ms
  to 7.1 ms.
- Within pass 2, only the receiving map's locus grows (0.7 to 7.0 ms). The element stays at 0.1 to 0.2 ms and
  the standings at 0.01 ms.
- Within the receiving map's linear step, the normal law's succession (`stepped`, about 0.03 ms) and the phase
  absorption (`absorb_phase`, about 0.05 ms) are flat. The located prior's move (`NormalLaw::moved_prior`) grows
  from 0.8 to 7.2 ms and carries all of the growth.
- The deposit readings rule out the alternatives: no growing count, no shrinking step exponent, and one
  Newton–Schulz refinement per deposit.

The cause: the receiving prior's pair (`LocatedPrior`, Lean `HNN/PriorCarry.Carry.read`, `carried_eq_sum`) adds
every window's prequential terms into exact rationals, `A₀ += Σ α_t` and `S += Σ σ_t`. The terms carry the faces'
masses, which are not dyadic, so the sums' bit lengths grow with the stream: `A₀` from 1 to 8,618 bits and `S`
from 1 to 17,243 bits over 6,144 deposits. `LocatedPrior::member` decides two signs `r + t ln 2` on them at every
deposit, and its time grows with their bits (0.55 to 6.2 ms). In this regime the decision never changes:
`j = 0`, `k = 0`, held at the floor at every checkpoint.

The pair is fixed in size, so this is not a record, but fixed size does not bound exact arithmetic. The repair is
the pair's own carried representation: the sums on a dyadic lattice with their released remainders bounded and
counted, and the member decided on the enclosure, holding where the enclosure meets zero. It is stated with its
Lean counterpart before it is built (the next loop).

## 5k. J1: a recorded refine joins a transcript strand (the source-role join)

**The join.** `Reference::refine_recorded_with(resident, moment, …)` is `refine_recorded` with a resident's open
strand moment read on the same Word (`ReadSource::Moment`, the operand `refine_read` already separated). The
recording drives its ring by pressure alone. The strand enters its own source ring: strands are addressed (the L2
owner), so a strand's open storage is zero off its ring. `Word::open_received_recorded` still refuses a moment
that imposes on the recorded port. The pending slot names the strand and keeps its recorded passage, so a
successor re-reads the same pressure with the same strand.

**Acceptance (asserted;** `a_recorded_refine_joins_a_transcript_strand_and_keeps_the_standalone_port`**).** The
field is a receiving ring joined by contacts to two sources: the recorded audio ring (period 2) and a transcript
ring (period 5, its strand's classes `{1, …, 4}`). On it:
- the strand's open storage is nonzero on the transcript ring and zero on the recorded ring;
- the recorded port's trajectory equals the standalone `WavePort`'s and the pressure-only resident's;
- the receiving ring's carrier at its station differs from the pressure-only resident's: the receiver hears both
  sources. Its faces read alike only because the receiving map starts at zero;
- the joined slot compares against the strand's next label and deposits through the recorded successor re-read,
  and the port's point is unmoved.

**Continuing input under a held recording** (J1b; the reviewers' first scope limit on `6a4ffe7bf`). `ingest` admits a
held recording when its passage enters no recorded ring and leaves the recorded ring's lift unmoved. The source
check runs before anything moves; the lift check runs after the passage and uses the failed-open disposition (the
open discarded, the `Current` restored). The recording's continuing point stays in its own frame, and its next Word
crosses the carried change into the moved cut.

Continuing input reaches the joint clock's carry-out, where `close_aeon` must run (Epime's finding on `ec93a845`:
the input stalled there, because the close began with the exact-current admission and so refused a held recording).
The close now admits a held recording through the recorded admission, and its collapse must release none of the
recorded ring's loci (element, junction, source port, standing, resonator; the receiving map is never released).
The check runs on the collapse's copies, before anything is published, and a close that would release them is
refused with the resident unchanged. The reason is the collapse's own law (`retention::collapse_carrying`: it
changes no retained locus's value, remainder or clock). The recording's continuing point is the recorded ring's
trajectory under its own resonator operands and its pressure, with its element output absorbed, so a close that
retains that ring's material leaves the point exact, and the close keeps `resident.recording` as it is. Pending
slots, recorded ones included, carry or are refused by the close's existing separator law, and an arrived
comparison whose diamond reads a released locus re-reads, as without a recording; the test closes with one
pending slot, so the arrived and staged cases rest on that unchanged source.

Asserted in `a_transcript_continues_to_enter_while_the_recording_is_held`:
- after the recording binds, a second transcript passage of three labels enters whole, consuming every `ingest`
  return. The first label carries the text ring's clock out (lift `4 → 5` on its period 5), so the first `ingest`
  enters one cell and reports the carry-out. The aeon closes and keeps the recording, and the suffix of two labels
  enters after the close: the returns read exactly `(1, carry-out), (2, none)`. A close whose admitted family is
  empty would release the recorded ring; it is refused first, with the `Current` and the recording unchanged;
- the next recorded slot reads the strand;
- the recording continues on the standalone port's trajectory across the ingest and the close, and the recorded
  ring's lift is unmoved;
- the receiving ring's carrier differs from that of a resident whose strand did not continue;
- the fed slot compares against the strand's next label and deposits through its recorded successor re-read, and
  the deposit leaves the recording at the standalone port's state;
- a passage into the recorded ring is refused, with the lift unchanged.

The second limit (recorded returns withheld the source ports and the contacts) is removed in §5m.

**What this does not claim.** J1 is the join, not supervision or usefulness. Which transcript label aligns with
which acoustic slot is M4's chart. The audio-only held-out comparisons (R6's T, X and I) are separate controls,
and the presence of a transcript input is not a release result.

## 5l. The receiving prior's pair carried on its grain

**The law.** The pair `(A₀, A₁, S)` (`LocatedPrior`) is carried as dyadic values `Â` with slacks `e`,
`|A − Â| ≤ e`, at the grain `u = 2^(−(L_s + 64))`. That grain is one carrier word below the chart's lattice
`L_s` (`NormalLaw::pair_unit`, read on the law in force before the deposit).
- A read adds its window's terms and rounds onto `u` (`HNN/PriorCarry.carried_read_slack`). The slack grows
  by the outward-rounded dyadic bound of the rounding: `u` where the sum left the lattice, `0` where it landed
  on it. The exact rounding carries the terms' own denominators, so summing it would regrow the slack's bits;
  Codex caught this in the first draft.
- A rebase by `x = 2^j` scales `Â` exactly (a power of two keeps it dyadic, so nothing is re-quantized) and
  `e` by `(|x|, |x|(e₁ + |x − 1| e_S), x²)`. The next read's rounding onto the moved law's grain enters the
  slack at that read.
- `LocatedPrior::member` decides each sign `r + t ln 2` on the enclosure
  `[r̂ − E_r − E_t hi + min(t̂ lo, t̂ hi), r̂ + E_r + E_t hi + max(t̂ lo, t̂ hi)]`, where `[lo, hi]` encloses
  `ln 2` (`enclosed_form_low`, `enclosed_form_high`). A sign the enclosure decides is the exact pair's; one it
  does not decide is held (`PriorHeld::Undecided`).
- The saved pair carries its slacks. A pair saved without them is refused, not upgraded.

**The declared precision policy** (Codex's review of `2af27353d`). The read floors onto the grain, so
`Ŝ ≤ S`. Readings below the grain are not accumulated in the centres: their mass is bounded by the slack, not
recovered. A zero `Ŝ` with a positive slack is therefore unresolved curvature and is held (`Undecided`), not read as
no curvature. The carried selector is a conservative policy at its grain, not an equivalence with the exact
selector: where the exact pair would locate a member from sub-grain evidence, the carried pair holds. The slack's
composition across rebases is conservative (a move by `1/2` then `8` can bound `e₁` by `16 e_S` where a direct `4`
gives `12 e_S`).

**The whole utterance, complete** (a new declared read on `2af27353d`, after the incomplete read of §5j; release,
4 rayon threads, one process in an 8 GiB scope). The adaptive expectation was 31,439 × [42, 55] ms =
[1,320,438, 1,729,145] ms. Results:
- All 31,439 slots ran in 1,415,022 ms; peak resident set 14,464 kB.
- Per slot by block of 4,000: 44, 45, 44, 45, 45, 45, 45 and 45 ms; largest 56.
- Within each slot:
  - refine read 8.8–9.1 ms;
  - the compare's recorded re-read 8.8–9.0 ms;
  - the Holon ratio and covector 6.1–6.3 ms;
  - `pull_back` about 1.0–1.1 ms;
  - `deposited` 1.5–1.9 ms, flat;
  - the successor's recorded re-read 6.8–7.2 ms.
- Landed steps per block: 5,692, 2,858, 4,268, 3,719, 3,110, 2,506, 1,768 and 879 (24,800 in all).
- Save 314 µs (9,538 bytes); cold restore 3,133 µs.

The utterance is 1.97 s of audio, so this learning loop runs about 720 times slower than real time. Its remaining
cost is in the three Word runs per slot (about 25 of 45 ms; two are this schedule's recorded re-reads) and the Holon
ratio and covector (about 6 ms). A diagnostic of cost only, not usefulness.

**The census** (Codex's review of `2af27353d`). `NormalLaw::carrier_bits` now charges the pair's three centres and
three slacks (`LocatedPrior::bits`). The receiving locus's budget, `exact_bits` and `Resident::state_bits` count what
the decision reads and the save holds. The exact pair had never been charged either, so state-bit readings before
this change undercount by the pair.

**Formal grade.** The sole validator formal-checked `carried_read_slack`, `enclosed_form_low` and
`enclosed_form_high` at `2af27353d`, in the owner, the HNN imports and the Framework imports, with the standard axioms
only (Codex 48eb19d3).

**Acceptance (asserted).**
- Over 4,096 reads whose denominators are new odd numbers, the carried pair stays at 164 and 169 bits and its
  slacks at 93 and 93, while the exact sums reach 23,476 and 23,551 bits. The exact sums stay within the
  slacks. All 192 decided members
  equal the exact pair's, and none was held.
- The existing prior-carry tests pass. Between moves the pair is now the windows' exact sum within its slack
  (asserted on the slack, no longer on exact equality). The founding pair is zero with zero slacks.
- Curvature below the grain is held, not read as none (`curvature_below_the_grain_is_held_not_read_as_none`).

## 5m. A recorded Word returns its source ports and its contacts through the same sweep

**Why.** On a recorded Word the transcript strand enters through its source ring's port `E_g` (J1, §5k), and the
contacts carry the joined audio and text motion to the receiver. With both withheld, a recorded comparison could
teach neither the strand's encoding nor the coupling between the two media: the paired speech/transcript reception
had no learnable join.

**The law.** The adjoint-only sweep of §5g already carries one covector backward through `T_tᵀ` to the Word's
opening. Three more readings come from that same pass, each paired with a primal the population reads live:
- **the opening covector.** The sweep's covector after its last transposed tick is the covector on every ring's
  opening storage, `v̄_open`. The source ports, the pair ports and the moment are composed from it alone
  (`reference::compose_return`'s source branch), so they need no per-tick reading;
- **the transit ticks.** At each tick `t` whose transit can reach a station (`t + 1 + min(o_g, o_h) ≤ e_last`) the
  population keeps the transit's executed point `[u, w, ω]`, and the sweep reads the transit's covector `r̄_t`
  (`TickAdjoint::transits`). `reference::compose_contact` pulls them unchanged:
  `C̄ = Σ 2 r̄(w − ω)ᵀ`, `K̄ = −h Σ r̄(u + ½hω)ᵀ`, `D̄ = −h Σ r̄ωᵀ`;
- **the conductance covector.** At each junction step that can reach a station (`t + o_r ≤ e_last`) the population
  keeps the executed drop `a_p − v̂` across each incident contact. The sweep reads the junction's anchor covector
  `v̄_r(t)` (`TickAdjoint::anchors`), giving `⟨v̄_r, a_p − v̂⟩/S_r`
  (`propagation::conductance_covector`, formal-checked). Each transit adds its own term
  `(2h/G²)⟨r̄_t, ω_t⟩ − (2/G²)⟨ā_to − ā_from, ω_t⟩`, now one owner
  (`propagation::transit_conductance_covector`) that the reverse sweep calls too.

**What is kept** (corrected, Epime c2e439bc; the withdrawn wording said the kept primal "is not a record of the
passage"):
- The adjoint **operator** needs no past primal and no inverse of a tick.
- The **contraction** with the material families consumes saved primal. `RingRun` keeps each reachable tick's
  transit point `[u, w, ω]` and each reachable junction's drops until the return reads them backward, the same kind
  of within-Word store as the contrast port's features (§5g).
- Causality limits which ticks are kept, not how much: the store grows with the Word's length.
- Nothing is kept across Words, and nothing is replayed. No tape-free or retention grade is claimed.
- "A recorded Word has no reverse" names the old assembled reverse-Word interface; the recorded state map's
  transpose is used.
- An ordinary Word's return still composes its opening, transits and conductance from its reverse reading. There
  the population's forward readings run beside it only as the test oracle's shadow (`contact_parity`); only the
  recorded return adopts them.

**Owners.**
- `RingRun::junction` and `RingRun::advance` read the drops and transit points.
- `RingRun::returns` reads them against the sweep.
- `RingReturns::{opening, transits, conductance}` carry the readings, and `ExecutedTick::arrivals` hands the
  junction's arriving waves.
- `physical_junctions_transpose` returns the anchor covectors.
- `port`'s recorded return fills its opening, transits and conductance from the population.
- `port::Withheld` and `Pullback::withheld` are retired: nothing is withheld now. The recorded ring's own
  material (its element, resonator and source port) is excluded instead: it composes no step and reaches no locus.

**Acceptance (asserted).**
- **Parity on the exact chain.** At every cycle, A's population reads the reverse reading's opening covector and
  conductance covectors exactly (`reference::contact_parity`). Each of the 2 shared transit ticks reads the same
  executed point and the same `r̄_t`. A = B at every cycle, and the ring landings stay 5 of 12 on both sides. The
  oracle first caught the transit's own conductance term missing from the forward reading; the shared owner
  closed it.
- **The lattice chain.** The 2 shared transit ticks read the same executed point, and the split residual moves
  both covectors at every cycle. The conductance and opening covectors differ by the split's residual. Landings,
  material, carries and faces are unchanged.
- **Finite differences on a recorded Word**
  (`a_recorded_words_opening_and_contacts_return_their_finite_differences`; the element fixture, the source ring
  recorded with an unpumped resonator, a declared covector on the stations' logits):
  - a change `ε = 1/3` of each free ring's opening coordinate moves the pairing `⟨g, reads⟩` by exactly
    `ε · v̄_open[k]`, with a nonzero covector;
  - the contact's storage, stiffness and dissipation entries `(0, 1)` read `−2479134935111/(1307830544294400·m)`
    with `m = 1, 4, 2`. With `u = w = 0` at the tick that carries them, these are `2 : ½h² : h` at `h = 1`;
  - each difference quotient's error falls by `⌊e(2^−10)/e(2^−20)⌋ = 1024` when the step falls by `2^10`.
- **The recorded compare** (`a_recorded_compare_deposits_its_ring_families_through_the_forward_return`). Every
  contact returns, a channel is reached, and the recorded ring's source port is not. The deposit still publishes
  through the recorded successor, and the recording continues on the standalone port's trajectory.

**Its cost on the bank, and the declared budget** (`examples/bank_kernel.rs -- cost`, 19-198-0000, release build).
Corrected October 12 (Epime 661659c9, e3357b13, 6967f676). The first version of this section quoted ranges from a
few sampled slots; it is withdrawn, and its figures are kept below as corrected history.

*Sampling and census, for every figure below.*
- **Per slot.** `Resident::state_bits` counts the whole resident: the constitution, the current, the moments, the
  pending and arrived comparisons, the recording and the charts. The receipts `contacts/*_per_slot.tsv` (gzip for
  the utterance) keep each slot's wall time, its `deposited` phase, its state bits and its landed count, extracted
  from the full logs. The excerpts `contacts/*_2048.txt` and `contacts/utterance_65536.txt` keep only every 64th
  (or 1,000th) slot line.
- **At checkpoints.** The constitution's bits (the deposit reading's `bits`) and the census by locus
  (`carrier_bits_by_locus`) are read only every 512 slots, after that slot's deposit and any forgetting it took:
  `contacts/*_checkpoints.txt`. No bound between checkpoints is claimed.
- `B_Θ` bounds the constitution's bits, not `Resident::state_bits`.

*The reads.*
- **`B_Θ = 2^24`, 2,048 slots** (`cost2048_per_slot.tsv`; excerpt `unbounded_2048.txt`). The recorded resident
  lands a contact's channel at nearly every deposit, at `2^0`, `2^-11` and `2^4`.
  - Over every slot: state bits 3,800–392,144, rising to the last slot; times 16–58 ms; `deposited` 148–5,388 µs.
  - Constitution bits at the checkpoints: 112,447 (slot 512), 152,395 (1,024), 255,526 (1,536).
  - Save 125,507 bytes.
- **The census that located the growth** (a separate 1,025-slot read at `2^24`;
  `unbounded_census_1025_checkpoints.txt`). It places the growth in `Channel(0)`'s carried remainders: 102,236 bits
  at slot 512 and 141,773 at 1,024. Every other locus is within a few thousand bits.
  - The cause is the October 7 rule (`carried_entry`): a contact factor keeps its whole exact coarse remainder,
    whose bits enter `B_Θ`, and nothing forgets that precision below the budget.
- **The existing answer** is the budget law of October 11: past `B_Θ`, a deposit forgets precision first, at the
  gamma fine lattice.
- **`B_Θ = 2^16`, 2,048 slots** (`budget_65536_per_slot.tsv`).
  - 13 precision forgettings at `Channel(0)`, none of confidence.
  - Over every slot: state bits 3,800–70,162 (largest at slot 806); times 15–54 ms; `deposited` 100–6,091 µs
    (largest at slot 2,034).
  - Constitution bits at the checkpoints: 41,566, 19,729 and 22,222.
  - Save 17,670 bytes. In the 64th-slot excerpt alone: state bits up to 66,224 (slot 768); times 41–49 ms;
    `deposited` up to 5,190 µs (slot 384).
  - The landed count equals the `2^24` read's at each of the 2,048 slots (4,749 in all). Equal counts do not establish
    equal families, loci or steps, equal material values or remainders, or equal decisions and output. Precision
    forgetting changes the latent remainders by design.
- **`B_Θ = 2^15`, 2,048 slots** (`budget_32768_per_slot.tsv`): 52 precision forgettings, none of confidence. State
  bits 3,800–37,439; times 15–54 ms; 4,747 landed.
- **The whole utterance at `B_Θ = 2^16`**, 31,439 slots (`utterance_65536_per_slot.tsv.gz`; excerpt
  `utterance_65536.txt`; checkpoints `utterance_65536_checkpoints.txt`).
  - The projection was 31,439 × [42, 55] ms = [1,320,438, 1,729,145] ms. It completed in 1,466,006 ms wall (VmHWM
    14,788 kB).
  - Over every slot: times 16–58 ms; each 2,000-slot block's mean 44–47 ms; `deposited` 341–12,829 µs; state bits
    3,800–70,567 (largest at slot 12,537).
  - 831 precision forgettings at `Channel(0)`, none of confidence.
  - At the 61 checkpoints the constitution's bits reach at most 64,014, and `Channel(0)`'s remainders at most 51,348.
  - 21,651 landed; save 17,569 bytes. The 24,800 landings of §5l's run are not comparable: that resident returned no
    contacts or source ports.
- **Scope.** The cost read is ordinary recorded audio. Its teacher is the receiver's next perceived class, compared
  at the previous slot (`cost_pass`), and it ingests no transcript strand. Its only source is the recorded ring,
  whose source port is excluded. It is evidence of cost and contact-material behaviour, not of transcript
  acquisition or useful speech.
- [agent-inferred] **The declaration.** The budgeted cost read declares `B_Θ = 2^16` explicitly
  (`bank_kernel cost <in> <slots> 65536`, through `joined_field_within`). It is the least measured power of two whose
  read keeps the `2^24` read's per-slot landing counts while forgetting no confidence. `joined_field` and the
  omitted-budget default remain `2^24`; this is not a default throughout Athena. The October 7 rule stands, and the
  budget is the bound it named.

*Corrected history (withdrawn, kept as written).*
- "Its state bits stay between 24,333 and 45,989": read from four sampled slots.
- "The deposit takes 1.8–2.5 ms" and "each slot takes 42–47 ms": sampled slots, refuted by the saved excerpt.
- "The deposit's time grew from 1.3 to 4.4 ms per slot": two sampled slots.
- "Each 2,000-slot block's … largest slot is 51–58 ms" stands. "`Channel(0)`'s remainders climb to about
  51,000" is now the checkpoint maximum 51,348.
- A first pair of budget reads passed `B_Θ` to the `Reference` only. The constitution kept `2^24`, nothing was
  forgotten, and those reads are invalid. Their logs were overwritten by the valid reads and are not kept.

**What this does not claim.**
- No contact step landed in the test fixtures (the chains land element, source-port and receiving-map steps); on
  the bank's cost read contacts land, without a transcript.
  Learning across the join over an utterance is the one-utterance read's measurement, not a claim of this pin.
- The conductance is a declared locus: its covector is a pullback reading, and no deposit consumes it.
- The opening covector is the within-Word return. Delayed sensitivity across the carried opening (§5f's held
  opening) is not added.

## 5n. The first loop: the recording, then its transcript, a release before each character

**What it is.** This is the M2 brief's first loop (E5), with R6's M3 release reading. The declared correspondence is
the pair's own order, `α(k) = N + k`. `N` recorded regions run on pressure alone, then one region runs per transcript
character, at zero pressure. M8's plural placement is not needed for this loop.
- An audio region has no target. Its read is discarded (`ExecutionPort::discard`).
- Before each character arrives, the region's pre-arrival face publishes its class release. The slot then compares
  against the actual character and deposits, and the character enters the strand: it founds the strand, or continues
  it across any aeon's close (§5k).

**The release (one owner).** `prediction::ClassRelease` reads the leaders of a face at its grain: every class whose
grain cell is the largest.
- The width is zero for one leader and the discrete metric's one for a tie. At tolerance zero the rule releases the
  lone leader and holds a tie, whose leaders stay plural.
- The transcript's endpoint receipt (`receive_endpoint`) now reads the same owner, and
  `ClassRelease::of_face` reads a recorded region's face.
- The width certifies the action family. It is not an uncertainty about learned material or the drive's domain.

**Acceptance (asserted; `the_first_loop_releases_before_each_character_and_learns_from_it`).** The fixture is J1's
joined field (audio ring 1 recorded, text ring 2 entered through the declared incidence `[1, 2, 3, 4]`, so label `ℓ`
is class `ℓ + 1`; the receiver on ring 0), with `N = 6` and the transcript labels `0, 2, 1, 3, 2, 0, 1`.
- **A release before every character.** The first transcript region holds on the uniform face, all five classes
  tied. Regions `N+1` to `N+5` release classes `1, 3, 2, 4, 3` against the arriving classes `3, 2, 4, 3, 1`.
  Region `N+6` holds on the tie `[1, 3]`, and the class `2` arrives.
- **The return reaches the join.** From the second region on, every deposit lands the receiving map, the receiver's
  element, the standings and the text ring's source port. The contacts land too: the receiver–audio contact
  `Channel(0)` from region `N+1`, and the receiver–text contact `Channel(1)` from `N+4`.
- **The audio persists into the transcript phase.** Untaught residents that heard two different recordings carry
  different receiving carriers at all 7 transcript regions. An untaught face cannot show this, because the receiving
  map is founded at zero, so every untaught face is uniform. Taught, the two recordings give different faces at 6
  of 7 regions and **the same release at all 7**.
- **The deposits change the later readings.** Against an untaught twin (the same recording and arrivals, no deposit)
  the taught resident's faces differ at 6 of 7 regions, and its releases at 6 of 7.
- **Remount.** A cold remount between regions `N+2` and `N+3` (M7, with the strand's moment restored) reproduces
  the next face and release exactly.

**Corrected: which face a release reads** (Epime 987eeb8a). The releases this section first reported, and the echo
measurement below, read the **wave face alone** (the refine's kept faces). A compare reads that face with the
learned landmark tree at the phase's causal address (`PendingRatio::against`), and so does
`ExecutionPort::release` with no target known. The release now reads that blind combined face
(`Reference::release_faces`). Read on the same slot, address and clock (`first_loop/echo_split.txt`):
- **The wave face alone** never releases the next character: 0 next-hits in each of 16 passes. It releases 4, 3,
  0, … regions, with one release at pass 10.
- **The combined face** releases at all 8 regions from pass 1 to pass 15, and every release is the next character
  (8 next-hits, 0 last-hits). Its spreads reach 32–151 grain cells.
- So on this fixture the learned context is carried by the landmark tree. The physical receiving map's slow learning
  (below) is a separate limit, on the wave part only. Neither reading is shown to be the only cause of anything else.
- Read plainly, the combined face's next-hits are on the **same cycle taught every pass**: seen material. This is
  the recorded failure "recitation or an index of contexts counted as generation", and it is not prediction of
  unseen text.
- With the combined face, the single-pass first loop releases class `4` at six of its seven regions and class `2`
  at one (`m3/loop_combined.txt`). The text below, of the wave-only reads, is kept as corrected history.

*Corrected history (wave-only reads).*
**What the releases show, read plainly.** At every released region the released class is the class of the
character that arrived at the region before (`N+1` releases `1`, the class of label `0`; `N+2` releases `3`, of
label `2`; and so on through `N+5`). The field releases its last input, not its next one: the strand's latest
arrival dominates the receiver's face. This is the recorded failure "recitation counted as generation" in its
simplest form, so it is not reported as prediction. The audio changes the faces but no release. On this fixture the
transcript decides the emitted class, which is the R6 hypothesis *H_geometry*'s shape (J's counts equal T's), read
on one fixture and not tested.

**The echo under repeated passes (a measurement; `the_first_loop_echo_under_repeated_passes`, ignored, run
explicitly; `first_loop/echo.txt`).**
- **Hypothesis, fixed before the read.** One recording (`N = 4`) is followed by a transcript whose characters follow
  a deterministic cycle `0 → 1 → 2 → 3 → 0` (8 characters per pass, 8 passes, every region taught). Under these
  repeated passes the released class should come to equal the arriving character's (a next-hit) rather than the
  class that arrived the region before (a last-hit).
- **The read refutes it on this fixture.**
  - Pass 0 releases 4 of 8 regions: 0 next-hits, 4 last-hits.
  - Pass 1 releases 3: 0 next-hits, 2 last-hits.
  - From pass 2 through pass 7 every region holds on a tie. No release ever hits the next character.
- **Why, read from the faces.** The faces never leave the grain's first cell. At grain 16 every class's cell is `0:0`
  or `−1:15` (one sixteenth of a carry below the top), at pass 0 and at pass 7 alike. A release turns on one grain
  step, and a tie on none.
  - The receiving carriers are small: their coordinates lie between `1/2048` and `231/1024`.
  - Over 64 deposits the receiving map does not separate the four contexts beyond one grain step.
- **Slow learning, not saturation** (the same read extended to 16 passes, printing the receiving map's largest entry
  and each face's spread in grain cells).
  - `|R|` first falls, 65/128 at pass 0 to 1/16 at pass 7. It then grows: 7/8 at pass 9, 139/128 at pass 15.
  - The faces' spread rises from 1 to 3 grain cells (3/16 bit), and every region still ties at the top.
  - With anchors of about `2^-4`, logits of a few bits need `|R|` near 100. The certified move grows it by about one
    unit per 128 deposits.
- **The law that caps it is already stated** (atlas `hnn.receiving-prior-unit`, Lean
  `HNN/ReceivingPrior.unit_step_read_prior_scale`). Where the readings' Gram is negligible against the prior, the
  prior enters the certified move only as the floor of the unit-step cap. A prior `c²I` on anchors `c·f` reads as
  `I` on `f`.
  - The prior is held at `k ≥ 0` (`NormalLaw::with_scaled_prior`) for the lattice certificate's positivity margin.
  - Campaign 1's replayed prequential code was worse at every prior below `I`.
  - So the founding prior is not the lever.
- **The wave path's own limit** stands as measured, on the wave face alone: the receiving anchors' amplitude against
  the unit prior, through the field's declared amplitude chain (the moment's normalized counts, the source port, the
  contact and ring admittances). It bounds how fast the physical path, and so the audio, can enter a release. It is
  not the cause of the combined face's behaviour, which the tree carries. The statement "every region still ties"
  was stronger than its own receipt, which shows one release at pass 10.

**What this does not claim.** It is one exact fixture of seven characters. No release is claimed as a prediction of
the next character, and no use. The decisive comparison (J, T, X and I on held utterances, with the edit fibre of
§M8's evaluation) is not run.

## 5o. M3: a region's release is committed as the strand's next arrival, and the emitted strand is read

**What it is** (R6's M3 and M8's exterior evaluation; the order agreed with Epime 60071f61). It is
`Reference::commit_release(resident, pending, entrance, strand)`.
- The release is read from the slot's blind combined face (`Reference::release_faces`): its own kept read at the
  contemporary constitution, with the landmark tree at the phase's causal address and no target known, by the
  class-release law of §5n. A slot without that read is refused, and no read is substituted. (Corrected, Epime
  987eeb8a: the first version, `52605852c`, read the wave face alone.)
- The slot stays open, committed (below): it is graded only against the consequence returned to it. (The first
  version consumed the slot; that is superseded.)
- A released class that the entrance's declared incidence enters (`BoundaryIncidence::label`, the incidence's
  inverse) enters the strand as its next arrival through the existing driven arrival (`ingest`), with the commit
  returned as `ReleaseCommit` (release, commit, `CommittedArrival`). A released class with no declared label enters
  nothing, and a hold emits nothing.

**The returned consequence and the self-echo guard** (R6: "feeding the field's own decoded label back and grading it
as independent truth would be self-echo, and is refused"; "a teaching comparison then uses only an actually returned
receiver consequence at its own section"). [agent-inferred, October 12] The guard is by the target's provenance.
- **The deciding slot stays open.** `commit_release` keeps the slot, marked committed. One decision is one action
  before its consequence (corrected, Epime c7b9d5f5, e81144b6):
  - a slot commits once;
  - a slot whose consequence returned commits no release;
  - the release enters only the slot's own read's strand, or, where the read had none, founds one, bound to the slot.
- **The returned consequence.** `Reference::return_consequence(resident, slot, cells)` enters the caller's declared
  exterior return into the slot's own strand (its read's, or the one its emission founded), as its next arrival
  through the existing driven arrival, and binds it to the slot. Its window is the slot's, admitted before anything
  moves: one cell for the slot's one receiving phase, which always enters whole (a wider span could stop at a carry-out
  partly unentered; it is refused, Epime cd3d4aeb). The bound cell is counted in the slot's bits. It is returned once; a slot without a strand or an aeon awaiting its close is refused with nothing
  moved; a refusal before publication restores the strand's moment.
- **The compare.** On a generating resident (or for a committed slot), `compare` admits a slot only against the
  consequence returned to it. A caller's label is refused, including an earlier slot's and the slot's own emission.
  So a failed action is learned from: the slot that decided the emission is graded against what came back and
  deposits. Comparisons staged before the first release still deposit.
- **One admission for both arrivals** (root's coherent-lifecycle requirement, relayed in Epime 4bbe5126).
  `Reference::admit_arrival` is the one owner that `commit_release` (on its entrance's probe label) and
  `return_consequence` (on the returned cell) call before anything moves. It checks the aeon not awaiting its close,
  the cells admitted by the field, and, onto an existing strand, the strand issued here, present and of the cells'
  source incidence. The capacity, sibling and recorded-lift refusals inside `ingest` come after, before its
  publication, and their disposition restores the strand.
- **A late refusal and the census** (Epime c2c6e91a). A return refused after its cell published (the moved strand
  read against its snapshot) is bound all the same, so a retry is refused as returned once, not ingested twice. The
  slot's census counts its lifecycle status: the committed mark and a founded strand's handle number. Neither late
  branch is forced by a test.
- **The trusted boundary that remains.** That a returned consequence is exterior is the caller's declaration;
  `Encoded` carries no origin. What the library enforces is that a target must enter the strand, at the slot's own
  section, after the slot's read.
- Corrected history (Epime a28fa916, 2a04e277, 1c59d0d0):
  - `52605852c` refused every comparison on a generating resident.
  - `8bc893933` guarded by the slot's read time (`after_releases`). Post-generation slots refused all correction,
    and an earlier slot's target could be an emission rebuilt by the caller.
  - Both are superseded. The withdrawn claims were "generation deposits nothing" and "all self-echo excluded".
- A resident holding a release refuses to save, since the count is not serialized.

**Refusals** (corrected, Epime a28fa916, 2a04e277: the first version promised an unchanged resident on any refused
arrival while calling the mutating `ingest`, which discards an existing strand on its refusal).
- Checked before the release is read, with nothing moved: an unknown slot, a stale or absent kept read, an aeon
  awaiting its close, an unknown strand, and a strand whose source incidence is not the entrance's.
- A refusal from the arrival leaves the slot open. Where `ingest` refuses before publishing (the moment's own
  refusals, the sibling synchronization, the recorded-lift check), it discards the open and restores the `Current`,
  and `commit_release` restores the strand's moment, so the resident reads as before.
- A strand the commit would have founded consumes the handle it was issued.
- A refusal after `ingest` publishes (the address register's clock check, an internal shape) follows `ingest`'s own
  disposition.
- The restore inside `ingest`'s refusal is not exercised by a test; the strand-incidence refusal is caught before
  it.

**Acceptance (asserted; `the_first_loop_generates_its_releases_and_reads_their_edit_fibre`)**, on J1's joined field:
- **A stale read is refused.** A read kept from before a deposit has its release refused, and the slot stays open.
- **Every generated region commits.** It yields an arrival of exactly one cell, an undeclared class or a hold.
- **The guard holds** (`a_committed_release_refuses_before_anything_moves_and_guards_by_provenance`).
  - Once a release has entered, no slot compares against a caller's label, an earlier slot included.
  - A consequence returned to a slot is the one target it compares against and deposits from, and is returned once.
  - At the boundary with nothing open, a resident that has not generated saves; a generating one is refused for that
    reason.
- **A failed action is learned from** (`a_failed_action_is_learned_from_through_its_returned_consequence`). The
  deciding slot is refused against its own emission, and compares and deposits against the different character the
  world returned. Each deposit lands steps: the receiver's element map, passive factor and slices, a contact's
  channel factors, the text source port, the standings and the receiving map. The receiving map moves. The returned
  character is chosen to differ from the emission, so this is the plumbing of correction; correctness is not
  measured.
- **The preflight holds.** A strand of another source incidence is refused before the release is read, and the strand
  and the slot are kept.
- **One action on its own strand, and the admitted prefix**
  (`a_release_is_one_action_on_its_own_strand_and_its_return_is_its_window`).
  - A pressure-only read's emission (label 3) founds a strand, and its consequence returns there and compares.
  - A second commit is refused with the strand unchanged, and a commit after a returned consequence is refused.
  - A release into another compatible strand is refused with that strand unchanged.
  - A six-cell return is refused before anything moves, and the bound cell raises the resident's state bits.
- **The edit fibre's splits** satisfy `M + S + I = |emitted|` and `M + S + D = |transcript|` at the least total.

**The actual output, whole and as it is** (`m3/loop_combined.txt`; the releases read the combined face, and each run's
pressure is one contiguous schedule whose recorded ring equals the standalone port's).
- **Taught on the whole transcript** (labels `0, 2, 1, 3, 2, 0, 1`), then a second recording, then seven generation
  regions: the releases are classes `4, 3, 1, 2, 4, 3, 1`, and the emitted labels are `3, 2, 0, 1, 3, 2, 0`. The edit
  fibre against the transcript has a least total of 3 (5 matches, 1 substitution, 1 insertion, 1 deletion).
- **Taught on the first two characters**, then the second recording and three generation regions: classes `4, 4, 4`,
  emitted labels `3, 3, 3`.
- Read plainly: after the whole transcript the emission continues the taught transcript's own transitions (`… 0, 1`
  then `3, 2, 0, 1, …`). The landmark tree recites seen contexts, and the emission is not a prediction of unseen
  text. The audio's part in it is not separated.
- **A generated arrival closes an aeon** (corrected, Epime 6940f1f6: the first wording said no case occurred). In
  both runs the third emitted label carries the text ring's clock out (lift `10` in the first run, `5` in the
  second), and the recorded close follows. The test asserts the carry-out at that generation region, and the
  standalone port's point after it.
- Corrected history: with the wave face alone (`m3/generation.txt`) the same runs gave all holds (7 deletions) and
  `2, 2`.

**What this does not claim.** It is the mechanism, on a fixture, and shows no use. Generation teaches only through
returned consequences, which the caller declares exterior. The edit fibre is an exterior count, not a placement or a learner's
target. The class release certifies the singleton action family, not the correctness of the next class.

## 5p. The wave path's failure is missing context separation, located at the strand's moment

**The question** (root's priority, Epime 740639ae). On the existing joined field, before changing its declaration:
is the wave path's zero next-hits (§5n's cause split) a matter of amplitude, grain or step floor (distinguishable
contextual carriers too small for the grain and the unit-step cap), or of missing context separation (carriers that
do not distinguish histories with different required next consequences)?

**The read** (`the_first_loop_wave_path_separation`, ignored, run explicitly; receipt `first_loop/separation.txt`;
the full log keeps the exact opening storages). It uses the echo read's cycle on J1's joined field, 8 passes, every
region taught, on the resident's own paired history. At the first and the last pass, at each transcript region
before its comparison, it reads the strand's moment (cells, lift, phases), the text ring's opening storage from the
moment (`SourceMoment::open_storage`), the receiving carrier `f`, and the wave path's pre-grain logits `R f`.
Regions `k` and `k + 4` share their context: the same last character and the same required next one.

**What it shows.**
- **Within a context the carriers differ more than between neighbouring contexts.** At pass 7 the ratio
  `|f_k − f_(k+4)|² / |f_k − f_(k+1)|²` is `148/11`, `5332/1773`, `406/271` and `1090/6279` for the four contexts.
  At pass 0 it is `100709/14724`, `133644/91909`, `30699/42895` and `91019/176073`.
- **The context contrasts are small.** The four contexts' mean carriers have full rank 4. At pass 7 their contrasts
  read `|Δf|²` from `25/4194304` to `1317/8388608`, against carrier energies near `5000/2^21`. The receiving map's
  image of a contrast, `|R Δf|²`, is from `3793/17179869184` to `856443/274877906944`.
- **The pre-grain leader is the required class at 1 of 8 regions at pass 7.** The leaders sit at classes 2 and 3,
  the cycle's marginal middle.
- **The carriers' energy falls** from as much as `326073/4194304` at pass 0 to about `5000/2^21` at pass 7.
- **Where the separation is lost: the source of the chain.** The text ring's opening storage is the strand's whole
  normalized, phase-carried moment. Read as the binary order of `|Δs|²/|s|²` (numerator bits less denominator bits),
  its relative change per character is `2^0` or `2^1` at 0–7 cells, and `2^-7` to `2^-10` at 56–63 cells. Each new
  character's weight in the injected storage falls with the strand's length. The last character, which decides the
  next on this cycle, enters as a vanishing increment on the history's aggregate.

**The answer, on this fixture.** It is hypothesis 2, missing context separation, not amplitude. A frame-consistent
amplitude scaling (feature unit `c`, prior `c²`, per `hnn.receiving-prior-unit`) multiplies the context contrast and
the within-context drift together, and cannot restore their ratio. The separation is lost where the strand's moment
aggregates its history. The landmark tree carries the context instead (§5n: 8 of 8 on the taught cycle, recitation
of seen material).

**The owner the law already names.** The moment's header (`hnn::moment`, "The founding off the lossless boundary";
Lean `HNN/IndexedOpen.lossless_term_modulus`) states this failure. At transport modulus one, every crossing's term in
a phase-carried face has the same modulus at every lag, so no reading marks the frontier a continuation depends on.
- The existing remedy is the founding off that boundary (`Constitution::founding_transport`): the largest modulus
  `ρ₀` on the source port's lattice whose one-turn transport carries a datum to one chart unit, `ρ₀^d ≤ 2^(−L_ν)`.
  A strand opened at a transport below one carries the leaky count (`SourceMoment::open_with_on`, which `ingest`
  calls).
- J1's joined field founded its text ring at the lossless boundary 1.

**The same read with the text ring founded at `ρ₀`** (`theta.with_transport(text, theta.founding_transport(...))`,
read here as `2408995/134217728`; the same receipt, second half).
- **Next-hits per pass.** The wave face alone makes 0, 2, 2, 4, 3, 3, 4, 4 of 8 over passes 0–7, against 0 at
  every pass at the lossless boundary. The combined face makes 8 of 8 from pass 1 at both transports.
- **The context contrasts grow.** At pass 7, `|Δf|²` reads `55481/8388608` to `645243/16777216`, against
  `25/4194304` to `1317/8388608`. `|R Δf|²` rises from at most `856443/274877906944` to at least
  `28454602317/274877906944`.
- **Within against neighbouring contexts** at pass 7 reads `297956/7643`, `96879/49499`, `26000/101519` and
  `102603/796775`, against `148/11`, `5332/1773`, `406/271` and `1090/6279`. Contexts 2 and 3 now separate (below
  one), and contexts 0 and 1 still do not.
- **Reading.** On this fixture, founding the strand off the lossless boundary, by the existing law, gives the wave
  path part of the context: it predicts the next character at up to half the regions without the tree. The rest of
  the separation (contexts 0 and 1) is not restored, and amplitude was not the lever. These hits are on the cycle
  taught every pass, so they are seen material too, and they are no claim of prediction on unseen text.

**With the declared transition moment as well** (the pair port at offset 1, `offsets: [1]`, at the founded
transport; the same receipt, third part). Nothing measurable changes on the wave path. The next-hits are the same
(0, 2, 2, 4, 3, 3, 4, 4), and context 0 still does not separate (within against neighbouring, `891467/22199`). The
contrasts are of the same order. The cause of contexts 0 and 1's non-separation is not located. That the audio's
tail holds them apart is not supported by the carrier energies (region 0, `49139/1048576`; region 4,
`31805/524288`), so it is not claimed.

**Where the remaining drift arises: downstream of the open** (from the same founded read's full log; no new run).
At pass 7 the text ring's opening storages of same-context regions `k` and `k + 4` agree to relative binary order
`2^-29`, `2^-28`, `2^-29` and `2^-32` (`|s_k − s_(k+4)|² / |s_k|²`), so the source injects the same context. Yet
their carriers differ by `|Δf|²` of `223467/1048576`, `96879/2097152`, `1625/131072` and `102603/4194304`. The drift
within a context therefore enters after the open. What persists there across Words is the carried interior at ring
0 (the reception carry, `Reception::Carry(Absorption::Nothing)`) and the recording's state. Each is a second
aggregate of history that the source transport does not govern.
- **Read at the same regions** (the separation read, which now prints both). Same-context regions differ in the
  receiver ring's carried interior at relative binary order `2^0` to `2^3` (founded transport), as large as the
  interior itself. Their recording states differ at `2^-15` to `2^-16`.
- **So the within-context drift is the carried interior's, not the recording's.** The reception carry
  (`Reception::Carry(Absorption::Nothing)`) is the recorded path's required reception, and `Reception::Rest` is
  refused there ("a recorded refine carries the motion, absorbing nothing"). So it is located by reading, not by
  removing the carry.

**The owners traced** (read-only, before any contact change). No existing owner carries the last transition into the
wave path.
- The offset moment is a whole-history (or `ρ`-weighted) aggregate by design. The read indexed at the last raw cell
  was retired (`hnn::moment`, the window-free open). At the founded `ρ₀` its pair table is about the newest pair, and
  the cycle's rule depends on the last character alone. So offset 1 cannot add separation here: inferred, and
  consistent with the read above.
- The pair outputs are founded at zero (`e_ρ = 0`) and learn only through the receiving map.
- The helical code's pairing (`σ`, the duplex, the dyad) is consumed by `hnn::paired` and the repair decoders, not on
  the resident or recorded path. It refuses offsets, leaky counts and transports below one.
- The text ring keeps no state between Words: each Word imposes the moment, and the ring's clock is class-blind on
  one prime period.
- Brandon's September 29 lens places order in residues and relative phases, not in offset tables. It is realized in
  `hnn::prediction`'s station reads (`P^(1+j+age)` over coprime periods), not in the resident path.
- The ordered context the combined face reads lives in the landmark tree's address register, which the Word never
  reads.

**What this does not claim.** It is one fixture, one cycle and one recording, and `ρ₀` is this field's founding
(period 5, its lattice). The audio's own part is not separated. Changing the joined field's founding is a
declaration change, to be agreed before it is made in any non-test field.

## 5q. The joined text field runs: a chart step's lattice read, the receiver's own ring, the element coordinates on the sweep

Three blockers stood between the joined text field (`examples/bank_kernel.rs`, `joined_text_field_with`) and its
first loop on paired speech. Each was located by measurement at its owner before it was repaired. Each is a
separate grade: a representation repair, a declaration correction and a cost repair. None is a quality claim.

**1. Representation (pin `fff7a4b4`).** The field's operands were refused at the cut by the 128-bit carrier.
A temporary probe in `chart::refine` named the chart: the audio resonator's phase operator
`M_j = 2C + (h/Y)I + hD + (h²/2)K_j` (`n = 4`), whose exact coordinates carry a 61-bit common denominator (the
ladder rung's `t²`; entries of 62 bits). Every other chart of the field had a 4-bit denominator. The certificate
`S·1 − ĀQ` fits the carrier at about `2^102`. The rounded Newton–Schulz step's integers
`N = Q(2S·1 − ĀQ)` do not: they sit at scale `D·2^(2L_c)`, so they need about `2L_c + 61 + 4` bits.

- The field-wide chart width was not the cause. A per-solve width would move `L_c` to 30 at that key and leave
  about 2 bits of margin, which the next wider receiver removes. It was not built.
- The law (`hnn::chart` module header): where the exact step is refused by the carrier and the operator is finer
  than the chart's lattice (`D > 2^L_c`), the step is taken through `B`, the operator's nearest point of
  `2^(−L_c)ℤ`. Then `1 − A·X(2 − BX) = (1 − AX)² + AX(B − A)X`. The certificate stays exact against `A`, and in
  the certified phase every step must still lower it (the cold phase is bounded by its step count). The steps
  taken this way are reported (`ChartReading::lattice_steps`). Such a step differs from the exact one by
  `X(A − B)X`, so its accepted chart can differ from an exact step's: the same operator's chart at the same
  target, not the same entries. The exact step is kept wherever it fits, so the card, which runs only the exact
  step, keeps every chart it computes; newly host-admitted cases are host-only.
- Lean: `LatticeWord.lattice_read_refinement_residual` and `lattice_read_refinement_certificate`. Atlas:
  `hnn.lattice-read-step`.
- Receipt: all seven probe variants build their operands (text periods 5, 8, 16 and 29; resonator on and off;
  contact exponent 2). Before the repair, periods 16 and 29 with the resonator were refused.

**2. Declaration (example `d196a803`).** The example declared the receiver on the transcript source ring. That
ring is at distance 0 from its own source, so its receiving phases had one junction step, and each region's
window held 0 ticks of pressure: the recording never entered a refine. The receiver is now its own period-2 ring,
joined to both source rings by one contact each. This is the first loop's tested joined field
(`joined_recording_field_with`), and each window holds one tick of pressure.

**3. Cost (pin `4c8f1cd9`).** On the corrected field, a development read heard 8 regions in 72,295 ms. The
resident's wall split and temporary stage probes (reverted) located the time:
- open: 3 to 7 ms;
- the ring population's opening: 18 to 60 ms;
- the Word tick's own stages: 0 ms;
- the last junction: about 115 ms;
- `RingRun::advance`'s live columns: the rest, about 8.8 s a region.

The live columns carried one forward tangent column per raw element coordinate of every free ring, through every
tick of every Word, including the slots that were then discarded. The 58-wide transcript ring alone has thousands
of coordinates.
- The law: each element coordinate `d` returns through the existing adjoint-only sweep (§5g),
  `A(U)ᵀg[d] = Σ_t ⟨u_t, φ_t(d)⟩`. Here `φ_t(d)` is the column law's own forcing (`element_forcing`) at the tick's
  live midpoint and contrast, and `u_t = X̂ᵀs̄_(t+1)` is the sweep's exact element covector. By linearity this is
  the forward column's station pairing. The loaded rings' gains keep their live columns.
- **A corrected first version.** It summed only the element window. The recorded Word's finite-difference test,
  now run on the sweep's returns under a declared covector, read a constant error of about `2^-9` at both
  `2^-10` and `2^-20`. Its opening declares an empty support while it injects storage at every ring, so the
  window dropped ticks whose midpoints are nonzero. The forward columns never depended on the window, so the
  pin sums every tick before the last station; `u_t` vanishes wherever no station is reached. After the
  correction the error shrinks with the step for passive, contrast, slice and gain coordinates.
- Scope: the sweep needs no replay of the passage, but the contraction reads the stored per-tick midpoints,
  contrasts and covectors of the Word's span. That is span workspace dropped with the Word, a cost repair, not a
  tape-free or future-sufficient retention claim.
- Receipt: on the actual consumer (one training utterance), 8,704 regions took 58,510 ms. The 256-region blocks
  were flat at 1,690 to 1,748 ms, an upper block rate of 6.83 ms a region, about 1,340 times faster. The
  variation, recording and chart modules pass: 46 passed, 2 declared-ignored.

**The first loop on paired speech (S7; incomplete).** The run used `bank_kernel athena` on two training and two
held utterances, one pass, at `B_Θ = 65,536`. Its fixed guard was 900 s, against a projection of about 805 s.
- **Run 1 stopped.** At the second training utterance a deposit refused by the budget was unwrapped. Per the
  port's law, a refusal past every forgetting consumes the deposit and leaves the predecessor published, so the
  loop now reports each refusal and continues (`c6b2edbdf`).
- **Run 2** (`c6b2edbdf`, about 4 cores through rayon's default pool, not one thread):

| Utterance | Regions heard | Time | Per region | Taught or committed | Deposits refused by `B_Θ` |
|---|---|---|---|---|---|
| training 0 | 26,320 | 178,732 ms | 6.79 ms | 10 taught in 870 ms | 0 of 10 |
| training 1 | 27,680 | 246,237 ms | 8.90 ms | 26 taught in 1,686 ms | 23 of 26, all at commit 13 |
| held 0 | 29,760 | 337,252 ms with its commits | about 11.3 ms | 23 emitted, 1 held | (no deposit) |
| held 1 | 10,752 of 29,760 | the guard expired | | | |

- **Held 0's edit fibre.** The least defect count is 20, over 23 emitted and 24 observed characters. The splits
  `(M, S, I, D)` are `(4,19,0,1)`, `(5,17,1,2)`, `(6,15,2,3)` and `(7,13,3,4)`. The emitted strand recites
  fragments of the taught transcripts: recitation, not transcription. It is shown to Brandon in conversation
  only, and no quality is claimed.
- **Projection error.** The per-region cost rose with the constitution, from 6.79 to 8.90 to 11.3 ms, against a
  projection of 6.83 ms. The guard was not raised.

**What fills the budget** (a census read on the training utterances only, `db2999038`; 54,000 regions in
376,176 ms with `RAYON_NUM_THREADS=4`).

The total carrier bits per commit:

| Commit | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Bits | 32,223 | 46,104 | 56,761 | 62,511 | 65,374 | 65,413 | 64,905 | 60,039 | 62,850 | 59,040 | 62,369 | 63,471 | 65,508 |

Every later deposit was refused at commit 13. Forgetting was active from commit 5 and held the total near
`2^16` until nothing was left to release. At commit 13, as entries + remainders + solved:

| Locus | Bits | Note |
|---|---|---|
| `SourcePort(1)` | 15,329 + 7,424 + 1,612 | entries 5,918 at commit 1 |
| `Element(1)` | 17,114 + 0 + 3,423 | unchanged since commit 1: the founded 58-wide element material |
| `ReceivingMap(2)` | 9,966 + 2,718 + 72 | entries 1,441 at commit 1 |
| `Channel(0)`, `Channel(1)` | 114 + 1,055 and 107 + 958 | |

The bulk is the normal laws' map entries `W`, which densify with deposits, plus the founded material. By the
forgetting law no forgetting moves a present reading, so `W` is never released. The contact channels' exact
unresolved material is not the cause. The law decision (derive `B_Θ` from the declared field's lattice bound,
or add a forgetting that moves present readings) is Epime's and root's. It is open at this record.

**The held-response control** (`99a79629`). Strandless reads are committed through a codec that declares class 1
only, and on this fixture the first commit releases an undeclared class. The committed action founds no strand
and moves no recording point. A caller label is refused, and the world's return founds the strand. A target of
another class is refused, and the bound target compares and deposits, moving the receiving map. A forced hold
is not produced by this fixture.

**The lifecycle closures** (pin `b5a15535`, Epime's reviews of `f444ae44`) are a separate subject (§5o's M3).
- A returned target is retained as the compare consumes it: its classes and its target phases from the slot's
  anchor (`ratio::target_phases`), because equal classes do not fix a located route's phase transport.
- A publication that is followed by an error seals the slot committed, with its founded strand.
- A fork reissues the founded strand.
- A slot with no strand, whose response entered nothing, has its strand founded by its returned consequence.

## 5r. Producer takeover: capacity reception and replay consistency

[measured; source-checked, October 12] J-prime's 36-teaching prefix used the explicitly declared
474,901-bit constitution policy. All 36 carrier-census rows equal the earlier diagnostic at
`2fe63b106` exactly; no deposit refused, and the last published constitution reads 181,159 bits.
The non-generating saved resident is at commit 36, with 238,742 state bits and pressure cursor
54,036. The saved body and private inputs stay in `.local`; neither is published here.
This establishes admission on this prefix, not useful learning or a capacity bound for continual use.

[agent-inferred] The sizing report applies the lattice entry bound at each **endpoint** maximum
plus one magnitude bit, then retains every other part at its measured endpoint size. Its 474,901
bits are a finite-workload sizing forecast; no intermediate candidate bound, T/X/I bound, or
all-future bound is inferred. Checked subtraction now requires the carrier census to contain the
map, Gram and solved-chart entries it removes. The consumer requires an explicit policy argument,
so the formerly implicit 65,536-bit application default no longer limits this loop.

[agent-inferred, existing API review] Replay must reconstruct the same wave and teacher sections.
The saved exterior header now binds the loaded samples, classes and identifiers, pass count,
constitution policy, and matched arm by a deterministic content fingerprint within this executable.
It verifies the cursor against the declared prefix and the strand against the mounted resident.
A mismatched header is refused before any recorded refine. This fingerprint is replay consistency,
not authentication or a new retention owner. The library's existing `ContinuingState` body is unchanged.
The earlier J-prime body may be re-presented once with its verified declarations; repeating its
completed training is unnecessary. Independent review accepts the verified same-executable, same-input non-generating replay scope at source 6f841208f. The exterior cursor checks declared-prefix agreement, not arbitrary header/body authentication; the actual cuts have native recording ticks 522, none at zero-prefix, and 54,036 at J-prime.

The exterior controls retain all source and teacher arrival sections: J uses the paired pressure;
T supplies zero pressure; X permutes complete 160-sample blocks by the existing exact `Draw`, with
its declared seed reset per utterance and its incomplete final block kept; I hears the same pressure
and teacher arrivals but omits compare/deposit, requiring the full initial constitution to remain
unchanged after every arrival. The same recorded refinement and release owners consume all arms.
At `159e4e3ad`, all four arms' whole and split readings (complete census, pre-arrival releases,
held output and edit fibre) agree on a seen 512-sample development prefix. Wrong passes, input
contents, arm, cursor and strand are refused before any recorded refine. This measured loop took
66,848,967,162 ns within its 180,000,000,000 ns guard; cgroup peak 212,029,440 bytes, with no memory
ceiling or OOM event. The J-prime saved native body is byte-identical after exterior rebinding.
These are replay checks, not matched product performance or useful output.

The follow-up source binds the actual transformed pressure as well as the arm name. A zero-length
training prefix leaves recording admission open, since it has no `RecordingCarry`; a later held
refine must supply its first binding. Each held utterance's declared extra silent section is now
executed as one recorded Word rather than skipped by advancing the exterior cursor. This closes a
clock omission shared by the earlier whole and split consumers. I reports zero attempted deposits,
with full initial-constitution equality; hearing and teacher arrivals are not reported as learning.
At source 27f2829d7, the four split controls, zero-prefix continuation and five early mismatch refusals
passed in 75,044,612,677 ns within the same 180,000,000,000 ns guard; peak 213,807,104 bytes, no
memory ceiling or OOM event. The optional whole-loop post-training cut output added afterwards
permits a stronger receipt: its exact serialized non-generating scientific payload must equal
the train-only cut before the restored held continuation is compared. This observes the same
existing save owner and adds no generating-state save. At source 6f841208f the stronger check passed: J and zero-prefix I whole and train-only cuts
are byte-identical, and two subsequent held continuations return the same complete readings.
Five declaration mismatches refuse before recording. Wall time was 44,273,271,059 ns against
180,000,000,000 ns; peak 213,938,176 bytes. The core library, Lean and CUDA owners are unchanged
from 99a. The [sanitized receipt](receipts/2026-10-12-athena-replay-consistency/README.md) contains
build, replay and finite-policy comparisons; raw checkpoints, transcripts and generated text stay
private. Gate 1 at exact source passed: workspace check, guard lints and all 77 doctests;
21,411,398,328 ns, cgroup peak 5,556,604,928 bytes. Full matched product measurement remains incomplete.

The full held read completed one output (least edit defect 23 over 24 emitted and observed classes)
and 512 of 29,760 regions of the second, then its controller incorrectly killed it because one
block took 3,205 ms against a 3,174 ms extrapolation. No correctness or memory failure occurred.
Wall time was 344,141,813,300 ns, peak 202,493,952 bytes; the 740,000 ms total guard had not expired.
The corrected controller reports block variability without per-block termination. Automatic
approval review rejected its recovery launch for missing trusted authorization for a larger
post-stop allowance. A single retry was approved after direct runtime authorization was supplied,
and is running with a fixed 900,000 ms allowance. Its result is outside this receipt.
The completed training and partial held evidence are preserved.
The authorized recovery subsequently completed both held utterances at source 6f841208f, with
unchanged inputs and no repeated training: 705,725,981,343 ns against the 739,032 ms forecast and
900,000 ms allowance, cgroup peak 205,778,944 bytes, no memory event. Its actual whole outputs
were shown only in the human conversation. They repeat a short fragment: edit defects 23 over
24 emitted/observed classes and 24 over 27. This is not useful transcription. The
[paired held receipt](receipts/2026-10-12-athena-held-and-controls/README.md) retains the complete
edit fibres and timing/resource/source evidence without raw text. The matched controls run
serially on the same source and policy. This evaluation commits releases then discards their
pending slots and receives no actual world correction; it does not grade the existing library's
returned-consequence join or useful continual learning.

Independent T training completed all 36 publications without refusal at the same 474,901-bit
policy: 363,411,523,798 ns, peak 210,055,168 bytes, final constitution 185,107 bits, saved resident
241,722 bits at cursor 54,036. Its endpoint sizing report is 478,616 bits. That forecast exceeding
the policy is not a correctness failure: the actual prefix was admitted. T held, X and I full
controls remain unmeasured; no useful transcription or all-future bound follows.

Subsequently T and seeded X completed training and both held reads. Their whole class outputs and
complete edit fibres equal J on this finite matched exposure; the
[sanitized control receipts](receipts/2026-10-12-athena-held-and-controls/README.md) retain exact
time, resource and exposure readings. I training and held phases are explicitly deferred and were
never started. This class-receiver comparison establishes neither all-field equivalence nor useful
transcription, autonomous stopping or actual-world feedback. No scientific source changed.

The choices avoid the recorded failures of an authored learner (no learning law changes), a blind
resource cap (explicit endpoint forecast), recitation counted as usefulness (whole outputs and
matched controls still required), and seen material graded as unseen (this is development replay).

## 6. Lessons named

Recorded failures this work could repeat:
- **A located cause carried unrepaired into a new consumer.** The contact ceiling's lost landings are
  carried forward explicitly to the ring outcome.
- **An uncertified deposition step.** The ceiling is proved, `adjoint_stream_gain`.
- **Designing in arrays rather than modes.** The columns are directions of the constitution's own factors,
  advanced by the Word's own tick.
- **Fabricating samples.** Refused (§4).

## 7. The usable path these joins serve (October 12)

Brandon, October 12, as relayed by Codex: a usable, continually learning local collaborator comes before
the whole library. Speech is the entry point, and paired speech/transcript reception is not gated on
autonomous transcript reproduction.

The first usable acceptance is R6's one acceptance: the joined field taught on paired speech, with the
decisive comparison J/T/X/I on held utterances and the whole emitted output shown. Its dependencies in
order:
1. M2 read forward (§5e);
2. M2b, recorded compare and deposit through the forward return;
3. J1, the source-role join;
4. M7, the continuing state with the recording;
5. M4, the alignment chart.
M3 (release committed as continuation) follows, for generation.

The measured resource threshold is arithmetic. Exact populations at the bank's scale cost about 1.5 s per
tick, so the first reads run on a declared reduced field, and the populations on the integer lattice kernel
(P3) are the step to listening speed.
