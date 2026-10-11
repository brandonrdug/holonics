# The globe receiver reads an arrival on its interior modes through its causal chord

Refs #73 #63 #62. October 11. L7's globe receiver in
[the library endgame](2026-10-11_THE_LIBRARY_ENDGAME_ONE_CATEGORY_OF_HOLONS_ONE_MOTION_AND_NOTHING_FROZEN.md)
(§3b, §3c, §6 L7), joined to its §3d, §3e and §3g's C8 as they stand at `ea6644030`. Grades follow
[the epistemic grades](../../docs/canon/EPISTEMIC_GRADES.md); source on the branch
`claude/globe-receiver-20261011`, rebased onto `ea6644030`.

## 0. Brandon's two messages

[project-postulate] October 11, 16:56: "the tube projects unto a globe with contuining planar potentials
about the globes, the actual globe as a field reflects perturbing waves and information transport, those
perturbing waves are of particular spectral modes like atomic spectra, that is the information that is
perceived." And 17:02: "there are chaining holographic cones like hourglasses/necks where the varying
spectral perturbations wind around the cones with characteristic geometries in their frequencies and
crossing patterns, I think our color theorems kick-in there and that's where the spectral gaps are
actually perceived and measured".

## 1. The law, as built

[definition; agent-inferred] **A receiver is a globe**: a Holon with an interior `ẋ = Ax + Bu` behind a
boundary port, read `y = Cx`. What it perceives of an arrival is the arrival's content on the interior's
modes, the source–mode–receiver response, not a spectrum and not a total energy. The owner is
`holonics::receiver::globe` ([`globe.rs`](../../crates/holonics/src/receiver/globe.rs)).

```text
det(sI − A) = ∏_k p_k(s)^(e_k)                    p_k monic irreducible over ℚ: the interior's lines
H(s) = C adj(sI − A) B / det(sI − A) = Σ_k N_k(s)/p_k(s)^(m_k),    deg N_k < m_k deg p_k,  m_k ≤ e_k
reading(u) = { (k, m_k(u), N_k(s) u) : N_k u ≠ 0 }       every other line is reported silent
P_k = E_k(A):  Σ P_k = I,  P_k² = P_k,  A P_k = P_k A,  C P_k (sI − A)⁻¹ B = N_k / p_k^(m_k)
```

- [proved-standard; implemented-exact] **The construction.** One Faddeev–LeVerrier recurrence returns
  `det(sI − A)` and the adjugate's coefficients (`ExactRatMatrix::characteristic_adjugate`, which
  `characteristic_polynomial` now reads, so the recurrence has one owner). `CausalChord::new` checks
  `(sI − A)·adj = det·I` in all `n + 1` coefficients before anything is read.
- [proved-standard; implemented-exact] **The lines are irreducible over ℚ** (`ratio::polynomial::irreducible_factorization`,
  new; Zassenhaus: Berlekamp mod the first admissible prime, Hensel's linear lift past the Mignotte bound,
  recombination). The squarefree decomposition merges distinct lines of equal multiplicity:
  `(s² + 1)(s² + 4)(s² + 9)` is one squarefree block and three lines.
- [proved-standard; implemented-exact] **The partial fractions need no algebraic number.** With
  `q_k = p_k^(e_k)` and its cofactor `Q_k = det/q_k`, `N_k = N·(Q_k⁻¹ mod q_k) mod q_k`
  (`RationalPolynomial::bezout`, new), certified by `Σ_k N_k Q_k = N`; then each block is reduced to its
  actual order `m_k`. A line the source cannot excite or the read cannot observe keeps `m_k = 0` and stays
  in `CausalChord::modes` with its multiplicity (cancellation reported, never lost).
- **Named, placed and residued.** Each line is named by its factor, placed by its exact half-plane
  population (`ratio::polynomial::half_plane_count`), and a simple line carries its residue
  `N_k·(p_k′)⁻¹ mod p_k ∈ ℚ[x]/(p_k)`, read at every conjugate root at once (`1/(s² − 2)` ↦ `x/4`).
- [proved-standard; implemented-exact] **The modes in the state.** `E_k = Q_k·(Q_k⁻¹ mod q_k) mod det`
  gives the rational projector of the primary decomposition; each is certified idempotent, commuting with
  `A` and annihilated by `q_k(A)`, and their sum is certified to be `I`. Because `P_k` commutes with every
  function of `A`, `C P_k (sI − A)⁻¹ B` is the chord's block on line `k`: the mode content of an executing
  medium's state and the mode content of its response are one object.

[definition; agent-inferred] **The neck** (atlas `tube.neck-rank-bound`). The receiver reports its read
rank, the rank of `H` over `ℚ(s)`, computed exactly as `max rank N(s)` over `s = 0, 1, …, min(p, m)(n − 1)`:
a nonzero `ρ × ρ` minor of `N = C adj B` has degree at most `ρ(n − 1)` and so is nonzero at one of those
points. At every `s` off the lines its readings span at most that many directions. `GlobeReceiver::neck`
reports the projection's width `rank π` beside it and refuses `read rank > width`.

[definition; agent-inferred] **Colour: the perceived class** (atlas `wave.metamer-unison`). Two arrivals are
one perceived class exactly when their readings are equal, `H(u₁ − u₂) ≡ 0`, that is `u₁ − u₂ ∈ ⋂_j ker N_j`
(the kernel on arrivals, reported as an exact basis). `GlobeReceiver::compare` returns one class with the
difference's exact coordinates in that basis, or the lines on which the two readings differ. This reading is
linear, so its classes are the cosets of its kernel (the unisons of the atlas row's linear bank). The row's
quadratic colour receiver is a different receiver, not restated here.

[definition] **The projection onto the globe is a restriction**, `holon::restriction::LinearRestriction`,
which keeps the residual `u − σπu`; `GlobeReceiver::read` returns what crossed, `πu`, and that residual
beside the modal reading. It is never an effort multiplier, and `ker π` lies in the kernel on arrivals.

[counterexample; Epime's review] **A gain is not a response.** The skew laws `[[0, −1], [1, 0]]` and
`[[0, −2], [2, 0]]` with `B = e₀`, `C = e₀ᵀ` read `s/(s² + 1)` and `s/(s² + 4)`; their ratio is `2/5` at
`s = 1` and `5/8` at `s = 2`.

## 2. The consumer and its equation

[definition; agent-inferred] **The consumer is `hnn::wave::WavePort`** (the matched-wave port), which
executes in `examples/acoustic_release.rs` and `examples/bank_kernel.rs`. It was chosen over
`physics::wave::WaveChain::{bind_receiver, return_material}` for two reasons read from the source. The
port's ring is literally the globe of §3b: an interior behind a boundary port that reflects
`b = a − (2/Y)ω`. `WaveChain`'s receiver is the midpoint joint-reading integrator (`ẋ_R = C ē_S`), and its
`bind_receiver` and `return_material` have callers only in `physics/wave/continuation.rs`'s tests.

The port's continuous law on `x = (u, w)` is `u̇ = w`, `C ẇ = β − (I/Y + D)w − Ku`, read as the emission
`e = b − a e_c = −(2/Y)w` on every coordinate. The executed tick (`M ω = 2Cw + h a − hKu`,
`M = 2C + (h/Y)I + hD + (h²/2)K`) is exactly the implicit midpoint of that law, with `ω` the midpoint of `w`.
[proved-derived] With `Φ = (I − hA/2)⁻¹(I + hA/2)` and `Γ = (I − hA/2)⁻¹hB`, the read at the midpoint state
has the transfer

```text
C(z + 1)(zI − Φ)⁻¹Γ / 2 = C (sI − A)⁻¹ B,     s = (2/h)(z − 1)/(z + 1),
```

since `zI − Φ = (I − hA/2)⁻¹ (z + 1)(h/2)(sI − A)`. `CausalChord::series` expands `H(s(z))` in `z⁻¹`
(refused when `2/h` is a line, `det(I − hA/2) = 0`), and `mode_series` expands each block.

`WavePort::globe` builds the port's chord from its own operands. [definition; agent-inferred; the endgame
record §3d, "L7's globe receiver … read[s] arrivals as news against the participant's free continuation"]
`WavePort::perceive` reads the **news**. The counterfactual is the port's own free continuation: a copy of the
port at the same state and clock runs the same owner's tick under a silent wave, with no second stepping
rule. The arrival is received by the port itself, each tick's balance closing before its state commits. Each
tick's midpoint difference `x̄_t − x̄^free_t` is split by the chord's projectors. The tick is linear in
`(x, β)`, so the news is the forced response from rest whatever the port carried. **The consumer equation**,
from any carried state, for every line `k` and tick `t`:

```text
n_t = e_t − e^free_t = Σ_k n^(k)_t,     n^(k)_t = C_e P_k (x̄_t − x̄^free_t) = Σ_(j ≤ t) M^(k)_j a_(t−j),
Σ_j M^(k)_j z^(−j) = (N_k/p_k^(m_k))(s(z))
```

What an arrival leaves on line `k` at the section after its last tick is `P_k(x_L − x^free_L)`; the lines
where it is nonzero are the arrival's excited lines.

[interpretation; agent-inferred; the endgame record §3e] **One blanket, three readings.** The chord is itself
a Schur elimination: for the pencil `[[sI − A, −B], [C, 0]]`, eliminating the interior block leaves
`C(sI − A)⁻¹B`, the boundary row after interior elimination at each `s`. The read rank (the neck), the kernel
on arrivals (the perceived classes) and that elimination are three readings of the one chord at the globe's
boundary, which §3e names the blanket. No new owner is implied, and none is built for it.

## 3. Acceptance, with exact readings

Each test names what it witnesses and what it does not. The owner's tests are in
`receiver/globe/tests.rs`, the factorization's in `ratio/polynomial/factor.rs`, and the consumer's in
`hnn/tests/globe_port.rs`. The three-line globe is read in a chart where no line sits on its own
coordinates (a unimodular `T`, `(TAT⁻¹, TB, CT⁻¹)`), so its readings are the current's, not the
coordinates'; the port's lines are mixed by `V`.

- **(a) A two-mode arrival on a three-mode globe.** Lines `s² + 1`, `s² + 2s + 5`, `s² + 9`, each of
  multiplicity and order one. Placement `(left, axis, right)`: `(0, 2, 0)`, `(2, 0, 0)`, `(0, 2, 0)`. The
  arrival `(1, 1)` reads `(s, 1)` over `s² + 1` and `(s + 1, 2)` over `s² + 2s + 5`, and `s² + 9` is
  reported silent. The channels alone read lines `{0, 2}` and `{1, 2}`. Line 0's chord block is
  `[[s, 0], [1, 0]]`, with residue `[[1/2, 0], [−x/2, 0]] ∈ ℚ[x]/(x² + 1)`. Line 2's block is
  `[[s, −s], [3, −3]]`, with residue `[[1/2, −1/2], [−x/6, x/6]]`. At the executing medium, §2's port
  (`C = I`, `D = 0`, `K = V diag(1, 4, 9, 16) V`, `Y = h = 1`, lines `s² + s + κ`) receives
  `(15, 10, 11, 0, 0, 0)`, the Cayley image `15z² + 10z + 11` of `s² + s + 9`, from a carried state. Line 2's
  news is `(−1, 1, −1, 1)`, `0`, `(1, −1, 1, −1)`, `0` on its first four ticks (zero on the rest), and the
  arrival leaves it `0` at the section. The other lines keep what the arrival gave them; read once at the
  section after four ticks (a development read of the same port), line `s² + s + 4` holds
  `u = (−1/5, −1/5, 1/5, 1/5)`, `w = (−4/5, −4/5, 4/5, 4/5)`, and line `s² + s + 1` holds `u = 6016/2401` and
  `w = −4544/2401` on every coordinate (`2401 = 7⁴`). The carried state still rings on line 2: the
  silence is the arrival's, not the line's. *Not witnessed:* an interior with a repeated line, whose order
  reduction is exercised only by the factorization's `(s − 1)²`.
- **(b) One perceived class.** The projection `π = [[1, 0, 1], [0, 1, 1]]` onto the three-line globe has the
  kernel on arrivals `{(−1, −1, 1)}`, exactly `ker π`. `(1, 2, 0)` and `(2, 3, −1)` both cross as `(1, 2)`,
  keep the residuals `(1, 1, −1)` and `(2, 2, −2)`, read equally, and compare as one class with difference
  `(−1, −1, 1)` at coordinate `1`. `(1, 2, 1)` against `(1, 2, 0)` is separated on lines `{0, 1}` only (its
  crossing `(1, 1)` cancels on `s² + 9`). `(1, 0, 0)` against `(1, 1, 0)` is separated on `{1, 2}`.
  *Not witnessed:* a kernel from the interior itself (an unobservable line) rather than from `π`;
  `resolvent.pole-cancellation`'s fixture covers the chord-level cancellation.
- **(c) A pinhole neck.** The chain `A₁₁ = [[0, −1], [1, −1]]`, `A₁₂ = I`, `A₂₂ = [[0, −2], [2, 0]]`,
  neck `A₂₁ = (1, 2)ᵀ(1, −1)`, two source and two read channels. `det(sI − A) = s⁴ + s³ + 6s² + 12s + 6 =
  (s + 1)(s³ + 6s + 6)`, whose cubic line has one decaying and two growing roots (the feedback makes this
  chain active; the rank law needs only the resolvent). `rank H(s) = 1` at `s = 1/2, 3, −7/3, 11`, with
  `H(3) = [[−1/68, 1/51], [2/17, −8/51]]` (`68 = 2²·17`, `51 = 3·17`). The read rank is `1` at the witness
  `s = 0`, through a projection of width `2`; three arrivals' readings at `s = 3` span rank `1`. The
  full-rank neck `A₂₁ = I` reads `2`; a width-one projection reads `1`. *Not witnessed:* the full-rank-ports
  equality `rank = rank A₂₁` as a separate check beyond these two cases.
- **(d) A gain is not a response.** `H₁(1) = 1/2`, `H₂(1) = 1/5`, ratio `2/5`; `H₁(2) = 2/5`, `H₂(2) = 1/4`,
  ratio `5/8`; lines `s² + 1` and `s² + 4`.
- **(e) The consumer's reading equals the chord's.** On the four-line port, for the arrival
  `(3, −1/2, 0, 2, 1, 0, 0)`, from rest and from a carried state, at every tick, the news equals
  `Σ_j M_j a_(t−j)`. Each line's share equals its own series' convolution, the shares sum to the news, and
  every executed and free tick closes its balance. From rest the news is the emission; from the carried
  state it is not, at some tick. The line series begin `M_0 = −1/7, −1/10, −1/15, −1/22` on the driven
  coordinate (`1/(6 + κ)` up to sign, `d(2/h) = 6 + κ`). Line `s² + s + 9` continues
  `2/45, 58/675, −182/2025` (`675 = 3³·5²`, `2025 = 3⁴·5²`). The port refuses a chord that is not its own,
  and refuses a lattice. *Not witnessed:* a lattice port's news (§7).
- **C8, faces not lengths** (the endgame record §3g, at `ea6644030`). The three-line globe read in its block
  chart and in the unimodular chart `(TAT⁻¹, TB, CT⁻¹)` gives identical lines, orders, numerators, residues,
  arrival readings, kernel and read rank; only the projectors move, by `P′ = T P T⁻¹`
  (`Foundation/CausalChord.rebase_transfer`). *Not witnessed:* a re-charting that changes the state's extent
  (`transfer_descend`), which no Rust owner reads.
- **The factorization.** `s⁶ + 14s⁴ + 49s² + 36` gives three lines. `3(s − 1)²(s² − 2)(s² + s + 1)` keeps its
  leading `3` and its index `2`. `s⁴ + 1` and `s⁴ − 10s² + 1`, reducible mod every prime, stay whole, and
  so does each inside their product.
- **The projector bridge.** `C P_k (sI − A)⁻¹ B = N_k(s)/p_k(s)^(m_k)` at `s = 1/2, 3, −7/3`, with the
  resolvent inverted directly, and the blocks sum to `H(s)`. `H` is absent at a line (`diag(1, 2)` at
  `s = 2`).

**Receipts** (host, isolated target `.local/target`, `CARGO_BUILD_JOBS=5`, `--test-threads=4`):

- **build0**, a fresh-target `cargo test -p holonics --lib --no-run` at `b4c094aa6`: unmeasured before
  launch, deadline `1,800 s`, measured `48.6 s`.
- **run1**: deadline `300 s`, measured `40,689 ms`, exit 101, 30 passed and 1 failed. The failure was the
  factorization fixture's own sign: `(1 − s)(s − 1)` leads with `−1`, so the product's leading coefficient is
  `−3`. The fixture was corrected and the law left unchanged. Every globe and port test passed on this first
  run.
- **run2**: deadline `300 s`, measured `5,213 ms`, 14 passed.
- **gate** on `060eecfec`: deadline `1,200 s`, measured `54,282 ms`. check `13,952 ms`, guard-lints `19,050 ms`,
  guard-doctests `21,275 ms`.
- **The rebased tree** (`6b9806adc` on `ea6644030`): its lib-test target does not compile.
  - The cause is in the base, outside this owner: `physics/fluid/medium/tests.rs:388` calls
    `chain.holon().unwrap()`, while L5a's `HolonLaw` makes `WaveChain::holon()` return `&Holon`.
  - The same line stands at the integration tip `8dd989545`.
  - On the rebased tree the library's guard lints pass (`12,188 ms`), and `cargo check --workspace
    --all-targets` (`13,630 ms`) fails only at that line.
- **run3** in a detached verification worktree at `060eecfec`, plus this record's C8 test, fresh target: my
  owners' source is identical to the rebased commit's. Deadline `900 s`, measured `38,963 ms`, 40 passed
  (`TESTS_RUN3.txt`). They include the C8 re-charting test and the callers of `characteristic_polynomial`:
  `Floquet::of` (24 Floquet tests), the minimal-polynomial test and the half-plane/inertia agreement.
- **gate** in the same worktree: deadline `1,200 s`, measured `68,425 ms`, passed. check `17,880 ms`,
  guard-lints `24,569 ms`, guard-doctests `25,970 ms`.

Peak resident set: not measured, because the host has no GNU `time`. Each run builds one crate and runs small
exact tests.

## 4. Refusals kept

- A singular capacity `C` at the port: the descriptor chord `C(sE − A)⁻¹B` is owed
  (`HnnError::Resonator`). L5's descriptor mass in `HolonLaw` is its natural owner.
- A lattice-carried port: its state is split by error feedback, and the modal split of the carried
  remainders is owed (`HnnError::Wave`).
- A chord that is not the port's own (`perceive` recomputes `(A, B, C_e)` and compares).
- A step `h` with `2/h` on a line: the Cayley realization has no solve there (`GlobeError::CayleyPole`).
- A read rank above the projection's width, which would contradict `H = (C(sI − A)⁻¹B)π`.
- No relative-completeness theorem (owed in #62) and no atomic-spectrum identification are claimed. A
  spectral gap conditions only its proved invariant line family; the interior keeps its continuing motion.

## 5. Lean obligations for #62

1. **Partial fractions over the irreducible lines** of a `Foundation/CausalChord.Linearization` over `ℚ`:
   existence and uniqueness of `H = Σ_k N_k/p_k^(m_k)` with `deg N_k < m_k deg p_k`, and `m_k = 0` exactly
   when the line cancels from every entry (generalizing `cancellation_is_strict`).
2. **The modal projector bridge**: `P_k = E_k(A)` is idempotent, sums to `I`, commutes with `A`, and
   `C P_k (sI − A)⁻¹ B = N_k/p_k^(e_k)`.
3. **The Cayley realization**: for the implicit midpoint read at the midpoint state, the discrete
   transfer is `H((2/h)(z − 1)/(z + 1))` when `det(I − hA/2) ≠ 0`. The scalar `cayley` and `gain` of
   `Foundation/AcousticReceiver` are its one-pole case; the matrix statement is owed.
4. **The read rank by sampling**: the rank of a polynomial matrix over `ℚ(s)` with entries of degree at
   most `d` is the maximum of its pointwise ranks over any `min(p, m)·d + 1` distinct points.
5. **The perceived class**: `H u₁ = H u₂ ⇔ u₁ − u₂ ∈ ⋂_k ker(C Aᵏ B)` (`Transport/HolonicChain.markov`
   names the parameters; the equivalence with the transfer is owed as a statement).
6. **Irreducibility of the returned lines**: the Rust return is certified by its exact product; that each
   factor is irreducible rests on Zassenhaus's theorem (proved-standard), with no per-factor certificate.

## 6. Recorded failures checked

Numbered as in the [September 29](2026-09-29_LESSONS_THE_FAILURES_THAT_REPEATED_AFTER_THEY_WERE_RECORDED.md)
and [October 9](2026-10-09_LESSONS_THE_FAILURES_THAT_RECURRED_FROM_SEPTEMBER_30_TO_OCTOBER_9.md) lessons
records, with the [prototypes'](2026-09-24_LESSONS_FROM_THE_WORKBENCH_AND_ATHENA_PROTOTYPES.md) D-items.

- **An authored routine standing in for learning** (failure 1): the chord is an exact reading of a
  declared Holon's own law, with no task answer in it; the port's lines are its constitution's, not
  declared eigenvectors.
- **Text, or now speech, as the exception** (failure 3): the owner reads any linear interior; the port is
  one executing medium among those that can call it.
- **A refusal answered with a larger limit** (failure 9): no run was relaunched with a larger deadline;
  the one failed run was a fixture's own arithmetic, corrected.
- **A known-truth fixture as the goal** (failure 11): each fixture states what it witnesses and §3 says
  what it does not.
- **A concept split from the machine and attached as a feature** (failure 13): the reading is the port's
  own executed state split by its own law's projectors, against its own free continuation, equated
  with the chord at the same operands.
- **A sum replacing its series** (failure 18): every reading is a per-line numerator column; no scalar is
  formed, and a separation names its lines.
- **Retention by archive** (D3): `Perception` is one reception's receipt; the port keeps only its state.
- **A design thought in the programming language** (lesson 11): the owner is stated in lines, residues,
  projectors and the Cayley map, and the arrays are their charts.
- **An owner reachable only from tests** (the endgame's G10): `WavePort::{globe, perceive}` call it from
  library code; §7 names what still keeps `perceive` from the examples.

## 7. What remains open

- **The executing caller of `WavePort::perceive`.** The port executes in `examples/acoustic_release.rs` and
  `examples/bank_kernel.rs`, on a lattice (`WavePort::on_lattice`), and `perceive` refuses a lattice port.
  The missing term is the modal split of the carried remainders: the lattice tick's state is
  `y + r − r′`, and its news against a free continuation on the same lattice carries both runs' split
  terms, which are bounded per tick (`ResonatorStep::split_bound`) but not yet propagated through `P_k`.
- **A singular capacity.** The descriptor chord `C(sE − A)⁻¹B` with `E = diag(I, C)` is owed; L5's descriptor
  mass in `HolonLaw` is where its `E` is declared.
- **Complex pole enclosures.** A line is named by its factor and placed by its half-plane population;
  its real roots have Sturm enclosures through `ratio::polynomial::rational_root_census`, and no owner
  encloses a complex root yet.
- **The Laurent head above order one.** A line of order `m > 1` reports its whole numerator over `p_k^m`;
  its `p_k`-adic digits (the Laurent head per order) are read only in RECEIVER_HOLARCHY.
- **The pumped port.** The globe of a pumped ring is a periodic interior (its Floquet monodromy), whose
  chord is a harmonic transfer; `WavePort` already refuses a pump, and that globe is not built.
- **The landmark receiving tree (G4)** stays a family in the receiving population until its modal globe
  form is built; this owner is the form it would take, not that join.
- **Plural codas** (the rest of L7) are a separate join and are not touched here.
