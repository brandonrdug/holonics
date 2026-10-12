# The fluid medium executes as a Holon: one coupling per tick, inside a cone of one hop

**Date.** October 11. **Issues.** #73, #63, #74, #62. **Branch.** `claude/fluid-medium-20261011`
from `8021fbfbb`. **Join.** L6 of the
[library endgame](2026-10-11_THE_LIBRARY_ENDGAME_ONE_CATEGORY_OF_HOLONS_ONE_MOTION_AND_NOTHING_FROZEN.md):
the fluid medium executing as a Holon (G3, C6). **Grades** follow
[the epistemic grades](../../docs/canon/EPISTEMIC_GRADES.md): each claim below is marked.

## 0. The request and its corrections

[project-postulate] Brandon, September 28: what is built "would probably encapsulate
Navier-Stokes, not merely utilize NS … justify it and show where it comes from". October 11: "What
is happening with complex NS for computational modeling and simulators/emulators in general?" He
holds that solutions belong in `ℂⁿ`. The fluid is a medium of the library, and the medium speech
travels through: the pressure wave is the compressible fluid's acoustic mode.

[definition] Codex's source review (relayed October 11) narrowed the brief, and this record keeps
every narrowing:
- `fluid.advection-skew` needs `div u = 0`; `fluid.pressure-elimination` an actual inverse;
  `fluid.paired-swing-cayley` a frozen divergence-free velocity. A compressible stored-pressure
  wave inherits none of these receipts.
- Continuity, the pressure constitution and every work stay explicit; a non-skew part is booked
  with its exact value every tick, and no conservation is claimed where it does not hold.
- The complex exchange keeps the signed `2⟨a, B(b,b)⟩`, not MHD's cancellation.
- The helicity read here is this owner's own pairing; it claims no link to the crossing-population
  owner `fluid.helicity-linking`.
- Any return of the tick is a return at the frozen advector, with `B(δu, ·)` named.

## 1. The medium

[definition] The owner is `crates/holonics/src/physics/fluid/medium.rs` with `medium/torus.rs`,
`medium/port.rs` and `medium/tests.rs`.
- **Complex.** A periodic cubical complex `∏ ℤ/Nᵢ`, dimension two or three, every extent even
  (`CubicalTorus`; `CellComplex::new` checks `∂∂ = 0`). Pressure `p` on vertices, the velocity
  coholon `u = α` on edges, vorticity `dα = ∂₂ᵀα` on faces (the control volume's `vorticity`).
- **Constitution** (`FluidMaterial`). Bulk modulus `K = ρ₀c²`, rest density `ρ₀`, kinematic
  viscosity `ν`. The storage is `½|p|²/K + ½ρ₀|u|²`: the pressure is stored as a wave, so the
  medium never solves for it.
- **The acoustic medium is already owned.** In the electric chart it is exactly the wave chain's
  telegrapher medium on the 1-skeleton (`physics::wave::WaveChain`): capacitance `1/K`, inductance
  `ρ₀`, voltage `p`, current `u`, no leakage. The fluid consumes that owner; it adds no second
  acoustic integrator (the endgame's G9 names the wave chain as a parallel one already).
- **The continuous law at a cut.**

```text
continuity   ṗ/K = ∂₁u − div(s u*)                 s = p/K, u* the advector at the cut
momentum     ρ₀u̇ = −dp − ρ₀ (dα)* × u − μ ∂₂∂₂ᵀu    μ = ρ₀ν
```

## 2. The motion, and why it is not one midpoint

[definition; agent-inferred] **The clock turns through the couplings, one per tick.** One turn is
`S = 1 + C_T + C_F` ticks (7 on the plane, 13 in space) and spans the duration `h`; the tick at
clock `t` executes the coupling of phase `t mod S`, with every operand read at that tick's cut.
- **Shears.** The pressure shear `ρ₀(u⁺ − u) = −h dp` and the divergence shear
  `(p⁺ − p)/K = h ∂₁u⁺`: `WaveChain::propagate`, two free falls.
- **Transport**, one edge colour `(i, vᵢ mod 2)`. Each edge is the exact midpoint of its own
  two-vertex Holon (`ReferenceHolon`, `Scheme::Midpoint`) under the centred conservative flux
  `F_e = u*_e (s_t + s_h)/2`, turned about the centre `(hK/2)∂₁u`.
- **Faces**, one face colour `({i,j}, vᵢ + vⱼ mod 2)`. Each face is the exact midpoint of its own
  Holon on its four edges: the Lamb turn `W(ω*) = (ω*/4)[[0,0,1,1],[0,0,1,1],[−1,−1,0,0],
  [−1,−1,0,0]]` and the viscous resistance `ν b bᵀ`, `b = ∂₂e_F`.

[proved-derived] Each choice, with its reason:

1. **The whole-complex midpoint is a global solve.** Eliminating the velocity from the Cayley step
   of `J_ac` gives `(I + (h²/4)(K/ρ₀)Δ₀) p⁺ = …`, a screened Poisson solve whose inverse is dense.
   Measured: one midpoint tick of `WaveChain::holon` from a pressure pulse reaches 16 of 16
   vertices of the 4×4 torus, where one shear tick reaches 4. The brief's premise that a stored
   pressure keeps the midpoint's solve local does not hold: the stored pressure removes the
   *separate* Poisson solve, not the midpoint's own elimination. The midpoint stays the reference
   Holon's motion; it is not the medium's executed tick (THE_MACHINE, "The HNN's solves").
2. **A local splitting of the midpoint breaks `d`.** One edge colour's midpoint changes the
   velocity by `−h D_c p̄`, which is not a gradient. On a face it pairs to the mixed second
   difference `±[p̄(v+eᵢ+eⱼ) − p̄(v+eⱼ) − p̄(v+eᵢ) + p̄(v)]`, so pressure would make vorticity. Over
   one parity of x-edges it sums to `Σ_odd p̄ − Σ_even p̄`, so momentum would move. The splitting
   that keeps `d` exact is the staggered one: the pressure shear adds a full gradient and the
   divergence shear a full divergence.
3. **One coupling per tick keeps the cone one hop.** Measured on an earlier design in this branch,
   with all transport colours and one face colour in a single tick: two points differing at one
   vertex differed beyond distance `t` after `t` ticks (the test's first run failed there). A
   transport colour followed by the next one chains two hops along a line, and a face turn after
   the pressure shear carries a pressure one hop further.
4. **The face turn is not centred; the transport is.**
   - At fixed `p`, `E_s` is the completed square `½ρ₀|u − (h/2ρ₀)dp|² + f(p)`, so turning the
     centred velocity would conserve `E_s` exactly. But that centre carries the pressure one hop
     away onto the far edge of the face: two hops in one tick. The cone governs, and the
     **staggering work** `−(h/2)⟨Δu, dp⟩` is booked as the scheme's own term instead.
   - The transport's centre `(hK/2)∂₁u` sits on the vertices of the velocity's own edges, so
     centring it costs no hop and keeps its balance exact.
5. **Every operand is fixed at the cut**, as in the HNN word (`hnn::propagation`): the face's
   vorticity `ω*_F = ⟨u, ∂F⟩` and the edge's advector `u*_e = u_e` are read at the tick's start.
   The face turn leaves its own face's circulation unchanged (`bᵀW = 0`), so the frozen operand is
   consistent inside its block.

## 3. The balance

[proved-derived; implemented-exact] The wave chain's energy is
`E_s = ½|p|²/K + ½ρ₀|u|² − (h/2)⟨u, dp⟩` (Lean `Physics/Wave/Energy.energy`), a norm when
`h²β < 4`, `β = 4dK/ρ₀`; the medium refuses any other tick (`FluidError::Courant`).

| Phase | `ΔE_s`, exact | Owner of the identity |
|---|---|---|
| shears | `h⟨s, p̄⟩` (zero without a source) | Lean `Physics/Wave/Energy.energy_balance` on any incidence |
| transport | `Σ_e h⟨ē, L_e ē⟩`, the divergence work | completed square at fixed `u` + `Holon/Law.advance_law` per block |
| faces | `−h Σ_F μ ω̄_F² + exchange − (h/2)⟨Δu, dp⟩` | `Holon/Law.advance_law` per block + the staggering work |

`EnergyBalance::closed` computes `E_s(next) − E_s(state)` directly and its residual against the
booked terms. The viscous part of a face tick's `Δu` lies in the range of `∂₂`, so only the turn's
divergence pairs with the pressure in the staggering work.

[proved-derived; implemented-exact] **Continuity and the pressure work are consumed explicitly.**
A shear tick's receipt carries the series of its stored change (`AcousticSeries`): the pressure
storage's change in the divergence shear, `½(|p⁺|² − |p|²)/K = h⟨p̄, ∂₁u⁺⟩ = −h⟨p̄, div u⁺⟩` (the
pressure work, plus a source's `h⟨p̄, s⟩`); the kinetic storage's change in the pressure shear,
`½ρ₀(|u⁺|² − |u|²) = −h⟨ū, dp⟩`; and the change of the cross term `−(h/2)⟨u, dp⟩`. The tick refuses
unless the three sum to the wave chain's stored change. Continuity is the divergence shear itself
(`(p⁺ − p)/K = h∂₁u⁺`) and the transport's conservative flux; both keep `Σ_v p_v` exactly.

[definition] **Booked, never hidden.**
- The transport's non-skew part `diag(−u*/2, u*/2)` per edge sums to `−½ diag(div u*)`. A
  transport both mass-conservative (`1ᵀA = 0`) and skew forces `A1 = 0`, i.e. `div u* = 0`
  (`fluid.medium-transport-block`). The compressible medium keeps mass exactly and books the rest.
- **Ideal flow** (`ν = 0`) conserves `E_s` exactly on its shear ticks only. Its transport ticks
  change `E_s` by exactly the divergence work and its face ticks by exactly the staggering work.

## 4. The readings

All readings are exact rationals; integers carry their factorization. Values too long to write are
given by the decimal digits of their denominator and are whole in the receipts
(`receipts/2026-10-11-fluid-medium/`). Material `K = ρ₀ = 1`, `h = 1/2`; the test fields are
`(7i + 3·seed + i²) mod 11 − 5` over 4.

### (a) The balance closes every tick, and the heat reaches the thermal port

4×4 torus, `ν = 1/3`, one turn from a vortical, compressed start (seed 1):

| Tick | Phase | `ΔE_s` | heat | divergence work | staggering work |
|---|---|---|---|---|---|
| 0 | shears | 0 | 0 | 0 | 0 |
| 1 | transport (x, even) | 8721/2¹⁵ (8721 = 3³·17·19) | 0 | = `ΔE_s` | 0 |
| 2 | transport (x, odd) | 3966815/2²⁵ (5·97·8179) | 0 | = `ΔE_s` | 0 |
| 3 | transport (y, even) | −699547995/2³³ (3⁴·5·97·17807) | 0 | = `ΔE_s` | 0 |
| 4 | transport (y, odd) | 1403600057207/2⁴² | 0 | = `ΔE_s` | 0 |
| 5 | faces (even) | −1435916754528570979/786387201582694400 | 219/2⁷ (219 = 3·73) | 0 | −90457401820679779/786387201582694400 |
| 6 | faces (odd) | a 171-digit denominator | 15867966077587566681/288521163705681920 | 0 | in the receipt |

- Every tick's residual is zero.
- The thermal port's internal gain over each tick equals the heat exactly
  (`ViscousWork::received(&tick.heat)?.receive(cell, h)`).
- The mass `Σ_v p_v` is unchanged.
- Two of the seven ticks heat: the two face colours.

### (b) Ideal flow and Kelvin's circulation

4×4 torus, `ν = 0`, one turn (seed 2). The circulation is read on two declared cycles: a
non-contractible line and the boundary of face 5.
- **Shears and transport.** The line's circulation stays 13/4 and the face's −9/4 through the
  shears and all four transport ticks: the pressure shear's part is exactly zero on every cycle.
- **The face's own colour.** At the even face tick, face 5's own circulation stays −9/4, because
  its own turn keeps it (`bᵀW = 0`). The line's circulation moves to 64802727/24011650
  (3³·11·218191 over 2·5²·13·17·41·53) by exactly the Lamb flux −26470271/48023300.
- **The other colour.** At the odd face tick, face 5 is turned by its neighbours, and both
  circulations move by exactly their Lamb parts.
- **Work.** No heat. `ΔE_s` is exactly 0 on the shears, exactly the divergence work on each
  transport tick (855/2¹⁵, 37835733/2²⁶, 20629350875/2³⁶, 8414497063881/2⁴⁴), and exactly the
  staggering work on each face tick (the first −3285289680752496981/213897318830492876800). Over the
  turn, `E_s(7) − E_s(0)` equals their sum.
- **Irrotational flow.** A pulse from rest at `ν = 1/3` keeps the vorticity on every face, the
  line's circulation, the Lamb turn and the heat exactly zero over a turn and a shear. Kelvin's
  circulation is conserved on every cycle there.

[definition] These are fixed (Eulerian) cycles. A material cycle is not transported by this owner,
so the reading is Kelvin's theorem in its Eulerian form: the circulation changes by the vorticity
flux across the cycle and by viscous diffusion, and by nothing else.

### (c) A causal cone of one hop per tick

- **The change of two runs.** 6×6 torus, `ν = 1/3`, a vortical, compressed background (seed 3).
  The two runs differ by `+1/2` in one vertex's pressure and start at clock 3, so the run meets
  transport, faces and shears. After `t` ticks the difference lies within distance `t` on vertices
  and on both ends of every edge:

| Tick | Phase | changed vertices (farthest) | changed edges | carrier digits |
|---|---|---|---|---|
| 1 | transport (y, even) | 2 (1) | 0 | 3 |
| 2 | transport (y, odd) | 4 (2) | 0 | 4 |
| 3 | faces (even) | 4 (2) | 0 | 5 |
| 4 | faces (odd) | 4 (2) | 0 | 40 |
| 5 | shears | 14 (3) | 13 | 63 |
| 6 | transport (x, even) | 20 (4) | 13 | 127 |

- **A pulse from rest.** It reaches exactly 1 hop after one turn and 2 after two: sound moves one
  hop per turn of the clock, and the convective transport moves a change at most one hop per tick.
- **The whole midpoint.** 16 of 16 vertices after one tick, against 4 of 16 for one shear tick. At
  `h²β = 2` the pulse's own vertex returns exactly to zero, `1 − 2d h²K/ρ₀ = 0`.

### (d) The medium drives a ring through a vertex's pressure port

- **The loaded ring is refused.** `LoadedParametron::holon` is refused by
  `Holon::interconnect` (`holarchy/mod.rs:153`, "joining loaded quartic elements"), the endgame's
  G2.
- **The linear ring joins.** `Parametron::lc(L = 1/2, C = 1)`, with node dissipation 1/4, made a
  Holon by the new `Parametron::holon`. It joins the vertex's node Holon `N_v` at its ring-like
  pressure port: effort out, flux in, as the HNN field's rings are, while the parametron's port
  takes a force and returns its rate, as a contact does.
- **The run.** 6×6 torus, `ν = 1/3`, a pulse 2 hops from the port.
- **The Holarchy equals its parts.** On every shear tick the Holarchy's `ReferenceHolon` advance
  equals the ring's own advance under the midpoint pressure, and the wave chain's node update
  under the source `s_v = −(ring rate)`. Both equalities are checked inside the tick.
- **Energy and volume.** The interface power cancels exactly, the joint energy closes with both
  heats, and the volume `Σp/K + x_ring` is exact.
- **Causality.** The ring stays exactly at rest for ticks 0–6. At tick 7, the second turn's shears,
  its storage becomes 239121/1677721600 (3²·163² over 2²⁶·5²), and the port power into the medium
  is −504811/3355443200 (19·163² over 2²⁷·5²): the medium drives the ring only when the cone
  reaches it.

### (e) Helicity is read, and it is not conserved

- **The pairing.** On the 4×4×4 torus `H(α) = Σ_cubes α ⌣ dα` through the cubical cup product.
  For the test field, `H(α) = −85/16` (−5·17/2⁴).
- **Leibniz and gauge.** It equals `Σ dα ⌣ α`, Leibniz on the closed torus, and `H(α + dφ)`, gauge
  invariance.
- **Per tick.** Ideal 3-D flow, helicity after each tick:
  - shears from `p = 0`: −85/16, unchanged;
  - faces (`{0,1}`, even): −14076869166689899758895348067/1682896781908986727456497800;
  - shears with `p ≠ 0`: unchanged, exactly, because the shear adds an exact form;
  - faces (`{0,1}`, odd): a new value with a 559-digit numerator (receipt).
- **Not conserved.** The shears conserve the helicity exactly; the frozen face turn does not.

### The complex fibre keeps its signed, indefinite exchange

- **The exchange relation.** For `U = a + ib`, the face block's frozen complex Lamb operator is
  `[[W_a, −W_b], [W_b, W_a]]`. Its symmetric part has inertia (2 positive, 4 zero, 2 negative) at
  `ω = (1/3, −2/5)`, and is zero for a real operand.
- **The run.** One turn on the 4×4 torus at `ν = 0` (seed 4). Each face block's active power equals
  `h ρ₀ · complex::energy_exchange(ā, b̄, −Mȳ)` (checked inside the tick, refused otherwise), and
  every tick closes.
- **The first face tick.** It exchanges
  309946604897802915987008398520804/53641776107241803357966933359425.
- This is the complex-Euler exchange `2⟨a, B(b,b)⟩` read at the Lamb form's frozen operand;
  MHD's opposite stretching sign would cancel it.

## 5. The hypotheses each test meets

| Test | Meets | Does not claim |
|---|---|---|
| (a), (b) | Courant `h²β = 2 < 4`; operands frozen at each cut; compressible advector | `div u* = 0`; conservation of `E_s` off the shear ticks |
| (b) Kelvin | fixed cycles, exact `∂₁γ = 0` | material cycles |
| (c) | the ticks run, on the 6×6 torus | the cone for every phase sequence (owed) |
| (d) | the linear ring, one port, real fibre, shear ticks | the loaded ring's join |
| (e) | the closed 3-torus | any link to the crossing-population owner |
| complex | the frozen complex operand | a complex transport's bilinear face (not read) |

## 6. What the medium is not yet: named missing terms

- **The carrier.** Every operand-dependent tick composes rational solves whose coefficients are the
  state's own. Measured on (c): the largest denominator has 3, 4, 5, 40, 63 and 127 decimal digits
  after ticks 1–6, and on (a) the state's carrier has 35 digits after one turn while that turn's
  last energy reading has a 171-digit denominator. A long run needs the medium's charted
  solves on a declared lattice with their certified residual, as the HNN word has (`hnn::chart`).
  That chart is the missing term; no grain is applied here.
- **The Bernoulli head.** The stored pressure is the head `p + ½ρ₀|u|²` read through `p = K s`.
  The static pressure needs the cubic storage `½s|u|²`, and its frozen form `−d K(u*)u` couples an
  edge to the stars of its two ends, outside the face and edge blocks.
- **The bulk viscous part.** `R = ν d*d` dissipates `μ|dα|²`. The Newtonian heat adds
  `(2μ + λ)|δα|²` (`fluid.newtonian-power`); the two agree on a periodic complex only where
  `div u = 0`.
- **The return.** The owner exposes no adjoint. A return of its tick is a return at the frozen
  advector, and the omitted `B(δu, ·)`, with the finite cross term `B(δu, δv)`, is named. The
  recovery material is `exact_linear/bilinear.rs` at `551d6c5d`.
- **The incompressible reading.** The reading through the Hodge projection needs the inverse of
  `δd` on the nonconstant vertex range. That is a global solve, so it is a receiver's reading with
  its own square and residual. It is not built here and not inherited by the medium.

## 7. Lean obligations (#62) and the overlap with the complex-NS owners

- **Owed.**
  - The completed square `E_s = ½|p − (hK/2)∂₁u|²/K + g(u)`, and the face tick's identity
    `ΔE_s = block balance − (h/2)⟨Δu, dp⟩`.
  - The one-hop cone of each phase on the cubical torus. `Physics/Wave/Telegrapher.run_cone` proves
    it on `ℤ` only; the wave chain's [open] already owes the general incidence.
  - The cubical cup product's Leibniz rule on the closed torus and the helicity's gauge invariance.
  - The transport block's mass and skew identities, with `1ᵀA = 0 ∧ Aᵀ = −A ⇒ A1 = 0`.
  - The face block's `bᵀW = 0`.
  - The pressure port's node kernel form being Dirac, and the Holarchy-equals-parts equation as an
    instance of `Holarchy/Join.joinHolon` with `Holon/Law.advance_law`.
- **Overlap with Codex's sealed complex-NS branch** (`codex/complex-ns-preservation-20261011` at
  `4cb2b615`; not merged, not restated here):
  - `ComplexFluid.complex_bilinear_energy_exchange` (the bilinear face `|a|² − |b|²` has zero
    nonlinear rate under `SkewIn`) applies to the face block's skew part `diag(W_a, W_a)` and to
    its whole frozen operator.
  - The medium does not read the bilinear face, and its complex transport is not skew, so the
    overlap is a statement this owner could consume, not one it uses.
  - `ConductiveFluidReflection` is not consumed.

## 8. Recorded failures checked

- **An authored routine standing in for learning.** None: the medium is a declared physical law
  with no learning path; every coupling is a Holon motion of the library.
- **A design thought in the programming language.** The design is stated in cells, colours as
  residues, completed squares and the clock's turn (winding and phase).
- **Text, or a modality, as the exception.** The medium is modality-free. Speech is an
  application (endgame §1).
- **A located cause carried unrepaired.**
  - The cone failure of the first design (two hops per tick) was repaired at its owner before any
    consumer: one coupling per tick, the face turn uncentred.
  - The loaded ring's refused join (G2) is reported, not worked around.
- **A refusal answered with a larger limit.** No deadline or limit was raised.
- **A fixture as the goal** (lesson 12).
  - The first complex test asserted that negating `a` reverses the exchange's sign. It failed, and
    its purpose (indefiniteness) was reread: indefiniteness is now read as the exact inertia of the
    exchange relation, not tuned on chosen points.
  - The whole-midpoint test's first expectation (5 vertices) was a miscount of the shear tick
    (4, with the pulse's vertex at exactly zero); the law was read, not the fixture.
- **A sum replacing its series** (lesson 19). Every receipt carries the series (heat face by face,
  divergence work, staggering work, exchange, the shears' pressure work, kinetic work and cross
  term) beside the balance.
- **Unconsumed Rust.**
  - `complex::energy_exchange` gains its first non-test consumer.
  - `ViscousHeat` gains its second producer.
  - `Parametron` gains a Holon consumed by the port.
  - The wave chain gains a consumer outside `physics::wave`.

## 9. Receipts

- **First build.** The first build of the library's tests in a fresh target took 40,470 ms,
  unmeasured before launch.
- **Development runs.**
  - Eleven medium tests, four at a time, each under a 180 s deadline (projection 1–3 minutes, the
    unmeasured plan). The slowest took 1,226 ms (the cone); all passed.
  - The affected families, each under a 600 s deadline, all passed: `physics::` (149 tests)
    1,737 ms, `holon::parametron` (5) 8 ms, `holarchy` (59) 12,301 ms, `hnn::tests::floquet` (24)
    4,453 ms.
  - Gate 1 passed under a 600 s deadline: check 15,375 ms, guard lints 22,218 ms, guard doctests
    25,540 ms.
- **The final source** (formatted; the three accessors without a consumer deleted). All passed:
  - incremental build: 7,345 ms;
  - the eleven medium tests: slowest 1,109 ms, against a 180 s deadline;
  - the families: 1,406, 5, 10,751 and 4,384 ms, against 600 s;
  - gate 1: check 3,855 ms, guard lints 10,258 ms, guard doctests 8,717 ms, against 600 s.
  The printed readings are identical to the development runs'.
- **Hold.** The coordinator's exclusive host window for Codex's Lean validation paused the work
  between the two; no run was in flight across it.
- **A budget breach, corrected.** The first test run of the earlier design launched ten
  single-threaded processes at once, beyond the declared four test threads. It was stopped by
  name, its partial logs read (three failures, the subject of §2 and §8) and then retired with the earlier design, and every later run went four
  at a time under the same deadline: the change was the partition, not the limit.
- **Peak resident set.** Not measured.
- **Copied logs.** Every test log and its timings are in `receipts/2026-10-11-fluid-medium/`, with
  no machine paths.
