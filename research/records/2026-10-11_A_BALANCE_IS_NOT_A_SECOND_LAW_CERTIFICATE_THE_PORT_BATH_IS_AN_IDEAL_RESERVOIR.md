# A balance is not a second-law certificate: the port's bath is an ideal reservoir

Refs #73 #63 #62. The library endgame's G13 and criterion C9 ([§3i](2026-10-11_THE_LIBRARY_ENDGAME_ONE_CATEGORY_OF_HOLONS_ONE_MOTION_AND_NOTHING_FROZEN.md)).
Codex's source audit of October 11 found that `physics::information::apply`'s `balances()` passed a protocol
whose total entropy falls. Owners: `physics::information::{apply, bath}`, `physics::thermal::{exchange, reservoir}`.
Grades follow [the epistemic grades](../../docs/canon/EPISTEMIC_GRADES.md).

## 1. The defect, as it read before

[counterexample; source-read] The fixture was `information/tests.rs` (the heat-return test): bath cell `C = 2`,
`U = 6`, `T = 3`; reference `q` uniform on four states; population `p = (1/2, 1/4, 1/8, 1/8)`; the matched covector
`log(q/p)`.
- `balances()` passed: the matched protocol produces `0`, the heat is `Q = 1/4` in port units, and `bath_after`
  gave `U′ = 21/4` (a temperature of `21/8`).
- The only entropy assertion was `bath_entropy(..).lower < 0`. The Clausius enclosure of the bath was
  `[−2/7, −1/4]`; no code added it to the ensemble's `H₂(q) − H₂(p) = 2 − 7/4 = 1/4`.
- The total is `1/4 + 2 ln(7/8) < 0`, because `ln(1 − x) < −x` for `0 < x < 1` (here `x = 1/8`).
- The cause: relaxation, the partition functions, the quasi-static restoration and the booking `Q/T` use the
  initial `T` throughout, while the finite cell's temperature moved. The posthoc cell return was not a
  self-consistent two-participant protocol.

## 2. The reading after, exactly

[proved-derived; Rust-tested] Per `information::tests` and `thermal::tests` (run: 159 `physics::` tests passed).

| Fixture | Ensemble `ΔS` | Bath `ΔS` | Total | Verdict |
|---|---|---|---|---|
| Reservoir, `T = 3`, `Q = 1/4` | `+1/4` | `−1/4` exactly | exactly `0` | certified |
| Finite cell `(2, 6)`, `Q = 1/4`, Clausius readings | `+1/4` | `[−2/7, −1/4]` | `[−1/28, 0]` | undecided (upper end touches zero) |
| Finite cell `(2, 6)`, `Q = 1/4`, with `ln` enclosed | `+1/4` | `2 ln(7/8)`, upper end `< −1/4` | between `−1/58` and `−1/64` | **violated** |
| Reservoir, reversed (`q = (1/2, 1/4, 1/8, 1/8)`, uniform `p`), `Q = −1/4` | `−1/4` | `+1/4` exactly | exactly `0` | certified |
| Finite cell `(2, 6)`, reversed, `U′ = 27/4` | `−1/4` | Clausius `[2/9, 1/4]` | `[−1/36, 0]` | undecided, then **violated** with `ln` enclosed |
| Finite cells of capacity `10⁶`, `10⁹` at `T = 3`, `Q = 1/4` | `+1/4` | | `< 0`, above `−1/10⁷`, `−1/10¹⁰` | violated, shrinking |
| Unmatched covector (`p = (1/10, 9/10)`, foreign `q′ = (1/3, 2/3)`), reservoir | | | `ensemble + (−Q) = σ = D₂(p‖q′) > 0` | certified, the form equal to the production |

The series is reported with its sum: `balances()` is no longer the only reading, and `ClosedEntropy` keeps the
ensemble part, the bath part and their sum (lesson 18: a sum replaced its series).

## 3. The choice: (a), an ideal reservoir with an explicit external support return

[agent-inferred] The brief's two repairs, decided from the mathematics.

- **(a) chosen.** The protocol's canonical states, partition functions and Clausius bookings all use one `T`
  (Lean `Physics/Information/PortWork`, `θ = k_B T`). That is the definition of a bath whose temperature does not
  move. `thermal::Reservoir` is the `C → ∞` limit of a `ThermalCell` held at `U = C T`: its entropy change is
  `ΔU/T` exactly, which is the upper Clausius reading `ΔU·C/U` of every finite cell at that temperature. A finite
  cell books strictly less for any `ΔU ≠ 0`, so the reservoir is the least-cost bath and a protocol that uses one
  temperature has this bath. The energy the reservoir gives is returned by an external support
  (`ReservoirReturn::support_return`, `BathReturn::support_return`), so its energy and temperature after the
  support are what they were.
- **(b) refused as a representation of this carrier, not as inexact mathematics.** Joining the cell's temperature
  motion into relaxation and restoration needs the joint equilibrium temperature `T_f`, an exact constraint
  identity (an implicit energy equation in `T_f`), then the canonical weights `2^(−Eᵢ T/T_f)` and the restoring
  leg's `∫ dQ/T(U)`. Those are values the carrier of forms in `log₂ p` over ℚ does not hold. The join waits for
  the constraint-identity carrier (`ratio::algebraic`'s `AlgebraicRoot` covers polynomial roots, not this
  equation); it is named under `[open]` in `physics/information.rs`.
- The fixed-temperature Gibbs/KL identity, the ideal quasi-static restoration and the matched covector's
  reversibility are unchanged and still checked.

The finite cell is not deleted: it is the audit. `PortApply::closed_entropy_against(&cell)` books the same heat
against a finite cell at the reservoir's temperature and decides the sign by the Clausius readings met with the
series enclosure of the logarithm (`ratio::algebraic::ln_enclosure`, held on its declared dyadic grid). It is
refused when the cell is at another temperature, when the heat is irrational (the cell's rational energy cannot
receive it), and when the cell would be emptied.

## 4. The owners changed

- `physics::thermal::exchange`: `EntropyEnclosure::{point, of_cell_sharp, of_interval, second_law}` and
  `SecondLaw::{Certified, Violated, Undecided}`. `of_cell_sharp` meets the Clausius readings with
  `C · ln_enclosure(U′/U)`; both enclose the same value, so the meet does.
- `physics::thermal::reservoir` (new): `Reservoir`, `ReservoirReturn`.
- `physics::information::bath` (new): `BathReturn` (the energy given `T·Q`, the entropy `−Q`, the support return,
  all exact forms, so an irrational heat is received exactly; `rational_energy_given` refuses it for a rational
  consumer such as the stress–energy source), `BathEntropy::{Exact, Enclosed}`, `ClosedEntropy`.
- `physics::information::apply`: `ThermalPort` holds a `Reservoir`; `PortApply` gains `entropy_change`, `bath`,
  `first_law_residual`, `closed_entropy`, `closed_entropy_against`; `balances()` now also requires the first
  law's residual to vanish and the closed second law to be certified. Retired by deletion: `bath_after`,
  `bath_entropy` (the posthoc finite-bath return).
- A Lean `Physics/Thermal/Exchange` section 4 states the relations (see §6).

## 5. Erasure scope

[definition] `⌈log₂ m⌉` per merged block (`standing.erasure-is-merge`) is a naming capacity, an upper bound on the
entropy it erases: `H(block) ≤ log₂ m ≤ ⌈log₂ m⌉`, with `log₂ m` only for a uniform block (three members carry
`log₂ 3`, not `2`). A Landauer heat is priced by the conditional entropy of the erased fibre under the admitted
measure (`receiver::release::ProbePartition`'s whole-fibre law). No erasure count is consumed in
`physics::information` or `physics::thermal`, so no erasure owner is added; the atlas rows
`standing.erasure-is-merge` and `floor.landauer-erasure` now state the scope. The reservoir is the bath where
L1's and L3's erasure heats are to be booked (`k_B T ln 2` per bit of that entropy at the reservoir's `T`).

## 6. Obligations for #62

[open] Lean statements written in `lean/Holonics/Physics/Thermal/Exchange.lean`, section 4. They are not claimed
checked: the Lean check has not run on this commit, so the atlas rows are graded `proved-derived`, not
`formal-checked`, and the Rust docs mark them as owed.
- `cell_entropy_lt_reservoir`: `C log(U′/U) < (U′ − U) C/U` for `U′ ≠ U` (from `Real.log_lt_sub_one_of_pos`).
- `drawn_cell_entropy`: the cell giving `T·Q` at `U = C T` has `C log(1 − Q/C)`.
- `finite_bath_destroys_entropy`: `Q + C log(1 − Q/C) < 0` for `Q ≠ 0`, `Q < C`.
- `finite_bath_fixture`: `1/4 + 2 log(7/8) < 0`.
- `reservoir_entropy_limit`: `C log(1 − Q/C) → −Q` as `C → ∞` (from `Real.tendsto_mul_log_one_add_div_atTop`).
- Not written: the joined two-participant protocol (b); the closed account for an irrational heat against a finite
  cell (it needs an enclosure of the cell's energy).

## 7. Recorded failures checked

- A located cause carried unrepaired into a new consumer (lesson 3): repaired at its owner, `information::apply`,
  before L1/L3 book erasure heat against a bath.
- A fixture is evidence of its purpose, never the goal (lesson 12): the failing fixture was kept as it was and its
  refusal is the acceptance; no capacity was tuned until it passed.
- A sum replaced its series (lesson 18): the account reports ensemble, bath and sum.
- Programming words for physics (lesson 19): "balance" is an identity among the legs; "second law" is a decided sign.
- A refusal answered with a larger limit (lesson 9): the finite bath's refusal is not lifted by a larger `C`; the
  defect's shrinkage with `C` is measured instead.
- Authored routine standing for learning: none. No modality enters; the ideal reservoir is an exterior thermal
  boundary, not a task routine.

## 8. Receipts

Isolated target `.local/target` in the worktree `second-law-20261011`, `CARGO_BUILD_JOBS=5`, `--test-threads=4`,
outer `timeout 900` on each command (projection: an unmeasured gate, planned at one to three minutes).
- First full build of `holonics --lib` tests: 38 s of wall time, unmeasured beforehand.
- `bash tools/gate.sh` on the final tree: exit 0 in 21.1 s of wall time (`check` 4.1 s, `guard-lints` 9.0 s,
  `guard-doctests` 8.1 s; ratio of measured to the planned one to three minutes: about one third of the lower end).
  An earlier gate run showed clippy's `result_large_err` on `InformationError`, because the new `BathTemperature`
  variant held two exact rationals; its payload is now boxed and the final run has no such warning in the
  touched files.
- `cargo test -p holonics --lib physics::`: 159 passed, 0 failed, 1.66 s of test time.
- Peak memory was not measured.
- The Lean statements of §6 were not run. They go through the sole validation queue and stay labelled
  "check pending, #62" until it checks them.
