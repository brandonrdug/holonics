# The walkers' host realization: handoff of December 3

This note hands the branch `agent/walkers` to the thread that continues it. It is a working note beside its owner
(`walkers.rs`) and is deleted in the change that lands the host wiring. Refs #404.

## 1. What is done and tested

All eight tests below pass as of this commit (`cargo test -p holonics-engine --lib walkers`, 8 passed, 0 failed).

`crates/engine/src/field/walkers.rs` (the rows, the landmarks, the scan, the local return, the rows' text, the founding
from a ruler's rates text), with `crates/engine/src/field/walkers_ruler.txt` (the ruler's vectors, written by
`research/records/receipts/2026-12-02_unfolding/n1_walk_vectors.py`):

| Test | What it holds |
|---|---|
| `a_forward_walker_reads_a_copy_a_backward_walker_a_reversal_and_a_walker_passes_a_figures_last_place_for_the_ground` | Planted rows: a forward walker offers a copy, a backward walker a reversal, a slip past a figure's last place offers the ground, and a backward walker at its operand's end goes to the mark and offers the mark class (with the move shut it offers the ground). |
| `the_masses_sum_to_the_unit_at_every_place_and_bayes_rule_carries_the_posteriors_share` | On drawn rows the walkers' masses never pass the unit (the mass on none is their complement), the readers' mass by symbol sums to their whole, and after Bayes's rule the readers hold the posterior's share `ρ R(x)/(h P + ρ R(x))` within a grain a walker; with and without the agreement. |
| `landmarks_laid_from_the_written_places_answer_as_the_regions` | At every open place the offer of a walk over the region's landmarks is, bit for bit, the offer of the same walk over landmarks laid from the places before it, so a writer lays them as it writes. |
| `the_rows_text_round_trips` | `to_text` then `from_text` gives the same rows, with and without `agree` and `own`. |
| `the_scan_and_its_return_stand_within_a_grain_of_the_rulers` | Against the ruler (`n1_walk.py` at 793b57bd9, 8 reader moves): `ρ`, the share on the written symbol, the joined code, the own code, and every covector entry within `2^(−16)`. Worst differences read: 2.4 millionths at a mass, 7.2 millionths of a bit at a code, 3.5 millionths at a covector's entry. It founds the rows through `founded_from` under `entries read`. |
| `the_return_is_the_slope_of_the_places_joined_code_with_the_incoming_masses_held` | `returned` against the code's difference at steps of `2^(−6)`, on entries of every block (the mark's move among them), with the incoming masses held. |
| `a_silent_reader_leaves_her_face_a_lone_walker_joins_as_the_mixture_and_an_astray_reader_costs_its_mass` | `voted_terms` against three identities of `lean/HolonicsResearch/HNN/WalkerJoin.lean` (`voted_silent`, `voted_lone`, `voted_astray`), each within a grain. |
| `the_voted_joins_return_is_the_slope_of_its_code` | `Vote::returned` (her logits' covector, the switch's, the shares') against the code's difference. |

`crates/engine/src/face.rs`: `Constitution::voted_terms(hers, shares, rho) -> Option<Vote>` (an associated function, no
`self`), `Vote`, `VoteBack`, `Vote::returned(x)`. `switched_terms` is untouched.

Not rerun after the fourth change: the guard lints (`cargo clippy -p holonics-engine --all-targets --no-deps -- -D
clippy::disallowed_types -D clippy::disallowed_methods -D clippy::float_arithmetic` passed at `d40efa766`, before the
mark's move). Never run on this branch: the whole host suite, `tools/gate.sh`, `tools/gate_nocard.sh`.

## 2. Written but untested

- `WalkerRows::founded_from` under `entries kinds K` (the founding through the fovea's `weigh` rows). Only `entries read`
  is exercised.
- `founded_from` on rates kept before the mark's move (7 reader moves): accepted, laid as the ruler lays them, no test.
- `Landmarks`, `scan` and `returned` on a passage of more than one act with `first != 0`: the ruler's vectors hold one act.
- `cargo check -p holonics-engine` passes with 4 warnings: `voted_terms`, `Vote`, `VoteBack` and `returned` are unused
  until the wiring.

## 3. Not started

- Deliverable 4, the host wiring: nothing is edited in `constitution.rs`, `founding.rs`, `field/scale.rs`, `contact.rs`,
  `adjoint.rs`. No card refusal is written in `crates/engine-cuda`.
- Deliverable 5: no row for `field/walkers.rs` in `docs/THE_ENGINE.md` §12, so `tools/engine_guide_check.py` (gate 1)
  refuses this branch as it stands. No width constant was added, so `WIDTHS.tsv` needs no row; no literal shift of 8 or
  more is used.

## 4. The four changes to the brief

All four are in `walkers.rs` and held by the tests above.

1. A walker's biases are its hand's own; the slopes are shared. In.
2. Every rate row reads the operand `(r̂, q̄)`, row width `2·dw`; the founding through the kinds' rows. In (the kinds' path
   untested, §2).
3. The own comparison is conditional: `q_own(x) = h/A + R(x)`, its covector reaches only the choices among reading
   targets with the incoming masses held. In.
4. The reader's eighth move, to the unit's mark (index 7; `Walk::marked`, `Target::Marks`, `READER_READS = [0,1,2,3,4,7]`).
   In.

## 5. The layout

Rows (`ROWS = 35`, each `2·dw` slopes on `2^(−24)`): reader moves 0..8 (step, skip 1, skip 2, skip 3, next unit, hold,
leave, to the mark), holder moves 8..14, enter 14, hand 15, unit 16..23, figure 23..34, edge 34.
Biases (`BIASES = 165`, on `2^(−16)`): reader `[(hand·8 + move)·4 + next kind]` 0..64, first figure `64 + hand·8 + move`,
last figure `80 + hand·8 + move`, holder `96 + (hand·6 + move)·4 + next kind`, enter 144, hand 145, unit 146..153,
figure 153..164, edge 164. Then `κ` (one word on `2^(−16)`) where `agree` is declared.
Material order: slopes, biases, `κ`. Rows' text: `walkers A D mark M ground G[ agree][ own]`, a line of slopes, a line
of biases, a line of `κ` where declared.

## 6. Where the ruler was ambiguous, and the choice made

- Landmarks: the ruler lays its tables from the whole passage; the engine lays them from the written places only (a
  figure's last place, an open unit's last figure, a figure straddling her act's first place are read as far as written).
- Where the walk starts: at the region's first place, with no reset at an act; `scan` takes `first`.
- The ruler's `psrc` adds `1e-9`; the engine adds nothing: where no reader holds the written symbol the readers' mass is
  gone and the holders keep their share of the rest (`settle`).
- The own code under `given` with `agree`: the ruler forms it from `held` after the agreement and the reading masses
  before it. The engine reads both after the agreement. The two are compared at `κ = 0` only.
- The hand's covector is zero under local credit in both; the engine's rows keep the entry.
- `agree` with the mark: the ruler's agreement block leaves `mrk` out of `r_all`, `p_r` and `z` and does not scale it,
  so its masses sum to `1 + mrk` even at `κ = 0`. The engine weighs the mark's walkers with the other readers. The
  vectors therefore run without `agree` with the mark open, and with `agree` with the mark shut (`cA[:, 7, :] = −40`),
  and the engine's test mirrors that.
- `ℓ` (the agreement's log) is read at `κ = 0` only where the return is kept, so `κ` takes its covector from zero.

## 7. Decisions of the brief the code bent

- The pool's gain is `E_enter / pool` (the ruler's autograd gives it; the brief gave no form).
- The vote is formed as the mixture of her face with the meet on `2^(−62)`, not from a mean numerator; a silent reader
  leaves her face within a grain, not bit for bit.
- The own code under the agreement is read on the masses after it, and its covector holds the tilt.
- The path from the chart map's shares back into the walk, and the path into her read `r̂`, are held: `returned` takes
  the join's covectors (`switch`, `by_share`) and returns the rows' covector only.

## 8. The rates text `founded_from` reads

Head: `walk-rates D <D> scale <s> entries read` or `walk-rates D <D> scale <s> entries kinds <K>`.
Then one line a name, the name followed by decimal numbers (natural-log rates as the ruler holds them):

```
WA <8·D>          reader slopes, row-major by move
WS <6·D>          holder slopes
cA <2·8·4 | 8·4>  reader biases by hand, move, next kind (one set is laid on both hands)
cAs <2·8 | 8>     by the unit's first figure
cAe <2·8 | 8>     by the unit's last figure
cS <2·6·4 | 6·4>  holder biases
w_ent <De>   b_ent <1>
w_dir <De>   b_dir <1>
W_unit <7·De> b_unit <7>
W_fig <11·De> b_fig <11>
w_edge <De>  b_edge <1>
kappa <1>         optional
```

`De = D` under `entries read`; under `entries kinds K` it is `K`, and the caller hands the fovea's rows with `kinds() == K`,
the same width and `weigh` rows. Reader moves in the ruler's order. Rates of 7 reader moves (`WA <7·D>`, `cA <2·7·4 | 7·4>`,
`cAs`, `cAe` `<2·7 | 7>`) are accepted, the mark's `cA` laid a nat under the leaving's with zero slopes. The `share`
argument (a decimal) scales slopes only; `scale` is the ruler's divisor of `r̂`. The operand's `q̄` half is founded at zero.

## 9. The seam for the host wiring

Plan, nothing of it built:

- `Constitution`: `walkers: Option<WalkerRows>`, laid last in the material after the fovea. Add `walkers_len()` and
  `walkers_at()` in `field/scale.rs`; subtract the length in `fovea_at`, `chart_at`, `heard_at`, `word_at`; extend
  `material()`, `material_mut()`, `families_all()` (slopes at `MATERIAL_BITS`, biases and `κ` at `FACE_BITS`) and
  `fan_ins()` (`2·dw`, 1, 1). `walkers: None` in the literal at `founding.rs:27`. Text after the fovea, by
  `to_text` / `from_text`.
- `Learner::with_walkers(rows)` by the pattern of `with_fovea` (`founding.rs` near 1785): refuse without a fovea, where
  walkers stand, or beside a heard join other than the fovea's. The fovea's growth founders that take the fovea as the
  material's end need a refusal where walkers stand.
- The pass (`contact.rs`, the fovea block near 2377): a branch taken only where walkers stand, leaving the block as built
  otherwise. It reads each place's `r̂` by `lane_chart`, fills `out.fovea_codes` and `out.fovea_question`, forms the
  operand `(r̂_t, q̄_t)` (`kinds_question`, zeros where none), lays `Landmarks::of(classes, mark, ground)` and calls
  `scan(exp, marks, acts, operands, face, 0, keep)` with `face(t, c) = (bare[t].masses[c] << 62) / bare[t].total` over the
  bare faces of line 2374. Out: `out.fovea[t]` = the offer's shares (class, share on `2^(−16)`), `out.shares[t]` on
  `2^(−63)`, `out.fovea_rho[t]`, `out.fovea_own_code`, and a new field keeping marks, acts, operands, bare faces and the
  `Scan` for the adjoint, which has no `acts`.
- The face (`face.rs`): a predicate `votes()` and a first arm `Heard::Shares(shares, _, rho) if self.votes()` in
  `face_of_heard` and `readout_face_heard` calling `voted_terms`; `switches()` and `meets()` gain
  `&& self.walkers.is_none()`.
- The adjoint (`adjoint.rs`, `strand_returned_with`): skip `second` where `votes()`; a `dz` arm from
  `voted_terms(..).returned(targets[t])`; `K`'s return stays on `dz`; then `walkers.returned(..)` into
  `g[walkers_at..]` with the vote's `switch` and `by_share`.
- Bit identity where the part is absent: every edit sits behind `walkers.is_some()`; to be shown by the as-built tests
  and a state's text round trip.

## 10. The seam for the card

Refusal only: `Refused("walkers: the card realization is not built")` where a field with walkers is opened in
`crates/engine-cuda` (the place was not found before the handoff).

A place's buffers, for the realization owed:

- Forward in: the classes and their landmarks, the acts, the operand `(r̂, q̄)` (`2·dw` words on the read's grain), her
  bare face on `2^(−62)`, the rows (slopes, biases, `κ`), the carried walk (two hands of readers and holders by place,
  the mark's mass).
- Forward out: the shares by symbol on `2^(−16)`, `ρ` on `2^(−16)`, the own code, the walk after the symbol; where the
  return is kept, the incoming masses, the menus' rates, the pool and the entering mass.
- Return in: the switch's covector and the shares' covectors a place (from `Vote::returned`), the kept forward.
- Return out: the rows' covector in material order (slopes unreleased on `2^(−40)`, biases and `κ` on `2^(−24)`).
