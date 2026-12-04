# The engine

The engine is the attempt that trains: the field law of `holonics_engine::field` in
[`crates/engine`](../crates/engine/src/lib.rs), its card realization `holonics_engine_cuda::hnn::field` in
[`crates/engine-cuda`](../crates/engine-cuda/src/hnn/mod.rs), and the store line's commands in
[`crates/athena`](../crates/athena/src/main.rs). This guide is the route through it, written against the cut of
[THE_CONSOLIDATION](plans/THE_CONSOLIDATION.md) (#603). It names each phase's object, its equations at their widths,
the files and kernels that realize it, its kind of computation, and its Lean and atlas owners. The objects are the
[elementary objects](ELEMENTARY_OBJECTS.md). The derivations are in the dated records each module's first lines link.
[THE_MACHINE](THE_MACHINE.md) states the line the engine serves, and [HNN_FORMULA](HNN_FORMULA.md) its
classical restrictions. A build of the engine is one attempt (CLAUDE.md, Method): this guide describes the attempt
that stands, never the law.

## 1. What it is

A **problem is one relatively complete region**: a stretch of a passage whose resolved sites carry the classes that
arrived and whose open sites are compared with what arrived there. **One constitution is iterated over all of its
sites at once**, `K` ticks, and a receiver's face is read at the open sites. A section is a batch of regions read
together. The learner reads a section, returns the comparison's covector through the operands that produced it, and
deposits it. The state it carries is its constitution, the deposit's two moments, its rates, and the pass's place
over its store ([§5](#5-the-learners-state)).

Every value is a word at a declared grain. Faces, charts and currents stand on `2^(−16)`, material on `2^(−24)`, frames and skins on
`2^(−30)`, a series row's exponential faces on `2^(−62)` with its shares on `2^(−63)`, covectors on `2^(−24)`,
the contact's on `2^(−40)` and the deposit's on `2^(−32)`, and a code's reading on `2^(−20)` bits
([`width.rs`](../crates/engine/src/width.rs)). These grains are declared numbers: each has a row in
[`WIDTHS.tsv`](../crates/engine/WIDTHS.tsv) with its class and its need, read by gate 1 (`tools/width_census.py`), and on
November 21 fifteen of the 64 declared widths are picked and none is derived from a receiver's tolerance (#1088;
[the record](../research/records/2026-11-21_A_WIDTH_IS_A_TOLERANCE_A_WORDS_TOP_GROWS_BY_ITS_CARRY_ITS_BOTTOM_STANDS_WHERE_THE_UNREAD_TAIL_NO_LONGER_MOVES_ITS_RECEIVERS_CODE_AND_THE_LATTICE_RULE_THAT_DERIVED_THE_ENGINES_WIDTHS_WAS_BUILT_IN_OCTOBER_AND_NEVER_TAKEN.md)). Each
of these grains is a count of places under one point, and the point is a gauge: on the line's state W80t the material's own standing
spread stands at `2^(−7.8)`, so sixteen of its twenty-four places lie under it, and fifteen of a state's sixteen are read by nothing
(the lead's reads of November 21). A grain is located from its store's spread at its reader's clock and carried in the state
([the record](../research/records/2026-11-21_A_GRAIN_IS_A_RELATION_BETWEEN_GRAINS_A_WORD_IS_A_COUNT_IN_ITS_STORES_OWN_UNIT_ABOVE_A_TURN_ITS_INTEGRATOR_KEEPS_A_PLACE_IS_PRICED_BY_ITS_RATIO_TO_THE_STORES_SPREAD_AND_RESOLUTION_IS_BOUGHT_BY_AGREEMENT_NEVER_BY_DEPTH.md) §3, §4;
atlas `radix.grain-is-a-relation`). A series releases each product's remainder below its grain to the nearest numerator
before the product enters its sum; a map's row forms its whole sum of products and releases it once (`affine`,
[`adjoint.rs`](../crates/engine/src/adjoint.rs); read November 21). Every sum keeps its terms, so the host
and any partition of the card give the same bits (CLAUDE.md, the precision law). The chains (the carry circles' scan,
the ticks) release at every step and run in their declared order, which is the law's
([the record of November 15](../research/records/2026-11-15_A_VALUE_IS_READ_AT_A_PLACE_A_SUM_IS_ORDERED_ONLY_WHERE_A_RELEASE_IS_A_SECTION_A_CENSUS_CONFIRMS_TO_ITS_OWN_SPREAD_AND_THREADS_RECONCILE_AT_THEIR_CONDITIONAL_INFORMATION.md) §6). The host realization (`Host`) is the reference the card's
bits are checked against. Learning runs on the card.

## 2. The one move

The engine runs one operation over five index sets ([THE_CONSOLIDATION §2](plans/THE_CONSOLIDATION.md#2-the-anchor-one-move)).
The object is the [Ratio](ELEMENTARY_OBJECTS.md#9-ratio): a mass `M` and a current `J` carried as an undivided pair
and divided once, at the receiver that reads it.

```text
step      (M, J) ← (γ M + m,  γ J + m c)        a term of mass m and content c arrives; γ carries what stood
compose   (γ₂, m₂, j₂) ∘ (γ₁, m₁, j₁) = (γ₂ γ₁,  γ₂ m₁ + m₂,  γ₂ j₁ + j₂)     associative for every γ
release   y = J / M                              once, at the receiver; never between steps
```

| Index set | In the engine | `γ` | Kind | Its chart in a discipline |
|---|---|---|---|---|
| the sources a site meets | the contact, `y_i = Σ e_ij D ṽ_j / Σ e_ij` | 1 | sum | attention (`resolvent.attention-chart`, `norm.mass-current-associative`) |
| the sites along a strand | the carry circle, `Q_t = κ_t b_t + γ_t Q_(t∓1)` | a rotor with a leak | chain | the selective scan (`resolvent.ssm-realization`, `tower.field-scan-gate-once-a-site`) |
| the ticks at a site | `x ← x + O y` | 1 | sum | a residual stream (`tower.field-tick-running-mean`) |
| the sections of a lap | the deposit's two moments | `1 − 2^(−r)` | chain | an optimizer's moments (`deposition.rate-temperature-standing-spread`) |
| the states of a lap | the lap's mean | 1 | sum | an average of iterates (`tower.field-lap-mean`) |

Lean holds the pair's associativity at `γ = 1`
(`Computation/AttentionModeCompression:weighted_summary_associative`). The ordered composition's statement and
whether the built carry keeps its bits when cut into blocks are the engine line's
([THE_CONSOLIDATION §11](plans/THE_CONSOLIDATION.md#11-what-the-campaign-leaves-to-the-engines-line)).

**Three kinds of computation.** A **sum** adds terms at `γ = 1` in integers on any partition of the card. A **gate**
is a function of one site alone (a lock's exponent, a carry's `γ` and `κ`), read once a site, every site at once. A
**chain** takes steps at `γ ≠ 1` along an order. Every phase below is one of the three.

## 3. The pipeline

The phases in the order a section runs them. The equations are `field.rs`'s first lines, which state the whole
forward; each module's own first lines carry its derivation. Kernels are named as the kernel sources name them. Every
kernel stands in `kernels/field.cu` but the cavity's six, which stand in `kernels/field_cavity.cuh`;
`kernels/field_moment.cuh` holds the moment kernels' helpers; `field.cu` includes both headers, and the build compiles
one image. The card module named before a kernel is the file under
[`crates/engine-cuda/src/hnn/`](../crates/engine-cuda/src/hnn/mod.rs) that launches it, and a trailing `*` stands for
every kernel of that stem.

| Phase | Object and equation | Host module | Card module and kernels | Kind |
|---|---|---|---|---|
| cut | a stretch of the store's passage and its one state: a keyed draw (`state_of`), the release's own state at a crossing of its octaves (`own_state_of`, the pass's word `own`), or the frontier's (`frontier_state_of`, the pass's words `frontier E`: the context known and the next place alone open, the region ending there; atlas `tower.store-frontier-state`) | [`passage.rs`](../crates/engine/src/passage.rs), [`region.rs`](../crates/engine/src/region.rs), [`codec.rs`](../crates/engine/src/codec.rs) | host only | |
| rings | turned ring sets on the solenoid's periods, `U_(t,m) = e^(2πi (t mod n_m)/n_m)`; still sets `U = 1`; paces and blank clocks | [`navigator.rs`](../crates/engine/src/navigator.rs) | `resident.rs` (a batch's base): `field_paces`, `field_twin_clocks` (the open places of a second stream), `field_skin_addresses`, `field_pframes`; `clock.rs`: `field_clock_fill`, `field_skin_fill`, `field_blank_rates` | gate, a site |
| moment | `s_t = Σ_k ζ^(k−t) D(\|t−k\|) E±(u_k)` at a turned mode: the source enters as phase-carried moments | [`moment.rs`](../crates/engine/src/moment.rs), [`field/moment.rs`](../crates/engine/src/field/moment.rs) | `moment.rs`: `field_moment_strands_all`, `field_moment_admit_paced_all`, `field_moment_prefix_paced_all`, `field_moment_paced_all`, `field_moment_scatter_all`, `field_cavity_moment_all`; `resident.rs`: `field_twin_moment`; `contact.rs`: `field_moment_add*` (a tick's values take their site's moment) | sum over a site's strand |
| open | `x⁰_t = E(u_t) + E₋(u_(t−1)) + E₊(u_(t+1)) + C s_t + b_s`; an open site opens on its moment, a marked site with its mark on the second read; where the opening is compared, the cavity opening through its own lift | [`moment.rs`](../crates/engine/src/moment.rs) | `resident.rs`: `field_open`, `field_echo_apply`, `field_mark_shares`; `moment.rs`: `field_cavity_open` | gate, a site |
| chart | `r̂_t = x_t/‖x_t‖_rms`, `k_t = W_k r̂_t + b_k`, `p_t = W_p r̂_t + b_p`, `v_t = V r̂_t + b_v`; framed `k̃ = U ⊙ k` | [`contact.rs`](../crates/engine/src/contact.rs), [`navigator.rs`](../crates/engine/src/navigator.rs) | `contact.rs`: `field_chart`, `field_affine_tiled_*` (on 32-bit inputs `field_affine_tiled_tc_x32`: each operand's words as four digit planes of eight bits, `field_tc_planes`, summed on the card's integer tensor units, the same integers), `field_affine_two_*`, `field_unit`, `field_unit_probe`, `field_frame`, `field_frame_probe` | gate, a site |
| classes and support | a key's and a probe's shells `Σ_l 3^l σ_l`; `S_i^h` the near field `0 < \|i−j\| < 6` and the far sources whose key's class meets the probe | [`contact.rs`](../crates/engine/src/contact.rs) | `contact.rs`: `field_classes`, `field_sums` | gate, a site |
| contact | `z_ij = 2^(−β) Σ_m [D_m Re(conj(p̃_im) k̃_jm) − D_m² \|k̃_jm\|²/2] − ⌊log₂ \|i−j\|⌋ − ψ_(h,k) ⌊log₂ \|i−j\|⌋` (a still head's falloff the octave of its class's count; `ψ` each head's friction of distance where declared, atlas `contact.friction-of-distance`), `e_ij = 2^(z_ij)`, `y_i = conj(U_i) ⊙ Σ e_ij D ṽ_j / Σ e_ij`, `x ← x + O y + b_o` | [`contact.rs`](../crates/engine/src/contact.rs), [`ratio.rs`](../crates/engine/src/ratio.rs) | `contact.rs`: `field_exposure` (a row's carrier, read before the launch), `field_contact_l3` to `field_contact_l20` (the contact, one kernel a count of the row's limbs), `field_echo_trips`; `resident.rs`: `field_exponential` (the exponential's resident face, once at the upload) and the rows' readings `field_row_currents`, `field_held_rows` | gate (the lock), then sum over the sources; sum over the ticks |
| strand | the pair `x_t ← x_t + W_c (a_t · b_(s(t))) + b_c`; the carry circles `Q_t = κ_t b_t + γ_t Q_(t∓1)`, `γ = γ̂(q)/(1 + d)`, or with the declaration's pump word `Q_t = κ_t b_t + γ_t Q_(t∓1) + η_t conj(Q_(t∓1))` with `γ = γ̂(q)/(1 + d + n)`, `η = p/(1 + d + n)`, `κ = N₀ d/(1 + d + n)` (`carry_gate_pumped`, atlas `contact.pumped-carry`); the triad, on the strand's mates `p_k(t) = α_k(t) β_k(t−1)`, `c^T_k(t) = p_k(t) γ_k(t+1)`, or with the declaration's crossing word every leg at the site, `p_k(t) = α_k(t) β_k(t)`, `c^T_k(t) = p_k(t) γ_k(t)` (`triad_products`) | [`carry.rs`](../crates/engine/src/carry.rs) | `contact.rs`: `field_pair`, `field_pair_gamma`, `field_pair_scan`, `field_pair_scan_face`, `field_triad`; `resident.rs`: `field_carry_gates_read` (a reading). The card's `carry.rs` points a tick's words at the triads' carriers and launches nothing | gate, then chain along the strand |
| level | a level on its news: epochs led by sites, the landmarks of the news below (`ρ_t ≥ σ`), run on their own clock | [`level.rs`](../crates/engine/src/level.rs), [`field/scale.rs`](../crates/engine/src/field/scale.rs) | `resident.rs`: `field_level_news`, `field_level_news_strand` (the news the host cuts the epochs from); `level.rs`: `field_level_chart32`, `field_level_chart32_spans`, `field_level_unchart` | gate, then sum over an epoch |
| face | `z_t(a) = ⟨E(a), R r̂(x^K_t) + b_R⟩ + c_a`, `p̂_t(a) = 2^(z_a) / Σ_b 2^(z_b)` at the open sites; the loud face where declared | [`face.rs`](../crates/engine/src/face.rs) | `resident.rs`: `field_tied_face_tiled`, `field_tied_face_sharp`, `field_face`, `field_face_at_class`, `field_loud_beta`, `field_gather_rows32` (a reading's gather) | gate, an open site |
| comparison | the joint code `(m/K) Σ −log₂ p̂_t(u_t)` over a state's `K` open sites among `m`; a port compared through its coupling | [`face.rs`](../crates/engine/src/face.rs), [`region.rs`](../crates/engine/src/region.rs) | `adjoint.rs`: `field_face_covector`, `field_face_weigh`, `field_face_set` | sum over the open sites |
| return | the covector `p̂ − q` returned through the `K` ticks by the operands that produced each carrier | [`adjoint.rs`](../crates/engine/src/adjoint.rs) | `adjoint.rs`: `field_ratio_adjoint`, `field_current_back`, `field_pace_current_back`, `field_contact_rows`, `field_contact_columns`, `field_spread`, `field_pair_back`, `field_pair_scan_pre`, `field_pair_scan_back`, `field_pair_gate_back`, `field_triad_back`, `field_unit_back`, `field_unit_back_probe`, `field_unframe`, `field_pace_frame_back`, `field_pace_skin_back`, `field_pace_kappa_back`, `field_pace_c_back`, `field_tied_back_e`, `field_tied_back_y_tiled`, `field_loud_back`, `field_mark_back`, `field_mark_rows`, `field_encoding`, `field_moment_accumulate`, `field_twin_take_wide`, `field_twin_clock_back`, `field_add`; `contact.rs`: `field_transposed_tcs` (the tensor units' route; `field_transposed`, the tile form, beside it), `field_outer_*`, `field_outer_bound_*` (the material's covector); `resident.rs`: `field_wide_add`; `moment.rs`: `field_moment_ds_all`, `field_moment_skinned_all`, `field_moment_return_paced_all`, `field_moment_strand_return_all`, `field_moment_pace_back_all`, `field_cavity_terms_all`, `field_cavity_scan_all`, `field_cavity_return_paced_all`, `field_cavity_pace_back_all`; `clock.rs`: `field_blank_dz`, `field_blank_live_scan`, `field_blank_bias_enc`, `field_blank_dy`, `field_blank_lift_read`, `field_blank_dx`; `level.rs`: `field_level_chart64`, `field_level_chart64_spans`, `field_level_unchart` | the forward's kinds, reversed |
| deposit | the two moments of the covector at `2^(−3)` and `2^(−8)`, then each entry's step `m/(⌊√v⌋ + 1)` at `2^(−rate)`. The rate is the learner's one `rate_bits`, unless its state carries a `parts` line (a founded part's octaves under it) or a `rates` line (an entry's own); no command and no law moves a part's octave (`RateParts::updated` and `part_travel` are called by tests alone). Where the state carries them, a step's remainder under the entry's grain is kept for the next section (`remainder`) and each entry relaxes by `2^(−leak)` of itself after its step (`leak`) | [`deposit.rs`](../crates/engine/src/deposit.rs), [`learner.rs`](../crates/engine/src/learner.rs) | host, beside the card | chain over the sections |
| mean | the mean of the states after each section since the last save, the state a line's level is read from (`MEAN.k`) | [`deposit.rs`](../crates/engine/src/deposit.rs) (`MaterialMean`) | host | sum over a lap |
| release | the writer: every answer place opened beside the known prompt, resolved by octaves of distance from it, each drawn from its face on the read of the region as it stands | [`release.rs`](../crates/engine/src/release.rs) | the forward's kernels, one read a place | chain over the reads |

**The parts a state may carry beside these.** The table is the forward through the parts that the declaration's
words up to `hnn-field-v14r` name ([§4](#4-the-declaration)). A state may carry the parts below, each written in the
state's text ([§5](#5-the-learners-state)) and founded by a command of [§7](#7-the-commands); a section runs each part
its state carries, at the phase named. Each paragraph is stated from its owner's code and first lines, which carry the
derivation and the readings the part was founded on, and the record named is the one those lines cite. The names
`fovea`, `facet`, `asker` and `units` are the code's, and `p_her` is the field's own face at a place, as the code
writes it. A card kernel is named with the card module that launches it, as in the table.

- **The rings' fades** (the rings and the moment). Under the declaration's fade word ([§4](#4-the-declaration),
  `hnn-field-v14s`) each turned ring's fade is a state of its own: turned slot `s`'s skin is
  `e^(−2π γ_s |σ_i − σ_j|/n_s)` with `γ_s = 2^(ℓ_s)` e-folds a radian of its own turn, `ℓ_s` read through the
  temperatures' chart (`Loci::fade`); without the word the skin's constant holds every ring at `e^(−2π)` of itself over
  its own turn. The word's second bit gives each paced head a fade rate a class: the skin's clock steps by
  `|κ_h(t) + ρ_h[u_t]|` where the turn's steps by `κ_h(t)` (`Loci::fade_rate`). Its third forms every turned slot's
  moment again at a second fade `γ′_s` and reads it into the opening through a chart of its own, `C′`
  (`Loci::twin_fade`, `Loci::twin_face`). Host: [`declaration.rs`](../crates/engine/src/declaration.rs)
  (`Declaration::fade`, `fade_rate`, `twin`), with the moment's modules. Card: `moment.rs` runs the moment's and the
  cavity's kernels again on the second fades' words (`SecondFade`); `adjoint.rs`: `field_pace_fade_back` (the fade
  rates' covector, summed by class). Record:
  [the rings' fades](../research/records/2026-11-24_HER_RINGS_HOLD_THEIR_FADES_AS_HER_OWN_STATE_THE_RING_OF_SIXTEEN_CARRIES_THE_COUNT_OF_A_SIX_LETTER_WORD_AND_HALF_ITS_FADE_BUYS_HALF_THE_OPENING_FOR_A_FIFTH_OF_THE_PRICE.md)
  §1, §11, §12.
- **The symbol's word** (the encodings' rows; the deposit). A symbol `u`'s row in each encoding table (`enc`, `before`,
  `after`) is a series grouped by the rings its terms read, `E(u) = Σ_j F_j[r_j(u)] + … + F(u)`. The tables' entries hold
  the series' sum, so every forward on the host and the card reads them as it did. The first-order terms are rows on a
  few pairwise coprime rings of periods `m_j`, `m_j` rows of the table's width a ring, each shared by every symbol at
  its residue (periods 5, 7, 8 and 9 as `found-word` lays them, 29 rows a table); they are material read by no forward.
  A section's covector reaches them by the fold `γ_j[r] = Σ_(u: r_j(u) = r) γ(u)`, they take their own deposit on their
  own moments, and their step is added to the step of every symbol at their residue (`unfold`); under the word `pure` a
  table's row takes no step of its own. A symbol's residue on ring `j`, its key, is `u mod m_j` on its class's own
  index, or a key handed at founding. This build holds the key fixed; its location by deposition is stated as owed in
  the module's first lines. Under `five` the word ties the two moment tables too, under `six` the unit bank's readout.
  Host: [`field/symbol_word.rs`](../crates/engine/src/field/symbol_word.rs), with the fold and the unfold in
  [`learner.rs`](../crates/engine/src/learner.rs)'s section step; the card launches nothing for it. Atlas
  `code.symbol-word-located-rings`; Lean `Compression/SymbolWord`. Records:
  [a move is fixed on the span of the rows it moved](../research/records/2026-11-30_A_MOVE_IS_FIXED_ON_THE_SPAN_OF_THE_ROWS_IT_MOVED_A_KIND_IS_CALLED_BY_THE_SYMBOLS_ITS_RECORDS_ARE_MADE_OF_AND_A_DRAWN_COUNT_OF_RECORDS_CARRIES_A_RECORDS_ADDRESS_TO_EVERY_DEPTH.md)
  §5, §6;
  [a move reaches a symbol by the identity it shares](../research/records/2026-11-30_A_MOVE_REACHES_A_SYMBOL_BY_THE_IDENTITY_IT_SHARES_WITH_THE_SYMBOLS_THE_MOVE_WAS_SHOWN_ON_A_WORD_ADDED_BESIDE_PRIVATE_ROWS_CARRIES_NOTHING_AND_THE_KEY_THAT_CARRIES_CUTS_ACROSS_THE_CLASSES.md)
  §3 to §7.
- **The circle bank and its chart** (the strand; the face). A bank is carry circles at prime periods
  (`carry::bank_periods(lo, hi)`: from the first prime at or past `lo` up to `hi`, each period the first prime at or
  past the one before times `1 + 1/(2π)`), two circles a period, one scanned from each side. Each is founded as a free
  turn that closes in its period and holds two of its turns (`carry::bank_chart`): its turn row and its leak row at
  zero, its biases at the period's chart, its drives drawn and its columns of `W` at zero, so every face is the field's
  before the bank. The bank's circles are the field's last carry circles and run in the strand's scan. They reach the
  face through the symbols' chart: at a strand's open place the logits take
  `z(a) += rel(Σ_j χ_j(a) s_j, 16)`, `s_j = Σ_(k<B) rel(w_kjr Re Qm_k + w_kji Im Qm_k, 16)`, with `Qm_k` circle `k`'s
  charge as it stands before the place at the last tick, `χ` (`[A][J]`) one column a circle's part shared by every
  symbol, and `w` (`[B][2][J]`) the chart's columns, founded at zero. A column of `χ` with its column of `w` is a facet:
  its symbols' side and its circles' side. A facet also drives the circles it reads (`ChartRows::drive`, the transpose
  of its read, joined to each circle's drive before the coupling), and the chart's covector returns through the
  circles' scan as well as into its columns (`ChartRows::charges_returned`, since December 1). Where the chart reads
  the balance, each circle's charge is read beside its own charge one period back,
  `ΔQm_k(t) = Qm_k(t) − Qm_k(t − P_k)`, through columns of its own. The columns are founded by one tension read
  (`found-chart`) and facets from the field's own tension, the pool founding (`found-facets`; atlas
  `contact.pool-founding`, `contact.tension-founds-face`). Host: [`carry.rs`](../crates/engine/src/carry.rs),
  [`founding.rs`](../crates/engine/src/founding.rs) (`Constitution::with_circle_bank`),
  [`field/chart.rs`](../crates/engine/src/field/chart.rs). Card: `resident.rs`: `field_chart_s`, `field_chart_logits`;
  `contact.rs`: `field_facet_drive`; `adjoint.rs`: `field_chart_g`, `field_chart_back`, `field_chart_bal_back`,
  `field_chart_chi_back`, `field_chart_dq`, `field_chart_dq_back`, `field_facet_drive_back`. These share a stem with
  the site's chart (`field_chart`, the table's chart phase) and are this part's. Records:
  [the bank](../research/records/2026-11-30_A_PERIOD_IS_CARRIED_BY_A_CIRCLE_THAT_RINGS_THROUGH_ITS_OWN_TURN_HERS_FORGET_IN_TWO_SAMPLES_A_BANK_AT_PRIMES_SPREAD_BY_ITS_BAND_CARRIES_A_VOICE_AND_THE_WOVEN_PRODUCT_CANCELS_A_VOTES_SCATTER.md)
  §3;
  [the symbols' chart](../research/records/2026-11-30_A_STRING_IS_READ_THROUGH_ITS_SYMBOLS_CHART_STRINGS_JOIN_WHERE_IDENTICAL_ONES_COUNT_ONCE_A_SHARED_CLOCK_BOUNDS_THE_DRIFT_A_CHAIN_WALKS_AND_A_CHANGE_OF_TEMPO_SHIFTS_THE_BANK.md)
  §2, §4 (#1314);
  [the facets' two sides](../research/records/2026-12-01_A_PART_IS_EXPRESSED_WHILE_ITS_TENSION_PAYS_ITS_UPKEEP_AT_ONE_PRICE_A_CENTER_IS_A_LIMB_WHOSE_PORTS_ARE_HER_OTHER_PARTS_AND_IT_JOINS_TWO_LIMBS_AT_THE_CLOCK_THEY_SHARE_THROUGH_A_STORE_THAT_COVERS_THEIR_LAG.md)
  §2, §3;
  [the facets' founding](../research/records/2026-12-01_HER_FACETS_ARE_FOUNDED_FROM_HER_OWN_MUTUAL_LOSS_A_HANDED_CLOCK_RUNS_PAST_ITS_STOP_AND_A_FACET_THAT_DRIVES_THE_CIRCLES_IT_READS_RETURNS_THROUGH_THEM.md)
  §2 to §6.
- **The level's units** (the level). The level's line names each part the level carries
  ([§5](#5-the-learners-state)); [`field/scale.rs`](../crates/engine/src/field/scale.rs) holds the level and states
  each word at its field of `Scale`.
  - *The unit as a strand face* (`strand`). The restriction sums each known site's symbol word on the fine field's
    rings' phases counted from the epoch's site (`strand_face_terms`), in place of the six harmonics of the news phase.
    The level's receipt at its own grain (`receipt`, with `inside`), its own face lane on the fine field (`lane`) and
    the row out (`rowless`, under which the level adds nothing into the fine states) are words of the same line.
  - *The store* (the `units` and `rise` lines; [`field/units.rs`](../crates/engine/src/field/units.rs)). A unit is a
    closed run of the places' symbols, founded whole as a part of the level. The cut is the peaks of the mean news
    after the runs of one and two symbols ending at each place, held by the rise store on the residues of two coprime
    primes, so a recurring span is cut alike at every meeting. A unit's marks stand by length at its word's residue on
    each ring: a count, the words' sum, their squares' sum, the evidence and the saving. A closed epoch of 2 to `L`
    symbols is founded at a crossing where `(n̂ − 1)(c − log₂(U + 2)) > log₂|P| + 1`, its saving over the pool's choice.
    Nothing here is stepped by a deposit. Card: `resident.rs`: `field_level_rise_expect` (the face's expectation of the
    store's mean news at every place, read to the host, which names the ends).
  - *The slow store* (`bank P,…`; `Scale::bank`). Rings beside the level's state at the named periods, each charged
    once by every closed epoch's restricted state before the level's ticks and each with its fade held as state; the
    prolongation reads them through `B_bank`, founded at zero. Card: `level.rs`: `field_level_bank_scan`,
    `field_level_bank_sum`, `field_level_bank_back`.
  - *The face over the next unit* (`face P₀ P₁`; [`field/unit_face.rs`](../crates/engine/src/field/unit_face.rs)).
    After a closed epoch the level's read after its ticks reads a lane on each of the store's two rings,
    `L_i(r) = release(Σ_c W_i(r, c) x̂¹_c, 24) + b_i(r)`; the held units' joint is
    `z(u) = L₀(w_u mod p₀) + L₁(w_u mod p₁)`, with an escape of its own. Its covector enters the face's own blocks, and
    under `through` the level's ticks and its restriction's material as a stream that stops there. Under `bankface` the
    slow store's read enters the face through `B_face`.
  - *The join* (`join`; [`field/unit_join.rs`](../crates/engine/src/field/unit_join.rs)). At a known place a held unit
    continues, the field's face is joined to the level's news over it by a product,
    `p(x) = p_her(x) · r(x)^λ / Z_λ`, `λ = g + a ρ`, with `g` and `a` at zero at founding, where the join is her face
    as it stands.
  - *The count* (`count`; [`field/unit_count.rs`](../crates/engine/src/field/unit_count.rs)). Each held unit's bias is
    `log₂ (n_u + Σ_o κ_o c_(u,o))`: its slot is charged by each epoch's held successor and fades on ten octaves of the
    level's clock (2 to 1,024 epochs), `κ_o = 2^(η_o)` (atlas `hnn.leaky-count`).
  - *The unit bank* (`unitbank A`; [`field/unit_bank.rs`](../crates/engine/src/field/unit_bank.rs)). Four circles
    (`BANK_CIRCLES`) tick once at each closed epoch of the known stream:
    `Q_c(e) = g_c(e) Q_c(e − 1) + (1 − g_c(e)) w(u_e)`, the drive `w(u_e) = D₀[r₀(e)] + D₁[r₁(e)]` the epoch's rows at
    its word's residues whether the store holds it as a unit or not, the gate `g_c` set by the closing unit's content
    and the charges the bank holds. At each known place the face is joined by `p(x) = p_her(x) 2^z(t, x) / Z`,
    `z(t, x) = release(Σ_c φ_c(t) · R_c[x] · Q̂_c(e − 1), 54)`, each circle at the weight `φ_c(t)` the place's own
    density sets (the asker); the readout `R` is founded at zero.

  The face, the join, the count and the unit bank run on the host beside the card: `level.rs`'s `unit_face_host`,
  `unit_join_host` and `unit_bank_host` run the engine's own `face_read`, `strand_join`, `strand_bank` and
  `strand_count_terms` on the level's read the card formed. Records:
  [a unit is founded by its saving](../research/records/2026-11-27_A_UNIT_IS_FOUNDED_BY_ITS_SAVING_OVER_ITS_POOLS_CHOICE_HELD_BY_A_LEAKY_COUNT_AND_MOVED_AT_ITS_OWN_MEANS_RATE.md)
  §10, §11;
  [units founded on the level](../research/records/2026-11-28_UNITS_FOUNDED_ON_THE_LEVEL_CUT_A_RECURRING_WORD_LESS_ALIKE_THAN_HER_NEWS_AND_THE_RISE_OF_HER_MEAN_NEWS_AFTER_A_RUN_CUTS_IT_ALIKE_IN_97_OF_100_MEETINGS.md)
  §5 to §8, §11, §14, §17, §19 to §21, §23, §24;
  [the bank's gate](../research/records/2026-11-29_A_DIVISION_IS_A_CUT_THE_MODULO_IS_CANONICAL_THE_REMAINDER_IS_A_SECTION_ITS_SIGN_IS_THE_DIRECTION_OF_ITS_NEXT_CARRY_AND_A_BLOCK_DIVIDED_BY_ITS_PORTS_LEAVES_THE_COVARIANCE_OF_THE_LAWS_THAT_SHARE_IT.md)
  §10;
  [the asker's weight](../research/records/2026-11-30_THE_BANKS_READING_IS_ONE_VECTOR_AN_EPOCH_SO_IT_GAINS_AT_THE_VERBS_PLACES_AND_PAYS_AT_THE_SUBJECTS_WORD_EDGES_ONE_STRENGTH_KEEPS_THE_ASKING_PLACES_SHARE_AND_A_PLACE_SETS_ITS_OWN_WEIGHT_FROM_ITS_DENSITY.md)
  §4;
  [the gate reads the charges](../research/records/2026-11-30_A_GATE_OF_THE_UNITS_CONTENT_TAKES_A_WORD_ALIKE_WHEREVER_IT_STANDS_SO_THE_LAST_TAKEN_NOUN_WINS_THE_BANKS_GAIN_IS_HER_MISS_TIMES_ITS_SHIFT_AND_WHAT_TELLS_A_HEAD_FROM_A_LATER_NOUN_STANDS_IN_THE_CHARGES_THE_GATE_NOW_READS.md)
  §5.
- **The heard rows** (the face). At an open place `t`, one head's row at one tick (`heard TICK HEAD`) carries the
  encodings of the symbols it hears into the lift the tied face reads, under a gate read from the place's own state:
  `v_t = rel(Σ_j p_j E[u_j], SHARE_BITS)`, `g_t = rel(Σ_i a_i r̂_t[i], 24) + b`, `y_t += rel(g_t v_t, 16)`. With `a` and
  `b` at zero every face reads as before. Under `shares` (`HeardJoin::Shares`) the same row, read by symbol
  (`π_t[u] = Σ_(j: u_j = u) p_j`), joins the face as a second face under one budget of mass: the block's gate is the
  budget's logit `ℓ_t`, the heard face's share is `g_t = 2^(ℓ_t)/(1 + 2^(ℓ_t))` held a grain under one, and the joined
  share of the written symbol is `(1 − g σ) p(x) + g s[x]`. A block at zero is then the equal budget, each face holding
  one half at an open place whose row holds a symbol. Under `weave` the strings at further ticks and heads are woven
  with the block's own, the second face reading the product of their pointings (`woven_joint`). Under `fovea`
  (`HeardJoin::Fovea`) the second face is the fovea's shares, below. Host:
  [`field/heard.rs`](../crates/engine/src/field/heard.rs) (the block), [`face.rs`](../crates/engine/src/face.rs)
  (`heard_gate`, `heard_mix`, `heard_joined`), [`adjoint.rs`](../crates/engine/src/adjoint.rs). Card: `resident.rs`:
  `field_heard_bins`, `field_heard_gate`, `field_heard_lift`, `field_heard_join`, `field_heard_meets`,
  `field_heard_woven`; `adjoint.rs`: `field_heard_back_*`, `field_heard_second`, `field_heard_second_dr`,
  `field_heard_woven_back`, `field_heard_woven_grips`. Record:
  [a move reaches a symbol by the identity it shares](../research/records/2026-11-30_A_MOVE_REACHES_A_SYMBOL_BY_THE_IDENTITY_IT_SHARES_WITH_THE_SYMBOLS_THE_MOVE_WAS_SHOWN_ON_A_WORD_ADDED_BESIDE_PRIVATE_ROWS_CARRIES_NOTHING_AND_THE_KEY_THAT_CARRIES_CUTS_ACROSS_THE_CLASSES.md)
  §13, §14 (the rows in the lift), §18, §19 (the second face and its budget).
- **The fovea** (the face). A second read, laid at the place of most coincidence evidence. At an open place `i` each
  hypothesis gathers the code the field's own face gave the places that agree with it: a held lag `d` gathers
  `E_d = Σ_(k ≤ R_d) code_(i−k)` over the run `u_(i−k) = u_(i−k−d)`, a disagreement ending it, and takes the weight
  `2^(E_d)` in a partition with the hypothesis of no source (weight one). The read is the shares
  `f_i(c) = Σ_(d: u_(i−d) = c) w_d / Σ w` on `2^(−16)`.
  - *Its kinds* (`fovea::Kind`), in the order the code lays them: the held lags; the mirrors (the lags that grow by
    two, the word `mirror`); the centres of the prior relative to the act (`prior H`, one log-weight a centre, at
    zero at founding); the close (`edged`); the run from the head edge (`headedge`); under `units` the first and last
    places of the last four units (`UNIT_DEPTH`) and the run begun at an edge; the key (`keyed`); the slip (`slip`,
    with the boundary chart's ground); the figures (`figured`, with the ground, in place of the slip): the first and
    last places of the last six figures (`FIG_DEPTH`, a figure a run of places off the ground, counted from its unit's
    end) of each of the last four units, 48 addresses each weighed by three grades (its unit, its figure, its edge:
    `fig_grades`, twelve grades in all), and the run begun at a figure's edge as a kind of its own.
  - *Its weighing* (`weighed`). Each kind adds to its evidence a log-weight read from the field's own read at the
    place, `ℓ_k = rel(⟨a_k, r̂⟩, 24) + b_k`, founded at zero; under `asked` the kinds' slopes read the question too
    (`question`, `head`, `headface` and `headswitch` say which read of it), and under `own` the kinds take the fovea's
    own comparison.
  - *Its join into the face*, three forms. Through the read symbol's word: `r = rel(Σ_c f_i(c) E(c), 16)`,
    `y = rel(K r, 16)` with the map `K` (`[D][D]`) founded at zero, and the logits take `z(a) += rel(⟨E(a), y⟩, 16)`.
    As a second face under the heard block's budget (`heard TICK HEAD fovea`): the gate reads the place's read and
    the fovea's top evidence through a weight `κ`. And under that budget, in place of its gate, either the meet
    (`meet`: the two receivers' log-pool, each weighed by the inverse of its own entropy at the place) or the switch.
  - *Its switch* (`switched`). The face `p` and the fovea's own face join as evidence added, `m ∝ p f′`,
    `f′ = (1 − ρ) u + ρ f` with `u` the uniform face, and whether the fovea applies is read from the question:
    `ρ = σ₂(rel(⟨a′, q̄⟩, 24) + b)`, `q̄` the question's mean read of the act the place stands in. Under `running` the
    switch's log-odds is charged along the act by each written place's evidence for the fovea; under `placed` it also
    takes slopes over the field's own read at each place; under `gained` the key `(a′, b)` carries its own gain, a covariance stepped an act at a time
    (`FoveaRows::gain`, `gain_step`).

  Host: [`field/fovea.rs`](../crates/engine/src/field/fovea.rs), with the joins in
  [`face.rs`](../crates/engine/src/face.rs). Card: `resident.rs`: `field_fovea_codes`, `field_fovea_weights`,
  `field_fovea_shares`, `field_fovea_logits`, `field_fovea_bins`, `field_fovea_gate_top`, `field_fovea_kind_terms`,
  `field_fovea_question`, `field_meet_join`, `field_switch_rho`, `field_switch_evidence`, `field_switch_join`;
  `adjoint.rs`: `field_fovea_dyr`, `field_fovea_kback`, `field_fovea_prior_back`, `field_fovea_gate_top_back`,
  `field_fovea_kinds_back`, `field_fovea_kinds_sum`, `field_fovea_kinds_dr`, `field_meet_scale`,
  `field_meet_kinds_back`, `field_switch_kinds_back`, `field_switch_row_questions`, `field_switch_own`,
  `field_switch_sum`; the figures' addresses take the last 48 of a place's hypothesis slots in `field_fovea_weights`,
  and `field_switch_kinds_back` and `field_switch_own` return each address to its three grades. Records:
  [attention as two receivers, moved as a fovea](../research/records/2026-12-01_GROWTH_IS_PLAY_A_JOINT_WIGGLE_READS_THE_WEAVE_A_SHAKEN_GRIP_HOLDS_A_BALANCE_AND_ATTENTION_IS_TWO_RECEIVERS_CALIBRATED_BY_HER_OWN_ACT_AND_MOVED_AS_A_FOVEA.md)
  §4;
  [the fovea's builds](../research/records/2026-12-01_HER_FACETS_ARE_FOUNDED_FROM_HER_OWN_MUTUAL_LOSS_A_HANDED_CLOCK_RUNS_PAST_ITS_STOP_AND_A_FACET_THAT_DRIVES_THE_CIRCLES_IT_READS_RETURNS_THROUGH_THEM.md)
  §6.5 to §6.17;
  [the meet and the switch](../research/records/2026-12-02_A_NEWBORN_STORE_LEARNS_AT_ITS_OWN_UNCERTAINTY_SO_A_SHARED_ROUTE_IS_SELECTED_BY_ITS_GAIN_AND_A_LEAK_PRICES_ROUTES_ONLY_IN_THE_LONG_LIMIT.md)
  §6.
- **The walkers** (`walkers`): the reader as one walk over the written passage, in place of the fovea's kinds and switch.
  A population of walkers of two hands stands on the passage's places; a reading walker steps, skips one to three
  grounds, goes to the next unit, holds, leaves or goes to the unit's mark, and a holding walker stays, reads on, comes
  back from a ground or leaves, each menu a face of rates read from `(r̂, q̄)` (her read at the place and the question's
  read as the kinds' key takes it) at the place's landmark address (unit, figure, edge, hand). New walkers enter at
  landmarks. At each open place the walk offers the readers' mass by the symbol each would read, and after the symbol is
  written Bayes's rule settles every walker by whether it read it. Her face votes among what the walkers offer,
  `q(u) = p(u)((1 − ρ) + ρ f(u)/⟨p, f⟩)` (`Constitution::voted_terms`), and the vote's return credits each rate at its
  own place (`WalkerRows::returned`), the incoming masses read and never trained through. The fovea's map over the read
  symbol's word stays, read through the walk's shares. Founded from a ruler's fitted rates (`WalkerRows::founded_from`,
  the word `found-walkers`), laid last in the material, refused beside a growth.

  Host: [`field/walkers.rs`](../crates/engine/src/field/walkers.rs), with the vote in
  [`face.rs`](../crates/engine/src/face.rs) and the scan in the strand's pass. Card: `resident.rs`: `field_walk_gather`
  (her face's mass at each region's class list), the scan on the host inside the card run (`WalkerRows::scan`, a region
  a scan), `field_vote_join`; `adjoint.rs`: `field_vote_back`, with `WalkerRows::returned` on the host (parity:
  [the receipt](../research/records/receipts/2026-12-03_walkers_card/README.md)). Lean: `HolonicsResearch.HNN.WalkerJoin`. Record:
  [a reader is one walk](../research/records/2026-12-03_A_READER_IS_ONE_WALK_OVER_THE_WRITTEN_PASSAGE_ITS_WALKERS_MOVE_ENTER_AND_DIE_BY_BAYES_HER_FACE_VOTES_AMONG_THEM_AND_THE_JOIN_AS_BUILT_IS_THAT_JOIN_AT_A_SWITCH_HER_OWN_FACE_MOVES.md).
- **The ring** (`ring`; the Opus lead's order of December 3, R1): a closure on rings coprime to the radix over every place of
  every region. A figure (a maximal run off the boundary chart's ground inside a unit: a numeral, a word) carries a density over
  `ℤ/q` on each ring `q = 7, 9, 11, 13`, reset at a ground or a unit's mark and stepped at every other place by the swing
  `x ↦ b·x + d`: a permutation by the stride's face `β` (over the units of `ℤ/q`, read from her read at the figure's first place
  and held), then the written symbol's located kernel `K_c`. A unit keeps its last four closed figures' densities as stores; at
  the figure's first place three addresses over them (`α`, `β′`, `γ`, Gibbs weights from her read) mix the two operands and the
  operator, whose last class indexes a density over four slots, and `Q = Σ_o w_o T_o(Σα S, Σβ′ S)` predicts the closing residue.
  At every compared place her face is joined, `p′(a) ∝ p(a) 2^z(a)`, `z = log₂(1 − g + g 2^L(a))` (the closure against its foil:
  with weight `g` the figure closes at `a`, with `1 − g` it stays open), `L(a) = Σ_q (log₂ q⟨P_a, Q⟩ − log₂ ΣP_a ΣQ)` in integers
  and `g` a gate from her read, so founded at zero (`RingRows::founded`, the word `found-ring`) every face is hers, bit for bit.
  Its return runs back through the gate, each figure's steps (the kernels, the stride), the tables, the operators and the
  addresses, and the stores into the figures they are. Laid last in the material, after the walkers.

  **The check one place ahead** (the Opus lead's order of December 4, R2). Where the rows carry two more lines, `located` (the
  symbols `S` the menu found a pivot for) and `ahead` (a head over her read, its slopes then its bias, laid after the biases), the
  join weighs a figure that closes one place after the candidate: `P_ac = K_c ⋆ perm(P_a)` and `L(ac) = Σ_q log₂ q⟨P_ac, Q⟩` for
  `a, c` in `S`, `r1(a) = log₂ mean_c 2^L(ac)` (zero off `S` and at the ground and the mark), `(open, g0, g1) = softmax₂(0, h0, h1)`
  with `h0` the gate and `h1` the ahead head, and `z = log₂(open + g0 2^L(a) + g1 2^r1(a))`. Since the rings tell apart every value
  under 9,009, only the true leading digit of a two-place answer has a next digit with which the figure closes on all four. Where
  `g1` reads zero at a place, the place takes the join above unchanged, bit for bit (a shut ahead head is the law without it).

  **The write-back** (the Opus thread's order of December 4, arm A). Where the rows carry a `write` line (two encodings `E_w`,
  `E_q`, each `[Σq][D]`, laid last), the ring joins no face: it writes into the medium. Each figure opens on the medium at the place
  before its first place, read as her read is; where a figure closes its closed densities go in through `E_w` at that place, on the
  known and the open site, and at each of its places its prediction goes in through `E_q` on the open site, before the ticks
  (`RingRows::scan_written`, on the card after the medium is formed, `resident.rs`, and in the host's strand pass). Her field deposits
  from her own face; the ring takes the medium's covector at its sources (`RingRows::returned_written`, fetched where the card's reverse
  ends). With `news` in place of `write` each encoding writes its density's news over its flat part, `q (P − P₀)` a ring, so a figure
  that closes flat writes zero; with `held` after it, the ring's own rows take no covector and only the encodings deposit (arm A3).

  Host: [`field/ring.rs`](../crates/engine/src/field/ring.rs), joined in the strand's pass (`contact.rs`) and returned in
  `adjoint.rs` (the ring's residual stands in the plain, switched and met branches; refused beside the vote, the heard second face,
  a level's join or a unit bank). Card: `resident.rs`: her faces and reads fetched once the faces stand, the scan on the host
  beside the card, the joined faces written back over hers, and the return kept for the run's end (`ring_cov`).

The card's resident realization ([`resident.rs`](../crates/engine-cuda/src/hnn/resident.rs)) opens a region batch,
uploads it, holds the pools and implements `Realization`; [`card.rs`](../crates/engine-cuda/src/hnn/card.rs)
owns the context, the module, the stream and the census; [`profile.rs`](../crates/engine-cuda/src/hnn/profile.rs)
holds the launch records and the yardsticks (`field_yard_*`, `field_series_check`). A ruler
([`ruler.rs`](../crates/engine/src/ruler.rs)) reads the machine without changing what the state carries or the deposit
consumes.

The Lean owners of the phases stand under `lean/Holonics/HNN/`: `Moment`, `RangedMoment` and `ReframedMoment` (the
moment), `Contact` and `ContactBreak` (the contact), `CarryGate` (the carry circle's passivity), `TriadGauge` (the
triad), `TickBlocks`, `TickFamily` and `TickStanding` (the ticks), `ReleaseRun` (a read that releases a run), and
`lean/HolonicsResearch/HNN/ReadsTwice` (the second read).

## 4. The declaration

The declaration is the field's head line, written and read by `Declaration::to_text` and `from_text`
([`declaration.rs`](../crates/engine/src/declaration.rs)). Its head word names the last part the field declares, and
each head word's line is the line before it with one word more:

| Head word | Words after it | The word it adds |
|---|---|---|
| `hnn-field-v14` | 11 | alphabet, width, heads, modes, still, contacts, ticks, frames, reach, lanes, depth |
| `hnn-field-v14e` | 12 | carry `C`, more than zero |
| `hnn-field-v14f` | 13 | triads `J`, more than zero; `C` is written even at zero from here on |
| `hnn-field-v14g` | 14 | the opening's word, `1` |
| `hnn-field-v14j` | 15 | the junction's word, `1`; the opening's is `0` or `1` from here on, as each later line writes the flags before its own |
| `hnn-field-v14m` | 16 | the mark's word, `1` |
| `hnn-field-v14l` | 17 | the loudness's word, `1` |
| `hnn-field-v14x` | 18 | the crossing's word, `1`; it needs triads |
| `hnn-field-v14c` | 19 | closed `E`, more than zero; the crossing's word is `0` or `1` |
| `hnn-field-v14p` | 20 | the pump's word, `1`; closed `E` is written even at zero |
| `hnn-field-v14q` | 21 | the lane leak's word, `1`; the pump's is `0` or `1` |
| `hnn-field-v14r` | 22 | the friction's word: `1`, each head's friction of distance (`ψ`, two a head, `Loci::friction`); `2`, with it read from the receiver's own state (`a_h`, a row of `D` a head, `Loci::friction_gate`); the leak's is `0` or `1` |
| `hnn-field-v14s` | 23 | the fade's word, a sum: `1`, each turned ring's fade its own state (`Loci::fade`); `2`, each paced head's fade rate a class (`Loci::fade_rate`); `4`, each turned ring's second fade and its chart (`Loci::twin_fade`, `Loci::twin_face`); the friction's is `0`, `1` or `2` |

A field writes the first of these lines that holds everything it declares. `hnn-field-v13` (ten words, no depth) is
read as a field with no depth ring. `hnn-field-v14k` and `hnn-field-v14t` are refused: their states are receipts.

Each word with the part it sizes (CLAUDE.md, Method: a size belongs to its part). The value is the store line's, in
the state its laps start from since November 18 (lap 70's): `hnn-field-v14m 244 128 4 8 2 128 4 4 3771 4 0 32 0 1 0 1`.
The worked example of this section and the counts of the next are that state's, of November 18; a state founded since
carries further words and lines ([§3](#3-the-pipeline), the parts a state may carry; [§5](#5-the-learners-state)).

| Word | Value | What it sizes |
|---|---|---|
| alphabet | 244 | `A`, the face's classes; each encoding (`E`, `E₋`, `E₊`) carries one row more, the open place's |
| width | 128 | `D`, one row length every block shares, read in `lanes` registers of `D/lanes`; reached by copies ([THE_CONSOLIDATION §10](plans/THE_CONSOLIDATION.md#10-declared-extents-that-stand-in-for-laws)) |
| heads | 4 | `H`, the contact's heads; head `h` is of ring set `h mod frames` |
| modes | 8 | `n`, the complex modes of a head's chart |
| still | 2 | the first ring sets, which are still (`U = 1`); the rest are turned, and a head of a turned set carries a moment and a pace |
| contacts | 128 | `f`, the strand's pair contacts, real: `f/2` complex contacts, as many toward each strand mate |
| ticks | 4 | `K`, the applications of the constitution (five states `x⁰` to `x⁴`) |
| frames | 4 | the ring sets, the founding's heads; every grown head copies the set of its index |
| reach | 3771 | the most sites a region may span, which sets the contact's gain `β`, the listener's shift, the class trits and a row's carrier |
| lanes | 4 | the registers the width is read in, each a ratio to its own power (here 32 coordinates each); these are face lanes, and a card's thread is never called a lane (the guide's precision law) |
| depth | 0 | the last turned ring sets that turn by located increments alone |
| carry | 32 | `C`, the carry circles, the last `C` of the complex contacts; even, as many scanned from each side |
| triads | 0 | `J`, the complex triads |
| opening | 1 | the cavity opening compared through a lift of its own, `R⁰` |
| junction | 0 | a tick's return of the state two ticks before, `x^(k+1) = v^k + Γ^k (v^k − x^(k−1))` |
| mark | 1 | the second read, which marks the field's own placements (one strength an encoding) |
| loud | (not written) | the face reads its site's lane powers as its sharpness (`κ` a lane and `b`) |
| crossing | (not written) | the triads' three legs stand at the site ([§3](#3-the-pipeline), the strand) |
| closed | (not written) | `E` closed characters with a key a class; an attempt, which the card refuses and whose keys take no deposit |

The material this declaration lays (`Loci::new`, in the state's order) is 242,729 entries: the three encodings 94,080;
the key, value and probe charts 8,256 each with their biases; the contact's return 8,320; the pair's two charts 16,512
each and its return 16,512; the readout's lift and the class bias 16,628; the moments' two encodings 15,680; the locks'
temperatures 8; the paces 490; the moment's chart 8,320; the lift's bias 128; the carry circles' charts 8,256; the
opening's lift 16,512; and the mark's strengths 3. Ten triads add 10,300 (their three charts, biases and return).

A level is declared on a line of its own after the field's material (`level 6 2`: six harmonics of the news phase, the
split after two ticks), followed by its own field's head line (`hnn-field-v14 2 64 4 8 2 128 2 4 3771 2 0`: by `level_declaration`
an alphabet of two, no carry circle, triad or opening, and the ticks the field has after its split; its width of 64 in
two lanes is the width its founding met, and `found-lane` grows the field's lanes and keeps the level), that field's
material (50,640 entries) and the glue between the two (99,136: `A`, `b_A`, `B`, `b_B`). With them the line's state
holds 392,505 entries. From lap 75 to lap 94 the line's states declared
`hnn-field-v14x 244 128 4 8 2 128 4 4 3771 4 0 32 10 1 0 1 0 1`, ten crossing triads, and 402,805 entries (253,029,
50,640 and 99,136).

Four extents stand in for laws the theory gives (depth from settling, width from the capacity price, reads until
agreement, a size belonging to its part); the table of
[THE_CONSOLIDATION §10](plans/THE_CONSOLIDATION.md#10-declared-extents-that-stand-in-for-laws) names each with the law
and where the tree already holds it.

## 5. The learner's state

A saved state is text, written and read by `Learner::to_text` and `from_text`
([`learner.rs`](../crates/engine/src/learner.rs)) and `Constitution::to_text`
([`constitution.rs`](../crates/engine/src/constitution.rs)). Its lines, in the order the code writes them, with the
counts of the store line's state ([§4](#4-the-declaration)):

1. the learner's line, `hnn-field-learner-v3 RATE DRAWN LAPS HELD`: the deposit's rate in bits, the key bytes drawn
   (four a draw), the laps, and the held step's halvings or `-`;
2. the field's head line ([§4](#4-the-declaration));
3. the field's material, 242,729 entries;
4. where the field has a level, the level's line: `level H SPLIT` (`level 6 2`, the level's harmonics and split), then,
   each only where set and in this order, the words `strand`; `receipt`, and `inside` after it; `lane`; `rowless`;
   `face P₀ P₁` (the two rings the level's face stands on) with, after it, `join`, `through`, `count`, `bankface` and
   `unitbank A`; and last `bank` with the slow store's periods, comma-joined ([§3](#3-the-pipeline), the level's units);
5. the level's own head line;
6. the level's material, 50,640 entries;
7. the glue between the level and the field, 99,136 entries, and after them, each where the level carries it and in
   this order: the block a one-sided stream reads the level through (49,920 more, where `open-level` founded it), the
   slow store's (`B_bank`, then a fade a ring), the face's blocks, the join's two slopes, the count's ten, `B_face`
   and the unit bank's;
8. where the level holds founded units, `units J L` and its lines ([`Units::to_text`](../crates/engine/src/field/units.rs)):
   the counts by length; for each length from two and each of the two rings, a line each of the cells' counts, word
   sums, square sums, evidence and saving; then `rise P₁ P₂` and, a depth at a time, the rise store's sums on each ring
   and its meetings on each ring;
9. where the field holds the symbol's word, `word PERIODS` (with `five` or `six`, and `pure`, where set), the rows' line,
   and a line `key …` where a key was handed at founding;
10. where it holds heard rows, `heard TICK HEAD` (with `shares` or `fovea`, and `weave T:H …`, where set) and the gate's
    line;
11. where it holds the circle bank's chart, `chart CIRCLES WIDTH`, the symbols' chart's line and the columns' line,
    and, where the chart reads the balance, `balance PERIODS` and the balance's columns' line;
12. where it holds a fovea, `fovea A D` with its words, each only where set and in this order: `mirror`; `prior H`;
    `weighed` and after it `asked`, `question`, `head`, `headface`, `headswitch`, `own`, `own-centres`, `edged`,
    `headedge`, `units`, `keyed`, `slip`, `opening C`, `ground G`; `meet`; `switched` and after it `placed`, `running`,
    `gained`. Then the map's line and, each where the fovea carries it, the prior's, the weighing's, the switch's and
    the gain's;
13. the deposit's first moment and
14. its second, one entry each for every entry the deposit steps (`Constitution::material_len`: the 392,505 above on
    the store line's state);
15. the held step, only where the learner's line names one;
16. `parts`, the contact count the founded parts are told from and each part's octaves, where they are founded;
17. `rates`, each entry's own rate, where the state carries them;
18. `leak K`, where the leak is set;
19. `budget`, `budget present` or `budget signed`, where a map's steps share their chain's budget (`BudgetLaw`);
20. `remainder`, the steps' carried remainders, one an entry on `2^(−16)` of its grain, where they are carried: without
    the line a step that stands under one grain of its entry is dropped (`Learner::remainder` gives the line's counts),
    and a founding sets a carried remainder back to zero;
21. `carried_first` and `carried_second`, the two moments' carried remainders, where they are carried;
22. `lattice`, each family's spread, and `lattice_rest`, each entry's rest under its read part, where the forward reads
    on a lattice; and after them `lattice_window EVERY STATES`, with one sum an entry once a state has joined, where
    the lattice's spread is read over a window of sections;
23. the pass line ([`StorePass`](../crates/engine/src/learner.rs)): `pass ROLE STORE STRETCHES LEAST OCTAVES PAIRS
    SITES`, the word `own` where the training states are the field's own, four words a slice (its name, piece, cursor
    and places taken), where set the world's clause (`world SLICE EVERY RECORDS RUN`, and a fifth word where each
    draft is redrawn) and, last, the frontier's share (`frontier E` of every eight stretches, then `before` or `strand`
    where the frontier's stretches are read as known streams or by two streams, then `past` and `second` where those
    are set);
24. where the pass has a terrain, `terrain RECORDS MET TENSION_WORLD TENSION_PASSAGE`
    ([`PassTerrain`](../crates/engine/src/learner.rs)), then, each only where set and in this order: `suffix` or
    `strand`; `sentences`, and `plain` after it; `worlds T M`; `kinds … over … owed … turn N`; `answers`; `drawn`;
    `cross`; `shown`; `mixed`; `unmarked`; `lengths`; `unfolded`; `worked`; `rules`; `tables`; `binary`; `wide`; `products`; `code`;
25. `tension`, one a slice, and
26. `clock`, one a slice, where the pass is held by its slices' tensions;
27. `walk`, one a slice, where the slices' pieces are walked on their golden strides;
28. `trail … looks …`, each slice's trail and its looks, where the slices are read by their trails;
29. `joined` or `joined whole`, where a slice's consecutive stretches are read as one passage.

A section is the unit a deposit consumes, so its two bounds (pairs of sites and sites) are law and are carried in the
pass line. A state is never an archive of what crossed it (CLAUDE.md, retention is a quotient). The lines of items 4
to 12 and every line from the fifteenth on are written only where the state carries them, so a state without one reads
and writes byte for byte as before, and `train-store` refuses a state that does not write back as it was read. A tool
that writes a state judges every line it does not mean to change ([§7](#7-the-commands)).

## 6. Where a section's time goes

A reading of lap 17, from its own lines (3,000 sections in 2,009 s on the RTX 4080 SUPER under `.local/gpu.lock`): a section
of about 41,000 sites in about 200 regions takes about 0.66 s, of which the cut and its regions take 2 to 6 ms on the
host and the card's run with the deposit about 650 ms (`regions_ms`, `deposit_ms` on each `STORE_SECTION` line). A
read of the held passage at a lap's mean (100,508 places one open, 3,717 whole masks) takes about 262 s. `FIELD_PHASES`
and `FIELD_PROFILE` print the host's part by phase (`STORE_HOST`, `STORE_DEPOSIT_PARTS`) and the card's launches; a timing difference between builds is read
only inside one balanced hold of the card (CLAUDE.md, waiting).

The store line of November 29 (W142b: joined stretches, the level's face over its held units) is another machine in time: a section
of about 53,000 sites holds 2 runs, 6.2 batches and 130 million pairs. Its lap stood at 38 minutes on November 24, 60 from
November 26 and 77 to 98 from November 28, and no report set a lap beside the laps before it; a lap's report states its time beside
the last lap's. On November 29 a third of a section was the level's face read on the host inside each batch with the card idle; read
once an epoch with its sums in the carriers its operands prove, the median section went from 1,828 ms to 1,340 ms, every bit kept.
By phase, a section then: the card's work with its return about 630 ms and its wait before each tick's exposure 180, the pool's
takes 170 (13 GB freed and taken again a section, touching no value), the face on the host 130, and the host outside the card and
between batches about 120 ([the record](../research/records/2026-11-29_A_LAP_TOOK_38_MINUTES_ON_NOVEMBER_24_AND_93_ON_NOVEMBER_29_A_THIRD_OF_A_SECTION_WAS_THE_LEVELS_FACE_ON_THE_HOST_WITH_THE_CARD_IDLE_AND_THE_FACE_IS_NOW_READ_ONCE_AN_EPOCH_WITH_ITS_SUMS_IN_64_BITS.md),
with its [receipts](../research/records/receipts/2026-11-29_section_time/README.md)). The pool's takes are the next term: a batch's
buffers are sized by that batch and the live set's peak passes the budget, so nothing kept fits the next batch (194 allocations and
151 frees a section, each free draining the stream). From November 30 the buffers are ranges of one block carved by address, with
the driver for what it cannot hold; it is built and has run on no card yet
([the record](../research/records/2026-11-30_A_BATCHS_BUFFERS_ARE_SIZED_BY_THAT_BATCH_SO_NOTHING_KEPT_FITS_THE_NEXT_THE_CARDS_BUFFERS_BECOME_RANGES_OF_ONE_BLOCK_AND_THE_ENGINES_GATE_READS_A_REFERENCE_OF_FEWER_PLACES.md)).

## 7. The commands

`athena MODE complete-language WORD …` ([`main.rs`](../crates/athena/src/main.rs)). The mode is `train` (the card is
opened and the command runs through it), `host` (no card is opened; a command that reads runs through the host
realization on the host's threads) or `parity`. Every command pins its inputs by SHA-256, prints `FIELD_COMMAND` with
its words and one line a unit of work, and a run that opens the card prints `FIELD_CARD_OPEN`, `FIELD_CARD` and
`FIELD_SKIN`. The variables `FIELD_PROFILE`, `FIELD_PHASES`, `FIELD_TRACE` and `FIELD_BLANK_LIVE` are readings (their lines
begin with those names); the trainer, the writers and the readings refuse every other variable named `FIELD_…`. The
pass's tools and the foundings that judge their lines (`next-pass`, `join-store`, `move-store`, `own-states`,
`set-world`, `set-terrain`, `set-terrain-count`, `set-terrain-kinds`, `set-frontier`, `set-lattice-window`, `found-lane`, `found-loud`, `found-pump`, `open-level`) read the written state back and refuse a line
they did not mean to change.

**The line's commands.**

| Word | Mode | What it does | Its lines |
|---|---|---|---|
| `train-store` | `train` | trains sections over the store from a state, saving `STATE.k` and `MEAN.k` every so many sections and at the last, and `STATE.stopped` past its stop time; a learner with no pass crosses first (the codec extended by the store's fresh bytes, the pass set at the store's start, `STATE.0`) | `STORE_STATE_TEXT`, `STORE_DECLARATION`, `STORE_PASS_AT`, `STORE_SECTION` a section, `STORE_WORLD` where the pass has a world, `STORE_SAVE` a save, `STORE_STOPPED`, `STORE_PASS`; at a crossing `STORE_YARDSTICK`, `STORE_BYTES`, `STORE_LETTERS`, `STORE_CROSSING`; under a reading `STORE_HOST`, `STORE_DEPOSIT_PARTS` |
| `read-cavity` | `train`, `host` | reads the held passage at a state: one place open (`P` rows), whole masks (`W` rows), and each place at the frontier, every place before it known and the region ending there (`F` rows of `frontier.tsv`, its place the count of places known; `K` and `S` rows where the frontier is read as known streams or by two streams, on the word `known` or where the state's pass says so); the word `open` reads rows `P`, `W` and `S` alone, and the word `loud` writes `read-loudness`'s rows from the same forward (November 24) | `cavity.tsv`, `frontier.tsv`, `loudness.tsv` (on `loud`), `CAVITY_LAW`, `CAVITY_SLICE`, `CAVITY_FRONTIER`, `CAVITY_KNOWN`, `CAVITY_STRAND`, `CAVITY_DONE` |
| `read-loudness` | `train` | the loudness of each region's places beside their surprise (`tools/loudness_table.py` reads it) | `LOUDNESS_LAW`, `LOUDNESS_SLICE`, `LOUDNESS_DONE` |
| `write-store` | `train` | the release from held prompts | `STORE_WRITE_LAW`, `STORE_WRITE`, `STORE_WRITE_DONE` |
| `parity-store` | `parity` | every read asked of the card and of the host, compared whole | `STORE_PARITY`, `STORE_PARITY_DONE` |
| `restore-store` | `train` | a saved state read in a fresh process and written back, its bytes compared with the file's; it writes nothing | `STORE_RESTORE` |

Gate 3 for the engine is `bash tools/gate_engine.sh LINE BIN OUT`: parity on 3 of the line's sections, 24 sections
reproduced, and the lap's read byte for byte (CLAUDE.md, the gates), or, where LINE names `REF_PLACES` and `REF_OUT`, a read of
that many places against the reference a gate that ended EQUAL wrote (November 30: the read had been 20 of the gate's 28 minutes).
The parity reads a state that carries every part of the state the
line trains (`TRAINS`; `PARITY_FROM` with its store and codec where the reproduced lap's state lacks a part), which
`tools/state_families.py` checks from the two states' head lines before the card runs (November 28: the parity had read a state with
no fade for the four days the line trained them).

**The commands that write a state.** Each writes a new state and leaves its source as it was.

| Word | Mode | The state it writes | Its lines |
|---|---|---|---|
| `next-pass` | `train` | the state's next pass over its role: every slice set back to its first piece, the count of stretches kept | `NEXT_PASS` |
| `join-store` | `train` | the pass joined to a grown store at a new pass: the store's slices, each at its first piece | `JOIN_STORE` |
| `move-store` | `train` | the pass moved to a store whose slice was redrawn: the slice set to the first piece at or past the places the pass has taken of it, its cursor zero | `MOVE_STORE` |
| `own-states` | `train` | the pass's word `own` set: each stretch's training state is the release's own | `OWN_STATES` |
| `set-world` | `train` | the pass's world clause set: one stretch in so many of a slice is an act the world answers | `SET_WORLD` |
| `set-terrain` | `train` | the pass's terrain line set: the world's own records, `RECORDS` of one kind a region, their share of a section's sites held by the terrain's tension against the passage's (`PassTerrain`) | `SET_TERRAIN`; the trainer prints `STORE_TERRAIN` a section |
| `set-terrain-count` | `host` | a state whose terrain's regions hold `RECORDS` records, or, with the word `drawn`, a count drawn a region under `RECORDS` (a power of two): on the octaves `[1, 2)` to `[RECORDS/2, RECORDS)` by a stretch's own draw at the region's first record, its kind drawn there too (`PassTerrain::drawn`; under eight, one to seven records, three on the mean, four of nine records with two or more line feeds behind them); the terrain's count of records met and its tensions stand. With the word `cross` the cross world's records (`PassTerrain::cross`), with `cross shown` that world with its held pair written (`PassTerrain::shown`), with `wide` the wide products' world (`PassTerrain::wide`), with `products` the wide products in every arithmetic region (`PassTerrain::products`), with `cross … mixed` the cross world whose copies and reversals are half mixed lines of punctuation and the shown sets (`PassTerrain::mixed`), with `mixed unmarked` the same of the shown sets alone (`PassTerrain::unmarked`). With `cross … lengths` each move's operand at a length drawn from one to forty-eight items with weight `1/L` (`PassTerrain::lengths`), with `cross … unfolded` or `cross … worked` a product's answer as the chain of its states or its worked chain (`PassTerrain::unfolded`, `PassTerrain::worked`), with `cross … rules` a product's record as the rules world's, its table above it, and beside `worked` the rules world's record at an even key and the plain product with its worked chain at an odd one (`PassTerrain::rules`), with `cross … tables` a product's record as the table world's, a table of letters drawn afresh at the record's key with the last question's chain as its answer, and beside `rules` the rules world's record at an even key and the table world's at an odd one (`PassTerrain::tables`), with `cross … binary` a quarter of the sums, differences and products (one key in four, `world::binary_at`) as the binary world's records, their operands in radix two, a product's multiplier of two or three places and the worked chain as the answer (`PassTerrain::binary`), with `code` the code world's eight kinds beside the arithmetic (`PassTerrain::code`). Why: a line of two records a region never compares a place with two line feeds behind it, and the panel that posed one read 53 of 96 where the line's own posing read 89 and 91 | `SET_TERRAIN_COUNT` |
| `set-terrain-kinds` | `host` | a state whose terrain holds one tension a kind (`PassTerrain::kinds`): each kind founded at its world's tension, its store on no place and no site owed; a world's tension is then the mean of its kinds', the terrain's share stands by the law it had, and inside it each kind is granted sites by its tension's share (`TerrainKinds::grant`) and a region is laid where its kind is owed its sites, the kind owed the most first, what a kind is owed under its next region carried. A kind's tension is a store charged over its own readings (`TerrainKinds::charge`) that holds no more places than the terrain compares in a section, and a section's first grant brings the kind whose turn it is to its region, one kind a section in order, so every kind is read once a round. (The first form, a clock a kind stepped by places over its last reading, ran in the arm T6a and met a kind at its readings' harmonic mean: the sums were read once in 596 sections.) With the word `answers` (`PassTerrain::answers`) a kind's tension is the comparison's own code at the places its world's law fixes (`Receipt::final_places`) and the passage's the comparison's own at its compared places, in place of the opening's code over every compared place. Why: read at the opening's face over operands and answers alike, the terrain's tension stood at 1.32 to 1.45 bits a place for nine days and held 25 to 31% of every section's sites while her answers came to code at 0.005 and 0.04 | `SET_TERRAIN_KINDS`; the trainer's `STORE_TERRAIN` gains `kinds=` (each kind's tension), `over=` (the places it stands on), `owed=` (the sites each is owed) and `turn=` |
| `set-sentences` | `host` | the pass's terrain meets the sentence world too, the word `sentences` on its terrain line (`PassTerrain::sentences`); with `plain` the world is written as plain sentences, every place compared (`PassTerrain::plain`); with `worlds` the terrain takes one tension a world, the sentence world's opened at the terrain's present tension and its count at zero (`PassTerrain::worlds`); with `off` the terrain stops meeting it. Refused on a pass with no terrain | `SET_SENTENCES` |
| `set-frontier` | `host` | the pass reads a share of its stretches at the frontier, in eighths, with its reading's words | `SET_FRONTIER` |
| `set-tension`, `set-walk`, `set-trail`, `set-joined` | `train` | a line after the pass's ([§5](#5-the-learners-state)), each refused where the pass holds it: the pass held by its slices' tensions, a `tension` and a `clock` line with no reading yet, under which the cut takes the slice whose own clock stands furthest behind (`StorePass::slice_tension`, `slice_clock`); each slice's pieces walked on a golden stride from where the slice stands, a `walk` line (`StorePass::slice_walk`); each slice's trail and looks at zero, a `trail` line, under which the cut takes the slice with fewest looks for its quota times its trail's weight (`StorePass::slice_trail`); a slice's consecutive stretches read as one passage, the line `joined`, or with the word `whole` as one region with no cut between them, `joined whole` (`StorePass::joined`, `joined_whole`) | `SET_TENSION`, `SET_WALK`, `SET_TRAIL`, `SET_JOINED` |
| `set-rate` | `host` | the deposit's rate set and, on request, its steps' remainders carried | `SET_RATE` |
| `set-budget` | `host` | the learner whose map's steps share their chain's budget, a `budget` line after the leak's (`Learner::budget`): each entry's divisor from its row's and its column's pooled second moments; with `present`, from the first moments' squares pooled, the map's expected gain kept at its own law's; with `signed`, the larger of the entry's own divisor and its chain's (`BudgetLaw`). Refused where the state holds one | `SET_BUDGET` |
| `set-lattice-window` | `host` | the count of sections a lattice's spread is read over set in the learner's state (`LatticeWindow`), or taken off: with it the trainer re-founds the lattice where the state's own count closes and a save only writes; without it the lattice is re-founded at each save, as every state before November 30 trains (atlas `deposition.window-mean-spread-root`) | `SET_LATTICE_WINDOW`; the trainer prints `STORE_LATTICE` with `window=` where a window closes |
| `set-lattice` | `host` | from a save's end state and the mean of the states since the save before, the learner whose forward reads each family's read part on a lattice one place under its own spread (`Learner::with_lattice_from`): the spread is the root mean square of the end's whole words less the mean's, by family, and every entry is split into its read part and its rest (the `lattice` and `lattice_rest` lines); every other line kept | `SET_LATTICE_FAMILY` a family, `SET_LATTICE` |
| `set-leak` | `host` | the store's leak set ([`Learner::leak`](../crates/engine/src/learner.rs)) | `SET_LEAK` |
| `hold-families` | `host` | a learner whose deposit moves named families alone | `HOLD_FAMILIES` |
| `found-lane`, `found-loud`, `found-pump`, `found-friction` | `train` | a part founded at zero: one more lane; the loud face; the carry circles pumped (the pump's chart in the `carry` part); each head's friction of distance (its own part, `friction`) | `FOUND_LANE_LINE` and `FOUND_LANE`; `FOUND_LOUD_LINE` and `FOUND_LOUD`; `FOUND_PUMP_LINE` and `FOUND_PUMP`; `FOUND_FRICTION_LINE` and `FOUND_FRICTION` |
| `found-level-lane` | `train` | the level's own lane (`Learner::level_laned`, `Scale::lane`): one more face lane on the fine field that the level's prolongation alone writes, every other writer's entries into it and the prolongation's rows of the old lanes at zero, the lane's rows drawn from the key bytes at the old block's spread; the level's line gains the word `lane`. A lattice is folded back first (`Learner::unlatticed`) and founded again from the save's mean, laned alike | `FOUND_LEVEL_LANE` |
| `found-fade`, `found-fade-rate`, `found-twin`, `drop-fades` | `train` | the rings' fades ([§3](#3-the-pipeline)): each turned ring's fade as its own state, founded at `2^(MILLI/1000)` of the skin's on the rings of periods `FROM` to `TO` and at the skin's on the others, so that at `MILLI = 0` every face is the source's (`Learner::with_fade_between`); each paced head's fade rate a class, at zero (`Learner::with_fade_rate`); each turned ring's second fade at `MILLI` thousandths of an octave of its skin, its chart at zero (`Learner::with_twin`); the state with all three taken out, every ring's skin at the skin's constant (`Learner::without_fades`) | `FOUND_FADE`, `FOUND_FADE_RATE`, `FOUND_TWIN`, `DROP_FADES` |
| `grow-crossings`, `found-crossing` | `train` | crossing triads grown with drawn legs and a zero return; the triads' legs set from a ruler's located file, the return at zero (a founding) or the ruler's (a ruler's state) | `GROW_CROSSINGS`, `FOUND_CROSSING` |
| `open-level` | `host` | the level opened to one-sided streams: the block a passage read by two streams takes the epoch before each place through, at zero | `OPEN_LEVEL` |
| `set-receipt`, `set-strand`, `splice-level` | `host` | the level's line with the word `receipt`, the level compared at its own grain (`Scale::receipt`), and with `inside` the receipt's covector kept in the level's own material (`Scale::inside`); the level's line with the word `strand`, the level's unit its epoch's strand face (`Scale::strand`). Each is refused on a state with no level, on a level with no one-sided block, or where the word stands. `splice-level` writes one state's fine field with another's level, its receipt off: a ruler's state, never trained from | `SET_RECEIPT`, `SET_STRAND`, `SPLICE_LEVEL` |
| `found-units`, `found-face`, `found-join`, `found-through`, `found-rowless`, `found-bank`, `found-level-fade`, `found-count` | `host` | the level's unit store founded from a crossing; its face on the store's rings at the escaped unigram; the join at her face at a zero exponent; the face's covector through the level's own loci; the row out; the slow store (with its read into the face, the word `face`); the level's rings' fades; the face's count of the units met in the passage, its slopes at zero (`crates/engine/src/field/unit_count.rs`). Each founded at zero where a face reads it, so every face reads as before | `FOUND_UNITS`, `FOUND_FACE`, `FOUND_JOIN`, `FOUND_THROUGH`, `FOUND_ROWLESS`, `FOUND_BANK`, `FOUND_LEVEL_FADE`, `FOUND_COUNT` |
| `found-unit-bank`, `set-bank-gate-rate`, `hold-bank-read` | `host` | the unit bank ([§3](#3-the-pipeline)) joined to her face (`Learner::with_unit_bank`): its blocks laid last in the level's glue, the drive rows drawn, the gates' weights at zero, their biases an octave apart and the readout at zero, so every face reads as before; the bank's gate weights `A` and biases on a rate of their own, `2^(−BITS)`, and with `read` the readout `R` too, every entry then written with its own rate (a `rates` line, `Learner::entry_rates`); the readout `R` set to zero and held at rest (`HELD_RATE`), so the bank's reading is out of her face | `FOUND_UNIT_BANK`, `SET_BANK_GATE_RATE`, `HOLD_BANK_READ` |
| `drop-bank` | `host` | the state with its level's unit bank taken out (`Learner::without_unit_bank`): the bank's blocks with their moments, rates, remainders, carried grains and families' spreads removed, every other line kept; prints how many of the readout's entries stand off zero (each changes her face by its product). Why: the heard shares' second face is refused where a unit bank's join meets it | `DROP_BANK` |
| `found-word` | `host` | the symbol's word at first order (`crates/engine/src/field/symbol_word.rs`): rows on coprime rings (`5,7,8,9`) beside the three encoding tables, laid last at zero so every face is kept, the tables' covector folded into them and their step added to every row at their residues; with `project` the rows read onto the word first (every face changed), with `pure` the rows take no step of their own | `FOUND_WORD`, `FOUND_WORD_KEPT` |
| `found-heard` | `host` | the heard rows ([§3](#3-the-pipeline)) at tick `TICK` and head `HEAD`, the gate's entries laid at zero, at `RATE` bits where the state carries its entries' own rates (`Learner::with_heard`); with `shares` the head's shares by symbol as a second face under one budget (`HeardJoin::Shares`), with `shares weave T:H,…` the strings at those ticks and heads woven with the block's own, its grip at one and theirs at zero (`HeardRows::weave`), with `fovea` the fovea's shares as the second face (`HeardJoin::Fovea`, refused on a field with no fovea). Under the rows in the lift every face reads as before; under a second face a block at zero is the equal budget | `FOUND_HEARD` |
| `grow-carry` | `host` | more carry circles on a field that has some, founded as its first were (drawn drives and turn rows, the leak at its founding, `W` columns at zero: every face kept, a tower's level kept) | `GROW_CARRY` |
| `found-circle-bank` | `host` | the circle bank ([§3](#3-the-pipeline)) at the prime periods from `LO` to `HI` (`carry::bank_periods`), two circles a period, each a free turn that closes in its period, its drives drawn from the key bytes and its columns of `W` at zero, so every face reads as before (`Learner::with_circle_bank`); with `held` the bank's form (each circle's turn and leak rows and biases) at the held rate (`HELD_RATE`), and with `readout=BITS` after it the bank's own contacts stepping at `2^(−BITS)`. A lattice is folded back first and founded again from the save's mean, banked alike | `FOUND_CIRCLE_BANK_HELD`, `FOUND_CIRCLE_BANK` |
| `found-chart`, `found-balance`, `found-facets` | `host` | the circle bank's chart ([§3](#3-the-pipeline)). `found-chart`: the state whose last `CIRCLES` circles are read through the levels' chart (`Learner::with_chart`), each level's class at its place on the boundary codec's level line, centred; the columns founded at zero, the tension at them read over `ROWS` from the places before `HELD_FROM`, and the columns set along its descent to where the rows' code from `HELD_FROM` on is least, by a golden-section search of twelve evaluations; no section is trained (`size=N` writes a parity's state). `found-balance`: the chart reads the balance (`Learner::with_chart_balance`), each circle's period read from its bank founding and the balance's columns at zero (with `planted`, off zero: a parity's state). `found-facets`: facets founded from the field's own tension, the pool founding (atlas `contact.pool-founding`, `contact.tension-founds-face`): the tension between the last `CIRCLES` circles' charges and the face's covector is read on `READ_STATE` over the even and the odd rows apart, a facet is kept where it presses the same way on both halves, and the facets are founded on `FOUND_STATE` with their columns at zero; refused where no facet presses on both halves | `FOUND_CHART_TENSION`, `FOUND_CHART_EVAL`, `FOUND_CHART_RANGE`, `FOUND_CHART`; `FOUND_BALANCE`; `FOUND_FACETS_TENSION`, `FOUND_FACETS_AGREE`, `FOUND_FACETS_REMOVAL`, `FOUND_FACET`, `FOUND_FACETS_ACT`, `FOUND_FACETS` |
| `found-fovea` | `host` | the fovea ([§3](#3-the-pipeline)), a part a word. With no word, the state with a fovea, its map at zero (`Learner::with_fovea`); `preview`, the parafovea's map after it; `mirror`, the hypotheses that grow by two; `prior H`, the prior relative to her act, `H` centres at zero; `weighed`, the kinds weighed by her state, at zero; `asked`, the kinds read the question; `own` and `own-centres`, the fovea's own comparison, at every kind or at the centres alone; `kinds FILE` (with `head`, `own-centres`), the kinds' key set from a ruler's fit; `edged`, the acts' edges and the close; `headedge`, the run from the head edge; `units`, the units' edges; `key`, the key; `meet`, the two receivers met by their precisions in place of the budget's gate; `switched`, the switched series in place of the meet, its switch at zero or founded from a ruler's fit `FIT`; `placed`, the switch read at each place; `switchfit FILE`, the placed switch's line set from a fit; `split B`, the switch's bias split, the act's kept and the one outside every act founded at `B`; `gained FILE`, the key's own gain, its covariance from a ruler's fit. With `planted` a part's entries stand off zero: a parity's state, never the line's. Each word is refused where the state lacks the part it stands on or holds the word's own | `FOUND_FOVEA`, and `FOUND_FOVEA_MIRROR`, `_PRIOR`, `_WEIGHED`, `_ASKED`, `_OWN`, `_OWN_CENTRES`, `_KINDS`, `_EDGED`, `_HEAD_EDGE`, `_UNITS`, `_KEY`, `_MEET`, `_SWITCHED`, `_PLACED`, `_SWITCHFIT`, `_SPLIT`, `_GAINED` |
| `found-opening` | `host` | the state whose fovea closes a question that opens its passage: the fovea's opening set to the boundary chart's opening unit (`Codec::opening`, for text its line end), so an act whose question is the passage's first place closes on that class where a later act closes on the place before its question (the formal thread's G61; `ruler/tension.rs`) | `FOUND_OPENING` |
| `found-walkers` | `host` | on a state whose fovea's shares join her face under its own budget, the walkers founded from a ruler's fitted rates at a share (`WalkerRows::founded_from`), the boundary chart's opening unit as the unit's mark and its ground as the ground, laid last in the material (`Learner::with_walkers`); `own`, the walk's own code credits its reading moves; `own closes`, it also credits a reader's choice between the hold and the mark at their joint share; `potential`, the particles' chemical potential over an act (their gain a place over her face) joins their entering and leaving | `FOUND_WALKERS` |
| `found-ring` | `host` | the ring ([§3](#3-the-pipeline)) laid last in the material (`Learner::with_ring`), the boundary chart's opening unit as the unit's mark and its ground as the ground: at zero (`RingRows::founded`, every face the state's, bit for bit), or with `ROWS` the rows a ruler fitted (the ring's text on the engine's grains, its head the state's and the chart's; with its `located` and `ahead` lines, the check one place ahead) | `FOUND_RING` |
| `read-ring-parts` | `host` | the ring's fitting rows: each table row read as one passage, its figures as the ring reads them, and a line a figure: its first and last places, its classes, the figures its unit closed before it (the last four) and her read at its first place (`strand_reads_at`). A ruler: nothing is trained With `opening`, the medium `x⁰` at the figure's first place (its open site's opening, read as her read is) in place of her read; with `before`, at the place before it (the ground or mark that closed the figure before) | `RING_PARTS` |
| `found-ground` | `host` | on a state whose fovea's units stand, the slip laid at zero (`FoveaRows::slipped`) with the boundary chart's ground declared (`Codec::ground`, for text its word break) | `FOUND_GROUND` |
| `found-figures` | `host` | on a state whose fovea's units stand, the figures laid at zero (`FoveaRows::with_figured`, `Learner::with_fovea_figured`): the twelve grades' rows and biases and the run begun at a figure's edge, with the boundary chart's ground declared (`Codec::ground`), every other entry where it stood with its moments; refused on a slipped fovea | `FOUND_FIGURES` |
| `found-closed` | `train`, `host` | the closed face founded from a ruler's words (`crates/engine/src/closed.rs`), an attempt the card refuses | `FOUND_CLOSED` |
| `zero-triad-return`, `zero-level-return`, `ruler-temper` | `train`; `host`; `train` | a ruler's state, never trained from: the triads' return at zero; the level's prolongation at zero; one head's listener temperature moved | `ZERO_TRIAD_RETURN`, `ZERO_LEVEL_RETURN`, `RULER_TEMPER` |

The state tools routed under `train` open the card before they run, though they read no realization.

**The readings and a study's writers.** Each reads a state and writes none; a study's states train no line's lap.

| Word | Mode | What it reads or writes | Its lines |
|---|---|---|---|
| `read-open-rows` | `train` (it opens no card) | the open rows' shares over the sections a line would train next, by slice, head and tick | `OPEN_ROWS*`, `OPEN_CROWDS*`, and with its further words `CARRIED*`, `BYTICK*`, `HALVES*`, `HELD*`, `TICK_NEWS*`, `FAR_JITTER` |
| `read-prompt`, `read-writes` | `train` | a held continuation coded beside its own prompt and beside a foil; a write's code beside its reference's | `PROMPT_LAW`, `PROMPT`, `PROMPT_SLICE`, `PROMPT_DONE`; `WRITES_LAW`, `WRITES_SLICE`, `WRITES_DONE` |
| `read-forms`, `write-forms`, `write-acts` | `train`, `host` | a forms table's runs coded after their prompts; the writer after each prompt (`forms.written`); the trainer's acts off the line, each draft with the world's reaction | `FORMS_LAW`, `FORMS_ROW`, `FORMS_DONE`; `FORMS_WRITE_LAW`, `FORMS_WRITE_DONE`; `ACT`, `ACTS_DONE` |
| `read-tension`, `read-tension-store` | `host` | the covector at the strand's return beside the pair chart, the gathered current and the triads' products, by tick: at the places a forms table names (with `all`, every site, the tick's opening chart and the open row's sources, shares and locks at unit gain), or over the sections a lap meets next (`tools/tension_ruler.py` reads them) | `TENSION_LAW`, `TENSION_TEMPER`, `TENSION_BLOCK`, `TENSION_SECTION`, `TENSION_DONE` |
| `read-section-covectors`, `read-slice-fades`, `read-widths`, `read-budget` | `host` | how long a block's covector stays coherent: the cosine of successive sections' material covectors at one state, whole and by family, nothing deposited; each turned ring's fade covector (and its second fade's) summed slice by slice over the sections the pass would draw next, with `breaks` each slice's regions parted at its median count of breaks a place (a space or a line's end) into a sparser and a denser half, each read and returned alone; nothing is deposited; each family's words from a save's end and its mean, their spread and their silent steps (`OUT/families.tsv`, `OUT/rows.tsv`); what the chain's budget does to each map's step, read from the state's moments alone (`budget_reading`) | `SECTION_COSINE`; `RINGS`, `SLICE_FADES`, `SLICE_FADES_SECTION`, `SLICE_FADES_HALF`, `BREAKS`; `WIDTHS`; `READ_BUDGET`, `READ_BUDGET_ALL`, `READ_SIGNED`, `READ_SIGNED_ALL` |
| `try-passes` | `train`, `host` | passes over a small forms table by the learner's own section step, each run a keyed half open, with reads of a second table every few passes, saves, and a stream word under which no row is met twice (`ruler/tension.rs`) | `TRIAL_PASSES`, `TRIAL_PASS`, `TRIAL_READ`, `TRIAL_DONE` |
| `read-world-covectors` | `train`, `host` | which stream moves which stream's cost at a state: the sections a lap would meet next, each read and returned a stream at a time (the arithmetic world's answers' places in two halves and its other places in two halves, as many held records' answers, never deposited, the sentence world's regions, the passage's), nothing deposited; each family's products of the streams' sums over eight groups of sections in the metric of the deposit's step, each stream's code by kind with the share of records a draw writes whole (seen and held), the same by the count of records before the answer in its region (the held regions holding the terrain's own count, drawn where it draws), and the fall of each stream's cost along the step the state holds (`tools/world_covectors.py` reads a cost's push, its fall, the spread and the drift the two part it into, the heat and the scatter's read of the spread, each with its spread over the groups; atlas `deposition.stream-descent-heat`; `ruler/tension.rs`) | `WORLD_PARTS`, `WORLD_SECTION`, `WORLD_STREAMS`, `WORLD_CODE`, `WORLD_DEPTH`, `WORLD_STEP`, `WORLD_POWER`, `WORLD_GRAM`, `WORLD_DONE` |
| `read-kind-covectors` | `host` | which kinds of place move a block, and toward what: sections a lap would meet next (the terrain's regions and the passage's stretches), parted by kind of place (products; digit, capital and bracket moves; sums and differences; the sentence and code worlds; prose), each kind returned on two states of one material, its step's difference projected onto a difference of two states and onto a panel's own covector (the rows of one label, their answers compared) in the metric of the deposit's step, with each kind's covector power and its cosine against the chance `1/√entries` (the formal thread's G43 and G44; `ruler/tension.rs`) | `KIND_SECTION`, `KIND_COVECTOR`, `KIND_COVECTOR_ALL` |
| `write-next` | `train`, `host` | a ruler's writer of one place a read, each place the last of its region, for a field compared on the next place alone; with `departs`, a row ends at its first place that departs from its reference, or once it has written it whole, and leaves the batch (what a scored panel reads, its rows written whole and each row's first departure, is unchanged; on December 4 the rules panel took 26 s against 525) | `NEXT_WRITE_DONE` |
| `write-sentence-panel`, `write-cross-panel`, `write-cross-rows`, `write-code-panel`, `write-unfold-panel`, `write-worked-panel` | `host` | the worlds' panels, a ruler's rows that no section writes; each reads no state. The sentence world's held panel, 16 held records a kind each after three unheld ones (a count a kind and `plain` may be given). The cross world's held panel, each held record after `BEFORE` records of its kind (`tools/terrain_panel.py score` reads it). The cross world's own records as a panel's rows, `COUNT` a kind from a key on, the rows a line trains on (with `lengths`, `worked` or `shown`, or the code, table or rules world's with `code`, `tables` or `rules`; a founding read's rows). The code world's held panel, its eight kinds, a table for `write-next`. The unfolded products' held panels, 32 rows a width of the first operand from one to seven, and a row a line of their chains. The worked products' held panels, 8 rows a width, and a row a place where a chain asks a plain record's answer | `SENTENCE_PANEL`, `CROSS_PANEL`, `CROSS_ROWS`, `CODE_PANEL`, `UNFOLD_PANEL`, `WORKED_PANEL` |
| `read-level` | `host` | a region's level written out for a ruler (its epochs' anchors, each place's news, each epoch's state; with `links`, every link of the level's equation and the covector at its locus, for `tools/level_links_ruler.py`) | `LEVEL_DONE` |
| `read-epochs`, `read-strand-cut`, `read-face`, `read-count-tension` | `host` | the level's units read on rows, each a passage by two streams. Each row's epochs as the level cuts them, its founded units held (`Constitution::strand_epochs`; `OUT/cut.tsv`, for `tools/epoch_cut_ruler.py`). Which epoch each open place reads and the power of the row the level adds there (`strand_cut_read`; `cut.tsv`, `powers.tsv`), with `links` the level link by link (`strand_level_links`: `restricted.i64`, `coarse.i32`, `row.i32`, `joined.i32`, `lambda.i64`, `dims.tsv`), with `face` a `face.tsv`, and with the word `moments` in the options' place each open place's moments (`strand_open_moments`: `moments.i64`, `periods.tsv`). The level's face's code of each next unit (`strand_face_codes`; `face.tsv`, and where the state carries them `units.tsv`, `bank.tsv`, `join.tsv`; with `shuffle`, `face_shuffled.tsv`). The count's tension on held rows, its covector and curvature in the count's slopes (`strand_count_tension`; `count_tension.tsv`, for `tools/count_tension.py`) | `READ_EPOCHS`; `STRAND_CUT`, `STRAND_MOMENTS`; `READ_FACE`, `READ_FACE_SHUFFLED`, `READ_JOIN`; `READ_COUNT_TENSION` |
| `read-copy-heads` | `host` | where a copy's answer item looks: each tick and head's share of its contact weight on the expression's item it copies, by set of a cross panel | `COPY_HEADS_LAW`, `COPY_HEADS`, `COPY_HEADS_DONE` |
| `read-fovea`, `read-copy-terms`, `read-kind-parts`, `read-switch-parts`, `read-calibration`, `read-routes`, `read-act-reads` | `host` | the fovea's premise reads and rulers' dumps, each row of a table read by two streams with its reference as her act; nothing is trained. What a fovea placed by her own coincidences would read, by row kind and the answer's item. A copy's two terms: where her news rises most over the question against the operand's first place, and the held lags' own face on the reference. The fovea's hypotheses without the kinds' key, a line a reference place (`Constitution::strand_kind_parts`; with `head`, `stop`, `lined`, `reads`; for `tools/kind_ruler.py`). The operands of a switch, a line a reference place where the fovea's shares hold a symbol (for `tools/switch_ruler.py`). Each receiver's spread calibrated by its own code: her face's and the fovea's entropies and realized codes. Which route codes a move's items: the means of the budget's gate, the fovea's share, her own face's and the joined face's. Her read at her act's first place, a line a row (with `question=K`; for `tools/act_read_ruler.py`) | `FOVEA`, `FOVEA_ITEM`; `COPY_EDGE`, `COPY_LAGS`; `KIND_PARTS`; `SWITCH_PARTS`; `CALIBRATION_G5`, `CALIBRATION_RHO`, `CALIBRATION_RHO_JOINT`, `CALIBRATION_G6`, `CALIBRATION_G6_ALL`; `ROUTES`, `ROUTES_CODE`; `ACT_READS` |
| `read-place-shares`, `read-item-faces`, `read-panel-code`, `read-switch-passage` | `host` | her face beside the fovea's on a panel and on the held passage. At every place of the references of the rows whose label begins with `PREFIX`: the joined face's share of the written class and her own, the switch's `ρ`, the fovea's share and each kind's share of it. A row's items read from a plain panel and from a lined one (its kind's previous row laid before it as a known record): the joined face's code, the switch's `ρ` and her own face's shares, plain and lined. The reference answers' own code on a panel, a line a row (with `edges` each row's act takes its operand at the offsets its own text gives, `Constitution::ruler_edges`). The held passage read as strands with the fovea joined: for each open place the terms the switch outside every act needs (`Constitution::strand_switch_terms`; for `tools/passage_switch_ruler.py`) | `PLACE`, `PLACE_ROWS`; `ITEM`, `ITEM_ROWS`; `PANEL_CODE`, `PANEL_EDGES`; `SWITCH_PASSAGE_SLICE`, `SWITCH_PASSAGE_DONE` |
| `read-chart-tension`, `read-held-facets`, `read-weave`, `draw-terrain-rows` | `host` | the chart's and the facets' rulers. The chart's tension at every symbol: the chart founded at the identity, one column a symbol, and the columns' tension read four ways from one pass a row (before `HELD_FROM` and from it on, the even and the odd rows; for `tools/chart_facet_ruler.py`). What each facet a state holds removes now: the rows' code with it against the code with its columns at zero. The weave read by a joint wiggle: every family of the material moved at once by its own standing spread with a drawn sign, each row's code read at both signs and unmoved, the pairs' couplings and each part's own slope demodulated with their standard errors (`plant=P,Q` adds a coupling the ruler must name). The terrain's own rows as the line's pass draws them from a state, each written as a founding's row | `READ_CHART_TENSION`, `READ_CHART_TENSION_DONE`; `HELD_FACET`; `WEAVE_OPEN`, `WEAVE_READ`, `WEAVE_GROUP`, `WEAVE_PAIR`, `WEAVE_DONE`; `DRAW_TERRAIN_ROWS` |
| `read-product-heads` | `host` | where a product's answer digit looks: each tick and head's share on the first operand's digit aligned with the place, the digit below it, the second operand and the other digits, by the first operand's width and the place's kind (units, lead, inner) | `PRODUCT_HEADS_LAW`, `PRODUCT_HEADS`, `PRODUCT_HEADS_DONE` |
| `read-junction` | `host` | where an answer digit's contact weight goes among the operands' digits, by tick and head | `JUNCTION_LAW`, `JUNCTION_HEAD`, `JUNCTION_DONE` |
| `read-far`, `read-chart`, `read-strand-states` | `host` | what a place at the frontier takes from the far field, by what it hears there; a passage read at its boundary, every place at once; what a strand's sites hold, written out for a ruler (with `rows`, each open place's row by tick, head and source) | `FAR`; `CHART`, `CHART_LAST`, `CHART_DONE`; `STRAND_STATES`, `STRAND_ROWS` |
| `read-reach` | `host` | the code of every place of a passage by two streams under a ruler's friction of distance, a setting at a time (`Constitution::ruler_friction`), or under a ruler's cut (`cut:C:MASK`, `Constitution::ruler_cut`: the places from `C` on read as the region that begins there, but for what the mask lets across) and the row's places from `C` on read alone (`from:C`) | `REACH`, `REACH_DONE` |
| `read-pace`, `read-triads` | `train` | the turned heads' located rates by symbol; the triads' material by triad | `PACE_RINGS`, `PACE_HEAD`, `PACE`; `TRIADS`, `TRIAD` |

Three modes take no command word: `athena yardstick` times the card's products, stores and gathers (`YARDSTICK`),
`athena reserve KEY=VALUE…` prints the octets a declaration reserves a pair, a site and a region (`RESERVE`), and
`athena attributes` prints the card's census (`CARD_ATTRIBUTE`).

## 8. A reading route

1. [`field.rs`](../crates/engine/src/field.rs)'s first lines: the object and the whole forward in one block.
2. [`ratio.rs`](../crates/engine/src/ratio.rs) and [`width.rs`](../crates/engine/src/width.rs): the pair, its release and the grains.
3. [`declaration.rs`](../crates/engine/src/declaration.rs) and [`constitution.rs`](../crates/engine/src/constitution.rs): what is declared and what is stored.
4. The phases in [§3](#3-the-pipeline)'s order, each module with its card module beside it.
5. [`learner.rs`](../crates/engine/src/learner.rs) and [`deposit.rs`](../crates/engine/src/deposit.rs): a section read, returned and deposited.
6. [`passage.rs`](../crates/engine/src/passage.rs) and [`store.rs`](../crates/athena/src/store.rs): what a section is made of.
7. [`release.rs`](../crates/engine/src/release.rs): the writer.

[§12](#12-the-modules) lists every module of the three crates with what it holds.

## 9. The guards

The October machine's twenty-two guards each keep one of three ends (C8c of #603). Where a guard holds on the
engine, gate 1 runs it. Where it holds as a practice rule, CLAUDE.md states it with its reason. Where its object
retired, the law it guarded stands in the guide, Lean or the atlas row named; THE_MACHINE's
[guards section](THE_MACHINE.md#guards-that-make-the-rejected-forms-impossible) keeps the constructions as their record.

| Guard | End | Where it holds now |
|---|---|---|
| 1. No tape in the moment; capacity counted | retires with its object (`SourceMoment`) | CLAUDE.md, retention is a quotient; Lean `HNN/RangedMoment`, `HNN/LeakyCapacity` |
| 2. No word outlives its return | retires with its object (`Word`) | the engine has no word: a region's read is one pass, and its temporaries end with it |
| 3. A pending ratio holds operands only | retires with its object (the resident's pending ratio) | CLAUDE.md, retention is a quotient |
| 4. No journal | practice rule | CLAUDE.md, retention is a quotient: the learner's state holds its constitution and moments, no list of deposits |
| 5. Retention only by the collapse, at aeon boundaries | retires with its object (`close_aeon`) | the aeon's law in ELEMENTARY_OBJECTS and Lean |
| 6. No clock outside the lift point and the hop clock | retires with its object; the time words stay a practice rule | CLAUDE.md: aeon, epoch and cycle, and no program counter called one |
| 7. No Lean, no file system or process in the pipeline | holds on the engine as a lint | gate 1's guard lints on `holonics-engine` and `athena` (`disallowed_types`, `disallowed_methods`, the lists in `clippy.toml`); `athena` is the exterior and allows them by name; gate 1 does not lint the card crate |
| 8. No templates | practice rule | CLAUDE.md, no catered machinery |
| 9. The codec is not the architecture | practice rule, with its repair owed | CLAUDE.md, a symbol is a word and one law reads every stream; the engine's codec is the codec's sheet until the symbol's line replaces it (`codec.rs`'s first lines) |
| 10. No scalar operand | retires with its object (`Word::pull_back`) | CLAUDE.md, loss is the logarithm of a ratio of Holons |
| 11. Learning is locating keys and depositing covectors | practice rule | CLAUDE.md, keys and navigation; learning uses the covector of a declared comparison |
| 12. No floats | holds on the engine as a lint | gate 1's guard lints on `holonics-engine` and `athena` (`float_arithmetic`, `f32`/`f64` disallowed); a reading printed at the exterior allows it where it writes; the card crate denies `float_arithmetic` in `hnn/mod.rs` and is not linted by gate 1, its yardsticks owing theirs |
| 13. No compatibility | practice rule | CLAUDE.md, ownership and retirement |
| 14. No global solve | retires with its object (`propagation.rs`) | the atlas rows of junction-local solves, repinned to their files |
| 15. Declared charts and residuals; no free tolerance; budgets refuse | practice rule | CLAUDE.md, the precision law |
| 16. No change outlives its word | retires with its object (`Word`, the reception carry) | the reception carry's record of October 3 |
| 17. No catered machinery | practice rule | CLAUDE.md, no catered machinery |
| 18. A release reads the field, never the receiving storage | practice rule | CLAUDE.md, stores and caches |
| 19. One release per request, shown whole | practice rule | CLAUDE.md, short loops: a product's output shown whole |
| 20. The receiver's families are sealed | retires with its object (`receiver::population`) | CLAUDE.md, no catered machinery |
| 21. Seen material is never graded as unseen | practice rule | CLAUDE.md, the lessons (seen material graded as unseen) |
| 22. A run's limits are a committed pin's | practice rule | CLAUDE.md, waiting, deadlines and concurrency: never raise a limit |

## 10. What is owed

- **A passage read at its boundary by two streams** (November 18, [the frontier record](../research/records/2026-11-18_THE_WRITERS_FRONTIER_IS_THE_PASSAGES_CODE_IN_PLACE_ORDER_THE_LINE_NEVER_READ_IT_IT_GAINS_OUT_TO_HUNDREDS_OF_KNOWN_PLACES_AND_A_SHARE_OF_STRETCHES_THERE_TRADES_THE_FILL_IN_READING_FOR_IT.md) §6; the record of the dwell §13). The frontier's code is the passage's code in place order, and a
  frontier region compares one place for its whole read (atlas `tower.store-frontier-state`). The build that compares every place of
  a passage at its own frontier in one forward stands on the host and, since November 18, on the card:
  - built on the host: the known stream (`Sided::Before` in the tick: every site hears only what stands before it; a ruler's forward
    at `3`, `Constitution::ruler_far`) and its return, checked by the code's difference; the two streams read by one tick
    (`Constitution::strand_pass`, `Sided::Strand`: the open places are sites of the known stream's batch, each at the place of the
    known site of its index, `ClassLists::twins_from`; a site's near field, falloff, plain skin, strand mate and circle are read by
    its place, and an open place is heard by no one), whose faces are the same bits at every place as the open last place of the
    region that ends there; and its return (`Constitution::strand_returned`, the same `tick_return` over the joined sites), checked
    by the code's difference on 224 probes and standing within 18 millionths of the sum of the frontier regions' covectors. A second
    tick written for the open places (`Constitution::strand_faces`) is kept as the joined tick's oracle, and the chart's single
    stream of veiled sources (`Constitution::chart_faces`) as a reading (two and a half nats from the state as trained; the two
    streams half a nat).
  - built on the card (November 18): the known stream, then the second stream.
    - The known stream is a batch's word (`FieldWords::before`): a support entry and a crowd on the after side meet no site, a still
      head shares a class's face among its members before the receiver, the opening and the moments read no after row, an odd strand
      contact has no mate, a circle scanned from the right stays at rest, and a region's first site is a row not computed; the level
      is unheard and the field reads once. It is the host's forward under a ruler at `3` and, as a region's own word
      (`Region::before`, atlas `tower.region-known-stream`), a law of the region: a section's known streams run as a second group on
      the card, each one's return standing for both reads where the field reads twice, and the faces and the training path's words
      stand in the regions' order. The opening is compared there as the retarded one. Card against host, bit for bit, on four fields
      read once and twice (`the_known_stream_on_the_card_reads_the_hosts_bits`, 24 cases).
    - The second stream (`Region::strand`, atlas `tower.region-strand`): a passage is staged as its known stream's sites and then as
      many open places (`site_place`, `region_heard`), each open place at the place of the known site of its index. A site's near
      field, falloff, plain frame, strand mate and circle are read by its place; an open place hears the known sites before its place
      and is heard by no one; its opening is the retarded cavity opening and its moment the known stream's retarded cavity moment of
      its place, so the cavity's forward and return (cut out of the opening's comparison) serve it whole; its clock is the clock of
      the known site before it and one bare stride at every tick, never read again from its own face (worth 0.004 to 0.013 nats at
      the frontier on the ruler's 800 rows, which is what the simpler form costs). Its moments' covectors are summed over the ticks
      and returned once, its clock's covector goes to the site before it, a known site's drive takes both of its mates' terms, and a
      circle's covector takes the open place's term beside the known site's. Card against host (`Constitution::strand_pass`,
      `strand_returned`), bit for bit, on four fields read once and twice, passages of 2 to 300 places alone and in sections beside
      regions of the law and known streams (`a_passage_read_by_two_streams_on_the_card_reads_the_hosts_bits`, 16 cases, first run).
    - The pass carries either for the frontier's stretches (`frontier E before`, `frontier E strand`; `StorePass::before`,
      `StorePass::strand`, set by `set-frontier`); a stretch read by two streams counts its card sites in the section's bounds. The held
      read writes the frontier's rows read each way (`K` and `S` rows, where the pass says so or on the word `known`), and the
      one-place writer writes a state in the regime its pass names (by two streams: the known places and one more site, the face read
      at the open place of that last place).
    - The strand's odd contacts facing the past (`Region::past`, atlas `tower.region-past`; the batch's word `FieldWords::before = 2`;
      the pass's words `frontier E strand past` and `frontier E before past`): in a one-sided region an odd plain contact's mate is the
      known site two before the place and a circle of odd contact is scanned from the left, where unset the one has no mate and the
      other rests. Why: on the two-stream line's state the plain contacts carry 0.99 nats to the frontier and the circles 0.46
      (`read-far` at `8` and `7`), and half of each stood idle. Card against host on the same four fields, first run: the strands'
      test with a section of strands facing the past (24 cases) and the known stream at `9`. Whether the line carries the word is
      G-1118-15's read.
    - The row of the site after reading the second site before (`Region::second`, atlas `tower.region-second`; the record of the two
      streams §15; the second bit of the batch's word; the pass's `frontier E strand past second`): in a one-sided region a site's
      opening, and the open place's at each place, take the row `E₊` of the second place before, where `E₊` read no site there. Why:
      an open place holds the place before it at nine tenths as it opens (the row `E₋`), the second at a half and the third at a
      fifth, no tick carries a farther place in, and the frontier binds about three places. Host: 220 probes of the covector match
      the code's difference and a place's face is the same bits in the passage cut after it. Card against host, bit for bit, on its
      first run: the strands' test with a section mixed with the second row (40 cases). Whether the line carries the word is
      G-1118-17's read.
    - The level as a strand hears it (atlas `tower.level-before`; the record of the two streams §10 and §11): on a tower whose glue
      carries the block `B⁻`, `b_B⁻` (`Constitution::level_before`, `athena host complete-language open-level`; founded at zero, carried
      in the learner's state), a passage read by two streams cuts its known stream where a one-sided stream can name a site (no
      earlier place within a section of news carries news as large), restricts each epoch over its known sites through the law's
      `A`, runs the level's field with each epoch hearing only the epochs before it, and hands every known site, and the open place
      at every place, the epoch before its own through the block (`scale_forward_before`, `scale_return_before`, `strand_level_cut`).
      On the card the host cuts the batch from the news the card reads at the known sites (`field_level_news_strand`), an epoch's
      known sites are one run and the sites that read an epoch two (`field_level_chart32_spans`, `field_level_chart64_spans`), a
      site that reads no epoch takes nothing (`LEVEL_NONE`), and the level's words carry the known stream's word. Card against host,
      bit for bit: the strands' test on a fifth field, the tower with the block drawn (30 cases), and sixteen small cases forward
      and returned (`the_level_a_strand_hears_on_the_card_step_by_step`). It is the carrier a level's own receipt needs; by the
      level's rows in the atlas it is not expected to move the frontier without one.
  - owed, in order: the composite's remainder at the place level (the record of the two streams §12 to §14: the frontier's excess
    stands inside units, 0.4 nats of all places, and about twelve thousand rows a register close most of it); the level's own
    receipt; a writer that keeps the known stream's states and reads one new place a symbol; the second read's mark is left out for
    good unless a reading asks for it.
  - why it was built: the frontier's fall under the control is 0.1603 + 0.0458 ln(sections / 3,000) over six laps with the share, a
    fifth lane of 32 buys nothing there in its first lap (one lap, which is no null on the lane), and a frontier comparison cost a region's whole read (the frontier record
    §5 and §7).

- **A founding law, and a lock that closes** (November 16, [the record](../research/records/2026-11-16_THE_LINK_THAT_SLIPS_IS_THE_LOCK_A_FAR_DIGIT_ARRIVES_AT_A_TENTH_OF_ITSELF_THE_SUMS_LAW_SITS_IN_A_PRODUCT_NO_READING_REACHES_UNTIL_THE_LOCK_CLOSES_AND_A_PART_ENTERS_BY_A_TENSION_READ_ALONG_ITS_CONSUMERS_EQUATION.md)). Every part
  of the engine enters at zero or with drawn operands; the founding law of October 24 (`contact.pool-founding`) stands in a host ruler
  (`tools/tension_ruler.py`) and in `found-crossing`, unused. A lock's temperature is one entry a head and receiver kind (`Loci::temper`),
  the open row's weights are formed afresh at every tick, and the readings of that day place the line's missing step there.

- **The cut's second part** (C5): the kernels' headers (one header a phase). The October items stand in their objects' modules. The renames stand (`Constitution`, `Declaration`, `Loci`, `Learner`, `Realization`, `Host`, `Resident`,
  `Codec`, `Forward`, `ReadLogits`, `Next`, `Receipt`, `OwnedRegion`); the module paths `field` and `hnn::field` stay.
- **The headers** (C7): every module and kernel header in the form of
  [THE_CONSOLIDATION §5](plans/THE_CONSOLIDATION.md#5-the-engines-cut-by-object) (object, equations, kind and index, kernels, Lean,
  atlas, records), its dated reasoning moved to the records. Most of the cut modules still open with a line naming
  the cut; this guide's §3 is their map until then.
- **The engine line's builds** ([THE_CONSOLIDATION §11](plans/THE_CONSOLIDATION.md#11-what-the-campaign-leaves-to-the-engines-line)):
  the symbol's word in place of the codec's sheet, the extents of §4 read from their laws, and one family of sum and
  scan kernels for the five index sets of §2, each with its guess fixed first.

## 11. The theory's laws against the engine

Read before any design on how the machine learns, and kept current by it (the guide's method rule of November 17). Each row names a law
the theory states, its owner in the records or the objects, and what the engine holds in its place, by its source. The reading of
November 17 is [the record of the step back](../research/records/2026-11-17_ATHENA_DOES_NOT_COMPOUND_NOTHING_BINDS_NOTHING_TEMPERS_AND_ONE_COMPARISON_TRAINS_EVERY_PART_THE_PLAIN_ENGINE_DOES_NOT_TAKE_A_HELD_SUM_IN_TEN_PASSES_AND_A_PART_WITH_ITS_OWN_FACE_DOES.md),
corrected the same day by [the record of the dwell](../research/records/2026-11-17_ATHENA_TAKES_HELD_SUMS_WHOLE_WHEN_SHE_DWELLS_ON_ONE_WORLD_AND_THE_LINE_NEVER_DWELT.md):
the engine takes a pair law by its own descent when one world is dwelt on, and the line never dwelt.

| The theory's law | Its owner | What the engine has (November 17) |
|---|---|---|
| Every receiver has its own receipt; no global scalar or gradient; learning per contact | the objects' receiver and receipt; #405; the lens of October 24 (a difference gauged from the part's own place) | one comparison at the readout's face and one at the opening (which does take a pair law by its own descent when a world is dwelt on: the record of the dwell, below); every lock, value, product and return is trained through all that follows it (`adjoint.rs`). The closed face (`closed.rs`) is the one part whose rows are compared themselves **November 23:** one lap whose places were nearly all the repository's own text took its register (held theory −0.150, held Lean −0.216 nats a place) and moved every old register by +0.135 to +0.289; under the mixed passage the material's moves over a lap's thirds walk (persistence 1.02 to 1.08) and under that dwell they hold their direction (1.27 to 1.37) ([the record](../research/records/2026-11-23_A_DWELL_ON_THE_REPOSITORYS_TEXT_TAKES_ITS_REGISTER_AND_FORGETS_THE_OTHERS_THE_MIXED_PASSAGES_PULL_IS_A_WALK_AND_THE_DWELLS_HOLDS_ITS_DIRECTION.md) §3, §4): what one register's comparison deposits overwrites another's, since nothing in the constitution is reached by one register's tension and not by another's |
| Learning is locating keys by loop closure; a founding where the tension cannot be bridged; learning steps at each founding | the keys and navigation postulate; [October 24](../research/records/2026-10-24_WHAT_A_CONTACT_CANNOT_BRIDGE_IS_ITS_EFFECTIVE_TENSION_AND_THE_TENSION_FOUNDS_THE_FACE_THAT_CARRIES_IT.md); [October 25](../research/records/2026-10-25_A_LAP_OVER_THE_SAME_TEXT_FOUNDS_ONLY_WHAT_THE_LAST_LAP_MADE_REACHABLE_SO_LEARNING_CLIMBS_STAIRCASES_AND_STEPS_AT_EACH_FOUNDING.md); atlas `contact.pool-founding`, `key.ring-closed-from-rows-menu` | no founding law. Growth is by hand (`found-lane`, `grow-crossings`, `found-closed`), its operands drawn or solved by a host ruler |
| No store is at rest: a store stands by upkeep, relaxes and has a finite quality; retention is a quotient | the stores-and-caches law (November 11); the retention contract; atlas `store.finite-quality` | the deposit's leak is a state of the learner since November 17 (`Learner::leak`: each entry relaxes by `2^(−leak)` of itself after its step), absent from every line's state and unread on anything but a small world; nothing is pruned or merged. **November 22** (`agent-inferred`, [the record](../research/records/2026-11-22_A_RELEASE_KEEPS_A_CLASS_WHERE_WHAT_IT_TAKES_IS_A_BOUNDARY_THE_DEPOSITS_STEP_IS_A_SHEAR_SO_A_PART_TURNS_BY_ITS_RATE_OVER_ITS_SIZE_AND_LENGTHENS_AT_EVERY_STEP_AND_THE_CONSTITUTIONS_ONE_RELEASE_HAS_NEVER_RUN_ON_THE_LINE.md) §3 and §5): the deposit's step does not know its part's size, so a part turns by its rate over its size (on the floor line of November 11 a family travels the same distance a lap in lanes 4.5 to 8.9 times apart in size) and a part read as a ratio lengthens at every step; under the leak such a part rests at `2^(−rate) √(c 2^(leak − 1))` and turns by the leak alone, so the leak is not switched on at the deposit's own rate (a sixteenth of the store line's sizes, fifteen times the turn), and one value rests no two blocks alike |
| A temperature is a store's state | the method rule of November 13; atlas `deposition.rate-temperature-standing-spread` | the deposit's rate is one constant: `2^(−12)` in every state of the store line from lap 1 to lap 94, every part at octave 0, no `rates` line. `RateParts::updated` has no caller outside tests and cannot go under the base, and the step's transfer is printed each section and never acted on (`store.rs:5`). The state is a walk at that step's noise (mean `|m|/√v` 0.19 where noise alone gives 0.21; successive moves point against each other; the field's material moves 2% of its rms a lap at lap 21 and at lap 93). A cooling law is owed and is what the rule asks for: on November 4 a constant step's floor read 0.032 to 0.053 nats a place and cooling released 0.043 at once, and the law was retired that day because its price read empty ([the audit](../research/records/2026-11-18_THE_LINE_FLAILS_BECAUSE_A_FIXED_RATE_DEPOSIT_TRACKS_AN_UNSHUFFLED_MOVING_TERRAIN_PARTS_ARE_ADDED_AND_NEVER_REMOVED_AND_PAST_CONFIGURATIONS_WERE_BARRED_BY_NAME.md) §1.1; [its companion](../research/records/2026-11-18_COOLING_WAS_MEASURED_ON_NOVEMBER_4_AND_RETIRED_THE_LINES_LEVEL_IS_TRADED_BY_ITS_MIX_AN_OPEN_PLACE_IS_NEVER_A_SOURCE_AND_A_CHANGE_TO_A_LINE_RUNS_BESIDE_A_CONTROL.md) §4, with a direct read's guesses fixed) **November 18:** the rate was read as a state for one lap from lap 70 (`set-rate`, with the step's remainder carried so a cool rate still moves a face-grain entry): at `2^(−12)` successive thousand-section moves point against each other (cosines −0.195, −0.171) and the end state reads 0.017 nats a place above its lap's mean; at `2^(−16)` they align (+0.227, +0.130) and the end reads as the mean; at `2^(−14)` the cosines stand at zero. The level at the mean moves by 0.003 at most and the writes not at all ([the record](../research/records/2026-11-18_A_COOLER_DEPOSIT_STOPS_THE_STATES_WALK_AND_LEAVES_THE_LEVEL_AND_THE_WRITES_WHERE_THEY_WERE_AND_THE_LEVEL_IS_WORTH_A_SIXTH_OF_A_NAT_WHERE_THE_WRITES_ARE.md)). A law that rests the rate where its travel's cosine is zero is owed as upkeep; it is not what holds the level. |
| A lock binds: past its bifurcation a row commits to its sources | the parametron (the Ising lock, the pump as inverse temperature) | a row is a soft mixture; its temperature is one deposited entry a head and receiver kind. The rows of November 17 hold 0.29 to 0.39 of their weight on the sources a sum's place needs |
| A symbol is a word: a located turn on a few coprime rings, its rows shared at a residue | the method rule of November 12; the located transport of October 5; [October 26](../research/records/2026-10-26_THE_OPERANDS_ARE_HELD_BY_LOCATED_STRANDS_AND_THE_RESULT_IS_READ_ON_THE_RING_THAT_CLOSES.md) | a class indexes free rows of the encoding (three tables of `A + 1` rows of `D`); a symbol enters a carry circle as its drive and never as its turn. **November 30:** the word's first-order terms are built (`Constitution::word`, `found-word`): rows on rings of periods 5, 7, 8 and 9 beside each table, the free row kept as the series' last term (or dropped, `pure`), the key the byte's own residue and its location by deposition owed (atlas `code.key-move-first-order`); read onto the word, the line's tables keep 0.205, 0.111 and 0.127 of their power. Measured at a consumer on November 30: copies and reversals written 16 of 16 whole on digits hold 3 of 79 and 0 of 80 items on letters, a letter's row lying 0.11 inside the span of the ten digits' rows (`tools/row_span.py`; [the record](../research/records/2026-11-30_A_MOVE_IS_FIXED_ON_THE_SPAN_OF_THE_ROWS_IT_MOVED_A_KIND_IS_CALLED_BY_THE_SYMBOLS_ITS_RECORDS_ARE_MADE_OF_AND_A_DRAWN_COUNT_OF_RECORDS_CARRIES_A_RECORDS_ADDRESS_TO_EVERY_DEPTH.md)) A sixth table writes a symbol and stands on no ring: the unit bank's readout, one row a symbol (`field/unit_bank.rs`). On the cross arms at 400 sections, the host's writer with that readout as trained and at zero: on five tables and a located key she copies a lowercase letter no move writes in 2 and 12 of 36 items, and on three tables the shown copy of digits is 42 and 5 of 42, the bank's rows holding the shown moves her tied tables had not taken; a readout on the word can hold against a symbol only a contrast between residues (Lean `MoveSpan.tied_contrast_rectangle`; atlas `encoding.readout-on-the-word-singles-out-no-symbol`; [the record](../research/records/2026-11-30_A_MOVE_REACHES_A_SYMBOL_BY_THE_IDENTITY_IT_SHARES_WITH_THE_SYMBOLS_THE_MOVE_WAS_SHOWN_ON_A_WORD_ADDED_BESIDE_PRIVATE_ROWS_CARRIES_NOTHING_AND_THE_KEY_THAT_CARRIES_CUTS_ACROSS_THE_CLASSES.md) §11) Trained with that readout at zero and held (`hold-bank-read`) she copies the unseen letter in 47 of 108 items; with it tied on the word as a sixth table (`SymbolWord::tables`, `six`) in 6, because the bank's drive still holds a drawn row a unit's spelled word, so the readout stays out wherever a word stands and the bank's return is its drive composed from the unit's symbols' rows (unbuilt). A reversal shown on ten digits, nine of them on one row of ring 7, writes in a capital's place the digit on the capital's rows of rings 3 and 5: a move carries a ring as far as its shown symbols differ on it (atlas `encoding.ring-at-one-row-written-not-carried`; the record's §12) The control on free rows with that readout out copies the held letter in 20 of 108 items and writes its capital in 38, against 47 and 1 on the located key's word and 18 and 1 on the class-order key's, and keeps the shown moves the words lose (360 of 372 against 325 and 333): the fit deposited on the shown symbols' rows turns a held letter into its capital, since off the operands it was shown a transport is its founding (Lean `MoveSpan.deposit_off_span_is_founding`; atlas `encoding.off-shown-operands-a-transport-is-its-founding`). The path that is the identity on every row, a heard site's own `enc` row carried to the answering place's lift by the lock's share, is built on the host (`Constitution::heard`, `found-heard`, `face_of_heard`, `heard_returned`; atlas `tower.field-heard-rows`), its card half and its arm the lead's. Set by hand at the control's state on head 0's own shares it takes a held letter from 0.36 of her face to 0.74 at 16 bits, where the same head's value through its own chart reaches 0.53. That head holds a copy's source from the second tick on and a reversal's only at the last, and the reversal's lock holds 0.13 of its row on a held capital's source: an address is fixed on the rows it was shown on as a content path is (the record's §13, §14). Run on the card as two arms of 400 sections on the cross world alone, the gate founded at zero and at one, the term keeps every shown move (shown copies 364 and 363 of 372 against the control's 360) and takes the unseen letter from 20 to 33 and 34 of 108. Read on the host at the second arm's state: her own lift, relieved of a shown symbol's identity, names an answer's kind (the unseen letter 0.116 with the term taken off, 0.530 with it); a heard letter's row brings its capital 13.7 of its own 24 bits; and past a line's first item the lock holds 0.56 to 0.85 of its row on an unseen source. On the held passage a gate of one takes her code from 1.541 to 3.196 nats a place and the place's own read holds 0.12 of the variance of the place's best gate, so the term's form for the line (its pairing, its gate's operand) is not derived (the record's §15). Read by hand since: a gate fitted on her code from the place's own read or from the two faces' shapes shuts on the passage, and what she is shown gives it no covector that opens it at an unseen symbol; the head's shares read as a second face under one budget of mass reach the lock's own share on an unseen letter, 0.77 to 0.80, and leave her lift its own comparison; the two faces weighed by their own record (the atlas's `hnn.receiver-mixture` with a leak) take the letter from 0.40 to 0.60 inside one record and cost the passage 0.005 to 0.09 nats a place (the record's §15.8). The address read since on planted lines: on the sets a move was shown on, a copy's lock and a reversal's hold the right site on a line of one repeated symbol as on distinct ones, so the address reads place; a never-shown symbol breaks it through the key of the source standing next to it, by the lock's own form (a capital source after a lowercase letter 0.788 against 0.951, and 0.04 where only the key's side holds the letters); the located word repairs a copy's address on never-shown letters, 0.667 to 0.850 over 160 items, and leaves the write (the record's §16). A reversal shown on a second set (the lead's arm, read on the host at 400 and 800 sections): its address carries to never-shown letters at three quarters of its shown sets' (0.539 beside 0.72 and 0.73, then 0.731 beside 0.95), and the write does not (0.170 where the address holds, the copy's 0.632): her lift under a move's word places the sets that move was shown on, a line of one repeated symbol keeping the loss; and under the word a heard row's tied pairing does not single out its symbol (a never-shown letter 12.1 bits, another class 13.3), so the rows in the lift move that letter by 0.07 where the head's shares read by symbol hold 0.45 to 0.73 (the record's §17; atlas `encoding.write-under-a-move-places-the-sets-the-move-was-shown-on`, `encoding.tied-pairing-of-a-heard-row-is-blind-where-rows-share-rows`) The second face is built on the host (`HeardJoin::Shares`, `found-heard … shares`, `Constitution::heard_mix`, `heard_joined`, `heard_second`; atlas `tower.field-heard-shares-second-face`), its card half the lead's: the head's row summed by symbol joins her face under one budget whose split is a face of two receivers, the block's gate reading its logit (a founding at zero is the equal budget; held as a clamped share the gate's covector had no bound at either end, and the card's first arm was refused at its fortieth section, the record's §19 and atlas `receiver.budget-split-held-as-a-share-has-no-bounded-covector`), what the head holds on far crowds staying hers and her face keeping a grain, and the comparison's covector parts to her logits (by her part of the joined mass), the budget's logit (a difference of two shares, within one) and every source of the row, so the address at an answering place is trained from the comparison there. By hand before the build, a gate fitted on the answering places of shown lines stood at 0.55 over their items and 0.000 at their ends and carried by place to never-shown lines; at the last tick the shown kinds shut it, so the block holds the second tick (the record's §18). Trained on the card from a state fitted on every shown kind, the shown world deposited the split shut (0.13 at the shown items, 0.10 at the never-shown ones, 0.01 at line ends at 400 sections, the head still on the reference): a section compares every place past a line's first, the head is silent at the prompt's places and each shuts the split by its whole share, and the answers tie. Planted open at the answers on the same state it carries both moves to the never-shown letters (the reversal 79 of 105 items beside 26, the copy 81 of 108 beside 40, the shown kinds kept), so what the form lacks is a flux of compared places where the head beats her (the record's §20; atlas `encoding.second-face-split-is-moved-only-where-the-two-faces-differ-and-reads-place`, `encoding.second-face-planted-open-at-the-answers-carries-both-moves-to-never-shown-letters`). Lines that mix symbol sets supply that flux, and carry by themselves: over 400 dwell sections the mixed lines alone take the reversal on the never-shown letters from 26 to 55 of 105 items and the copy from 52 to about 70 of 108 through her own face, the shown kinds kept (a line's set had been placing the move), and the second face on them adds 16 items to the reversal while her own face learns at her part of the joined share (the record's §21; atlas `encoding.what-is-constant-along-a-record-places-the-move-and-lines-that-mix-sets-carry-it-to-never-shown-symbols`). Its card half (the lead, November 30: `field_heard_join` after `field_face`, her own face kept for the return; `field_heard_second` and `field_heard_second_dr` in the reverse; `field_heard_meets` refusing a level's join that reaches a joined place) holds parity with the host on 3 dwell sections at the second tick, under the clamped gate first built (`research/records/receipts/2026-11-30_symbol_word/heard_parity_second.txt`) and under the two-receiver gate (`heard_budget`; `heard_parity_logit.txt`); a loud face under it is refused. A state whose unit bank meets it takes the bank out first (`drop-bank`, `Learner::without_unit_bank`) |
| A composite is its factors' strand, composed by the machine; a level reads units the level below committed | the same rule; the level on its news (November 13) | the level's sites are landmarks of her own news (an epoch 8.6 places and 9.5 nats on the night's state, 36% of them led by a word's first letter), and the level's state of an epoch holds under a tenth of any of its symbols, 17% of its identity and nothing of the epoch before: it has no comparison at its own grain ([the record](../research/records/2026-11-17_ATHENA_TAKES_HELD_SUMS_WHOLE_WHEN_SHE_DWELLS_ON_ONE_WORLD_AND_THE_LINE_NEVER_DWELT.md) §19; `read-level`, `tools/level_ruler.py`). Read against the tree, a level is a codec that carries its decoder and closes a scale square, both read at the symbols' face; the built one was founded on a saddle, has no receipt at its grain and folds a winding epoch ([the design record](../research/records/2026-11-17_A_LEVEL_IS_A_CODEC_THAT_CARRIES_ITS_DECODER_AND_CLOSES_A_SCALE_SQUARE_BOTH_READ_AT_THE_RECEIVERS_FACE_THE_BUILT_LEVEL_WAS_FOUNDED_ON_A_SADDLE_HAS_NO_RECEIPT_AT_ITS_GRAIN_AND_FOLDS_A_WINDING_EPOCH.md), nothing built; atlas `tower.level-receipt-codec-and-square`). Read link by link on November 18 (its §9; `read-level ... links`, `tools/level_links_ruler.py`): the moment holds a unit's strand (its bag at 721 thousandths, its order at 522), the built restriction keeps what a drawn one keeps (480 and 169 against 410 and 218), and nothing linear in the units relieves the fine comparison at the level's locus, so the one comparison gives a level no slope (atlas `tower.level-restriction-is-its-draw`, `deposition.no-linear-tension-at-the-levels-locus`). The chart addresses a place by its news phase, so three quarters of the places under one nat share their sixth of a turn with the place before and a level cannot hand a dark place its own turn; her excess stands there, and it waits on the place level's binding order, about four symbols (its §10; atlas `tower.news-phase-chart-blind-to-dark-order`). A face fitted at each tick: the opening codes like a count of two symbols, the ticks before the split do not bind at the compared place, each tick after it binds one symbol, and what the level prolongs enters before those ticks; what the written places it reads hold at the split is unread (its §11; `tools/tick_face_ruler.py`; atlas `tower.field-place-binds-one-symbol-a-late-tick`) **November 18:** with the level's prolongation zeroed the line's own means read 0.15 to 0.21 nats a place higher with one place open and 0.23 to 0.29 at whole masks (laps 70 and 94), so the field as trained leans on the level's return, with a restriction that keeps what a drawn one keeps. |
| A lap rereads: learning passes again over the same composition, and the machine's own navigation chooses what it reads next | the staircase record (October 25) and its lens (one can pass over any sample again and keep deriving); the keys and navigation postulate; Brandon, November 17 16:08Z | the cut takes the slice with least progress against its quota, each slice's pieces in order, before any forward, and never returns (`passage::Cut::next`): 701 MB taken once by lap 94, every section a mix of all seven slices. About 160 to 200 thousand records of one law, in any arrangement tried, took a held sum ([the record](../research/records/2026-11-17_ATHENA_TAKES_HELD_SUMS_WHOLE_WHEN_SHE_DWELLS_ON_ONE_WORLD_AND_THE_LINE_NEVER_DWELT.md)); the line met 1.6 million such sums at a hundredth of each section's places, under states that often open an answer with its operands, and never did (unexplained by the pass alone) |
| Generation refines a joint field and releases its boundary | the generation and action law | the release draws a run of places from one read's faces, each from its own face (`release.rs`) The line's training states (`passage::state_of`) are half writer states in the octave order of distance, every open place compared and a true end given, and half masks at `τ = u²`; a place at a place-order frontier with everything before it known was compared only among those. **November 18:** the frontier's state is a share of the pass (`frontier E`, atlas `tower.store-frontier-state`), the held read cuts it on held text, and the writer that meets it is one place a read in place order (`write-next`); its first lap's guess is G-1118-3 (`research/records/receipts/2026-11-18_frontier/`). |
| A series is released at a tolerance: a store settles to its receiver's grain under the flux that passes through it, and its return reads the settled state | the lens of November 20; the held step of October 27 (atlas `hnn.held-step-covectors`, Lean `HNN/HeldStep`); the stores-and-caches law (atlas `store.finite-quality`); [the record of November 20](../research/records/2026-11-20_A_LANE_IS_A_REGISTER_OF_THE_FACE_AND_NEVER_A_THREAD_THE_CARDS_REGISTER_FILE_IS_THE_PRECISION_LAW_AS_CAPACITY_HEAT_FOLLOWS_EVERY_MERGE_AND_ORDER_ONLY_A_SECTION_AND_A_SERIES_RELEASES_ONLY_WHERE_ITS_TICK_CONTRACTS.md) §8, atlas `tower.field-tick-contraction` | **November 20:** the count of ticks is a declared 4 (`Declaration::ticks`); each tick adds and every reader divides by the face lanes' powers, so a site's state fills as a running mean and nothing in it is damped (atlas `tower.field-tick-running-mean`; the held tick was withdrawn on November 15 for that reason). The return composes the transposed ticks from kept shares, 280 octets a pair of sites (`read_octets`), which is why a section is three batches. The record named two host readings; both are read. **November 21:** the trained tick does not contract: on L71's end state the chart settles only as a running mean (the residual by tick), and a site's own block of the tick, read by finite differences at ticks 4, 8 and 16, has steady exponents on the lanes' fill, about 82 of 224 modes released as a power, about 70 held and about 72 boosted as a power ([the record](../research/records/2026-11-21_THE_BUILT_TICKS_RATES_STAND_STILL_ON_ITS_FILL_CLOCK_A_THIRD_OF_A_SITES_MODES_IS_RELEASED_A_THIRD_HELD_AND_A_THIRD_BOOSTED_AND_THE_CONTACT_KERNELS_WAIT_ON_THEIR_LOADS.md), atlas `tower.field-tick-rates-on-the-fill-clock`). So no tolerance releases the tape at this form; the boosted third is what a leak must contract, which a uniform leak cannot and a news write does where its reading sees it |
| A width is the machine's: a register of the face is founded by the tension at its locus, sized from its need, read by the blocks that declare it, and released by partition when its price reads empty | the precision law; atlas `radix.register-composition`, `tower.face-lane-composition` and `contact.pool-founding`; [THE_CONSOLIDATION §10](plans/THE_CONSOLIDATION.md#10-declared-extents-that-stand-in-for-laws); the record of November 20, §9 | **November 20:** the line's face is 7 lanes of 32, each founded by hand (`found-lane`) and kept where its level fell under a control's; every block reads every lane, the same at every place, and no lane is released. A face lane holds no radix (nothing carries from one lane to the next; the carry circles hold the engine's only carried digits). The piece not in hand is the ruler that sizes a register (G114 sized none) |
| Reach is a contact's strength times a friction matched to the distance, and the exponent of a head's prior is its own | atlas `wave.matched-friction-reach`, `contact.octave-falloff-navigable`, `tower.field-reach-on-clock` (November 13, designed); the stores law (no store is at rest) | **November 21:** the built falloff fixed the exponent at one bit an octave for a turned head and at none for a still one, so at a copy's answer digit head 0 put 0.65 of its row on the operand digit and 0.28 on the same digit of the earlier records, and a ruler's friction of one bit an octave there took the copy digits from 0.54 to 0.06 nats at 0.015 nats a place of text. Each head's friction of distance (`Declaration::friction`, two a head) is founded at zero and located by its own covector ([the record](../research/records/2026-11-21_A_STILL_HEAD_WEIGHS_NO_DISTANCE_SO_A_COPY_READS_THE_RECORD_ABOVE_AND_EACH_HEADS_FRICTION_OF_DISTANCE_IS_ITS_OWN_REACH_FOUNDED_AT_ZERO.md), atlas `contact.friction-of-distance`). One number a head and kind moved a twentieth of a bit in a lap and toward less at the open places (W80r); read from the receiver's own state (`Declaration::friction_gate`) it took copy digits from 0.549 to 0.269 nats, copies written whole from 3 to 7 of 16 and whole records from 37 to 41 of 96, at −0.0001 nats a place of text (W80g against W80t), and the line takes it |
| A move's hand is the sign of its determinant and its kind is its pump against its turn (turn, free fall, lock, collapse, flip); order, comparison and storage live in the reflection, and a chain composes where its contacts meet opposite hands | [the record of November 22](../research/records/2026-11-22_A_HELIX_CARRIES_TWO_SIGNS_AND_ITS_HAND_IS_THEIR_PRODUCT_A_RING_ALONE_HAS_NONE_THE_MIRROR_CARRIES_ORDER_COMPARISON_AND_STORAGE_AND_A_CHAIN_COMPOSES_WHERE_ITS_CONTACTS_MEET_OPPOSITE_HANDS.md); atlas `motion.pumped-move-kinds`, `helical.two-signs-hand`, `holarchy.chain-composes-opposite-hands`; Lean `HNN/PumpedMoveKinds`, `HNN/RingHand` | **November 22:** each circle's move `γQm + η conj(Qm)` (`carry_gate_pumped`) reaches every kind, a flip where `|p| > 1` on the pump's chart and a turn where `|p| < 4|q|/(4 + q²)`; at P48 the pump's rows stood at a tenth of the turn rows, the kinds the line's moves take are unread (a guess for the lead of 21:37 UTC: at least 90% turns, under 1% flips), and no circle is read in its own hand (October's `hand_after`, inert while nothing flips) |
| An act is read by its answer: play is an act answered in kind, and a comparison supplements the passage's only where one reader's law is least for both at every state the reader cannot tell apart; a body of members hands news on as a wave where each carries what it is handed | [the record of November 23](../research/records/2026-11-23_PLAY_IS_AN_ACT_ANSWERED_IN_KIND_AN_UNANSWERED_ACT_TEACHES_ITS_READER_TO_DISCOUNT_IT_A_RECEIVER_IS_BUDGETED_BY_ITS_PORTS_EVERY_MEDIUM_PROPAGATES_AND_FADES_BY_ITS_QUALITY_AND_A_RHYTHM_IS_A_PERIOD_CARRIED.md); atlas `receipt.world-answers-own-act`, `receipt.unanswered-act-is-discounted`, `receipt.probe-reads-its-loop`, `contact.handed-turn-travels`, `lock.carried-period-reads-no-news`; Lean `HNN/AnsweredAct` | **November 23:** the answered act is built (`PassWorld` with `records` of one or more, `athena::world::react`) and ran on sums on November 16 and 17, never on the brackets, copies and reversals the line partly holds; the draft world (`records` zero) compares her draft's places with the passage's own symbols, which are no function of the draft, and its two arms cost the held theory +0.0112 and +0.0442 nats a place at 92 and 354 drafted places a section; nothing probes a rate, a temperature or a halt by its own wiggle; and the lead's read of that day holds the word before at 0.225 and the word two before at 0.024 at a word's start, with no state read that carries a count of words (three guesses for the lead, G-A1 to G-A3, in that record's receipts) |
| A fading medium carries by a cycle that closes and keeps a count or a pair of opposite hands: a level is the difference tone of the level under it, nested-depth is the index of a push and its pop, and a unit is a loop of the parts' own ratios that nearly closes | [the record of November 23](../research/records/2026-11-23_A_FADING_MEDIUM_CARRIES_BY_A_CYCLE_WITH_A_HAND_AND_KEEPS_WHAT_A_COMMON_TURN_LEAVES_A_COUNT_OR_A_PAIR_OF_OPPOSITE_HANDS_A_UNIT_IS_A_LOOP_THAT_NEARLY_CLOSES_ITS_COMMA_IS_ITS_REMAINDER_AND_NESTED_DEPTH_IS_AN_INDEX.md); atlas `swing.retraced-stroke-moves-nothing`, `pair.common-turn-leaves-opposite-hands`, `tower.level-is-difference-tone`, `code.nesting-depth-is-index`, `key.loop-closes-a-sleeping-link`, `ratio.unit-is-a-loop-that-nearly-closes`; Lean `HNN/HandedCycle` | **November 23:** the level's restriction is a linear moment times the level's own clock and holds no product of two parts of the read; the level is declared with no carry circle, pump or friction (`level_declaration`) and under a one-sided stream hands each place the epoch before its own, one epoch late; the turned heads' skin is `e^(−2π d/n)` for every ring, 0.0019 after one period, the end of no quality, by a constant of November 1 that the width table holds no row for; read on W99's mean, the word before stands at 0.289, 0.128, 0.028 and 0.005 over the next word's first four letters, the word two before at 0.012 to 0.041 rising with the length of the word between, and no count of words is carried (0.002); no width, grain or address is taken from a near-return of two of the machine's own periods; the level's own comparison at every open place (`Scale::receipt`, the lap W101r beside W101) left the word two before at 0.025 beside 0.024 and every held register 0.025 to 0.060 nats a place worse, the level travelling 2.7 times as far: the receipt reads the prolonged row as a ratio to its own power, so the row's size is its gauge, and the passage's pass adds the same row unscaled, where its size is a state (the record's §21, atlas `receiver.size-is-one-readers-gauge-anothers-state`); link by link the receipt doubled what the row carries of the handed epoch's bytes and the join loses nine tenths of it (0.161 in the row, 0.018 in the joined state), the row at 0.03 to 0.08 of the state's power in the state's own lanes, which the precision law's clause of November 21 names (a magnitude far under a word's unit is a partition of its own, never leading zeros; the record's §22); the splices (the record's §23): W101r's fine field with the control's level costs +0.0378 nats a place beside the arm's +0.0355, and the control's fine field with W101r's level +0.0792, so the lap's cost stands in the fine material and both routes run (G-H10 (b) missed on its second clause); guesses G-H6, G-H7, G-H9 and G-H11 to G-H14 are fixed and unread (in that record's receipts) |
| An act reaches through a channel it opened with a loop, a stroke out answered by a stroke back through the same cut: the loop carries its area up to the least cut it threads, a question is the stroke out, the first person is the anchor the loop returns to, and a limb's reach is bought by nested depth | [the record of November 23](../research/records/2026-11-23_A_QUESTION_IS_THE_STROKE_OUT_OF_A_LOOP_ITS_ANSWER_CLOSES_THE_LOOP_CARRIES_ITS_AREA_UP_TO_THE_LEAST_CUT_IT_THREADS_THE_FIRST_PERSON_IS_THE_ANCHOR_IT_RETURNS_TO_AND_A_LIMBS_REACH_IS_BOUGHT_BY_NESTED_DEPTH.md); atlas `receipt.draw-weighed-by-its-return`, `holarchy.flow-out-of-a-cut`, `tower.reach-is-bought-by-depth`, `swing.two-anchors-fail-to-commute`, `radix.place-is-a-link`, `receiver.answer-sized-to-its-cut`, `receiver.own-anchor-has-no-own-address`; Lean `HNN/ReachAndCapacity` | **November 23:** on the act path a draft already selects what the field reads next and the world answers it in kind, and the draft is known context and never compared, so nothing an answer does reaches the face that drew the draft; the world's reaction is a function of the draft's text alone, so a mark of who released a line carries no news there; the level with its own comparison holds along its own clock (the last byte of the epochs two and three before the handed one at 0.092 and 0.047 at the level's read, 0.019 and 0.001 at the restriction) and the join takes it (0.003 and 0.001 joined), the hold standing among the skins of the level's short rings, a constant; a write ends at the codec's void or at `RUN` places; guesses G-Q1, G-Q2, G-Q4 and G-Q5 are fixed and unread, G-Q3 held on W101 and missed on W101r (in that record's receipts) |
| A region read one-sided continues by a site: the states of the sites that stand are sufficient for every continuation of that region, so a place written costs a site and a whole reply one forward of the finished region (a realization's partials, a state a place, and no retention: what a receiver holds of a passage is its moment appended a symbol at a time, in stores whose reach is their quality, and its deposit); and a receipt belongs to a state and a partition, so one forward serves every reader of that state | the retention contract; [the record of November 24](../research/records/2026-11-24_A_LAPS_CARD_TIME_WAS_ITS_READS_THE_HELD_READ_RAN_ONE_FORWARD_FOUR_TIMES_A_ONE_SIDED_REGION_CONTINUES_BY_A_SITE_AND_A_READ_IS_SIZED_BY_THE_SCATTER_BETWEEN_LAPS.md); atlas `tower.one-sided-region-continues-by-a-site`, `receipt.one-forward-serves-every-reader`, `receipt.read-sized-by-its-laps-scatter`, `tower.region-known-stream`, `tower.region-strand`, `tower.level-before`; Lean `HNN/ContinuedRegion` | **November 24:** training and the held read's rows S compare every place of a passage in one forward (`Region::strand`), and the writer does not use it: `write-next` rebuilds its region and runs the whole forward at every place it writes (the wide panel's 160 rows of 96 places, 2.5·10¹⁰ pairs in 60 s), and no command continues a region by a site; a lap's reads ran one forward of rows P four times on one state (three held reads on nested held sets and the loudness read: 32 of a lap's 56 minutes of reads at W108, `tools/lap_cycle.py`), which the lead's read with the word `open` on the widest held set alone removes from W109 on, the loudness still a forward of its own; the held read's count of places is handed in at the command; guesses G-C1 to G-C3 are fixed and unread (in that record's receipts); a region's currents open and end with the region, the learner's state carries none, and the writer deposits nothing, so only laid-out text spans a turn, and no store's reach stands between a few places and a lap's deposit (that record §6, what it is not) |
| Context is a calendar: a receiver reads counts of one cycle against another and nothing else of time, a unit is attained from another only by a winding (a carry up, a comma down), a count stands while its store rings and is kept true only by comparison, a silence is read by two unlike fades and by no single one, and what is held of what was met is each store's fading share by the octave of its age with the counts and links that stand until a crossing | the aeon, epoch and cycle of the objects; the precision law's clause on grains; [the record of November 24](../research/records/2026-11-24_CONTEXT_IS_A_CALENDAR_A_RECEIVER_READS_COUNTS_OF_ONE_CYCLE_AGAINST_ANOTHER_A_COUNT_LASTS_AS_LONG_AS_ITS_STORE_RINGS_ONE_FADE_READS_NO_GAP_AND_TWO_READ_IT_AND_HER_RINGS_FADE_BEFORE_THEY_TURN.md); atlas `aeon.context-is-a-calendar`, `aeon.count-survives-every-retiming`, `aeon.one-fade-reads-no-gap`, `aeon.count-asks-for-quality`, `aeon.uncompared-clock-errs-by-the-count`, `tower.local-ticks-draw-a-cone`, `store.finite-quality`, `wave.fade-per-turn-is-the-quality`, `hnn.tower-news-clock`; Lean `HNN/ComparedClock` | **November 24:** the line's two turned heads stand on the tower of twos (2 to 4,096) and the tower of threes (3 to 6,561) at its reach of 3,771, and the skin's one constant leaves every ring `e^(−2π) = 0.0019` of itself over its own turn, so no ring hears its return and no two rings stand through a meeting (3 and 4 meet every 12 places, 243 and 256 every 4,785); a head's clock is a running sum of class rates, read only as differences between sites of one region and compared with no coarser cycle, so it errs by its count, and the skin is what keeps that from being read; the near field resolves a place within six and the far field a displacement to its octave, the right shape for the fading share; the 512 carry circles are the one store whose quality is its own state (founded at five places, the friction deposited); the level is one winding up, about 3.6 places an epoch, handed on an epoch late; no current passes a region's end and no store fades through a gap between regions, so a silence is read by nothing; the constructions in the law's order are a ring's fade as that ring's state (the arm of November 23, guess G-H9), a lock of the fine clock at the level's ticks, and currents carried past a region's end through a silent stretch counted at the boundary (that record §6); `tools/period_panel.py` reads a shown period and a period of periods in her writes; read on W109's mean that evening (that record §12): the panel stood at its floor in every cell, bare rows and drawn alike, which says that a write at the field's temperature does not continue a form no passage of hers holds and says nothing of a store, and the pace table gives a space 8.5 and 3.6 and a line feed 11.5 and 17.9 times a letter's rate on the two turned heads, so that under the skin's tie of fade to turn one space leaves the rings of period 16 and less (9 and less on the triadic head) under a thirtieth of themselves: a unit's tick is a wall; her face on a shown period, read by the lead on W110's mean and cut with a word's length matched (that record §13): she takes a stream's rate of separators within about fifty places and holds no period as a count at any length from 3 to 16, a kept separator costing 0.78 nats at a period of three after seventy repeats and standing at or over a rate reader's `ln P` from four up, and what a shown period adds (a quarter of a nat at three and four, none told from zero from nine) accrues over hundreds of places and is not read off the last separators; a ring hears its return at half strength at a fade a radian of 0.110 of the skin's, and a count carried up a level is a rate there; the lead's ruler reads of the fade on W110's mean (§14): a slower fade brings her code of a long word's separator toward the rate's price with or without a shown period and closes the count she holds at words of two letters, the held code rests within a tenth of an octave of the skin's fade, and her code of a break follows the letters since the last one at one length, words of six letters, where the last break stands half a turn back on the ring of 16 and a quarter on the ring of 32 (0.31 and 0.36 of the 1.10 at a quarter of the fade on two seeds; a word placed on the ring of 32's whole turn opened nothing, G-T6); a fade's covector weighs a source by `x e^(−x)` in fade lengths, so a ring founded at the skin's fade hears its return at a thirty-first of the most, and the construction that reaches a count is a second moment a ring at an unlike fade, read by weights founded at zero; guesses G-T2, G-T4 and G-T5 wait on an arm and G-T7 on a read; **late on November 24** a turned ring's fade is that ring's state where the declaration says so (`Declaration::fade`, `hnn-field-v14s`: `ℓ_s` on the material's grain, `γ_s = 2^(ℓ_s)`, its covector the skin's homogeneity `ln 2 Σ s ∂L/∂s`, card parity unequal = 0; atlas `store.ring-fade-as-state`), founded displaced by `found-fade`, which keeps every other line of the state; on W110's mean the ring of 16 alone carries the opening at a word of six letters (+0.378 at a quarter of its fade, the 32 and the 27 alone nothing) and half its fade buys +0.188 for 0.027 nats a place of held text, so the fade cell of the 2×2 founds it there (G-T7 read: the 16 alone held, the 32 alone missed, the 27 alone held; G-F1; [the record](../research/records/2026-11-24_HER_RINGS_HOLD_THEIR_FADES_AS_HER_OWN_STATE_THE_RING_OF_SIXTEEN_CARRIES_THE_COUNT_OF_A_SIX_LETTER_WORD_AND_HALF_ITS_FADE_BUYS_HALF_THE_OPENING_FOR_A_FIFTH_OF_THE_PRICE.md)); **November 25** (the formal thread's review of the night): with every ring's fade her own state, her deposit on her text moved every ring of 32 and longer to a faster fade and the line feed and the punctuation to faster fade rates, the opening at a word of six letters stayed where it was (+0.016 and −0.009 where the founding read gave +0.19), and by her writes and her held code the night's arms moved nothing (the wide panel 70 to 74% through ten laps, 0.7053 to 0.7045 nats a place); a count ruler reads the terrain's side: a text holds nothing a ring's turn back past sixteen places and a sampled wave holds 0.06 to 0.46 nats a place at every ring (atlas `code.turn-back-information-of-a-stream`), so a second stream is a second strand with its own clock, paired through a contact whose lock is the ratio of the two clocks, and its pairing waits on what a region hands the next; the same day the boundary of an unpaired wave was built outside the machine (`tools/wave_passage.py`: a sample's rank among thirteen levels of equal mass on the octets no UTF-8 text holds, one symbol a sample at the recorder's clock, chart and remainder returning every sample; atlas `code.wave-rank-chart-on-free-octets`) with a slice of ten hours on the PC, and the engine's growth by those octets at a join is the arm's and not built (guesses G-M1, G-M2; [the record](../research/records/2026-11-25_A_NIGHT_OF_ARMS_LEFT_HER_WRITES_WHERE_THEY_WERE_HER_DEPOSIT_ON_TEXT_TRIMS_LONG_RINGS_A_TEXT_ONE_TURN_BACK_TELLS_NOTHING_PAST_SIXTEEN_PLACES_A_SAMPLED_WAVE_TELLS_AT_EVERY_RING_A_SECOND_STREAMS_PAIRING_WAITS_ON_REACH.md)); **what a region hands the next, read that evening:** a ruler's cut of a passage read by two streams (`Constitution::ruler_cut`, `read-reach`'s settings `cut:C:MASK` and `from:C`; atlas `store.cut-read-horizon-thirty-places`, `store.state-at-cut-sufficient`, Lean `HNN/StoreCut`; and, counted over the same codes, atlas `store.far-price-stands-at-recurrence`: past thirty places the whole price of a cut stands at the places whose run of three octets stood before the cut and not since, [the record of the taper](../research/records/2026-11-25_A_RECEIVER_MEETS_A_MEDIUM_THROUGH_A_TAPER_A_ROD_READS_AN_EFFORT_ALONG_IT_A_CONE_A_FLOW_THROUGH_ITS_MOUTH_IT_CARRIES_BY_A_STROKE_THAT_DOES_NOT_RETRACE_AND_SHE_GAINS_FROM_THE_FAR_PAST_ONLY_WHERE_IT_REPEATS_ITSELF.md)) on W117's mean: a cut costs the 192 places past it 40 nats (0.211 a place); with every site heard one by one and every store emptied at the cut she loses 7.7 nats in the first 31 places and 2.9 after, and with the five stores kept and the hearing cut she gets back 3%, so her stores hold about thirty places and everything farther is held by hearing its sites one by one; each store handed alone costs; an open place hearing across the cut as a definite receiver hears far gets back half, untrained; the reading (0.75) is that no compared place of a pass asks a store for a far source (it is heard one by one inside the region, and every store is emptied at the region's first place), which is where the fade family's purpose clauses missed; the construction is a region of a slice's consecutive stretches in which the stores and the return run whole and only an open place's one-by-one hearing begins anew at each stretch, not built (guesses G-R1 to G-R5; [the record](../research/records/2026-11-25_A_REGIONS_FIRST_PLACE_EMPTIES_EVERY_STORE_SO_NO_COMPARED_PLACE_ASKS_A_STORE_FOR_WHAT_STANDS_FAR_BEFORE_IT_A_CUT_COSTS_HER_FORTY_NATS_AND_CONSECUTIVE_STRETCHES_CUT_ONLY_IN_THEIR_SHARP_HEARING_ARE_WHERE_A_STORE_IS_ASKED.md)) |
| A reader holds a stream as nested cycles it locates: a level's unit is a cycle of the level under it that closes, cut where that level's own news stands; its clock is the count of its own units, a duration is a count of one level's cycles against another's, and no frame stands between a source and a reader; depth is the count of nested cycles carried and reach the product of their strides; a level is read by its count in its own unit; and a deposit compounds only where a closed unit is kept as a part for the join above it | the news clock and the landmark law (atlas `hnn.tower-news-clock`, `code.site-isolation-landmark`, `tower.reach-is-bought-by-depth`); [the record of November 26](../research/records/2026-11-26_A_READER_HOLDS_A_STREAM_AS_NESTED_CYCLES_IT_LOCATES_A_FRAMES_CLOCK_BEATS_AGAINST_ITS_SOURCES_A_LEVEL_IS_READ_BY_ITS_COUNT_IN_ITS_OWN_UNIT_AND_A_DEPOSIT_COMPOUNDS_ONLY_WHERE_A_CLOSED_UNIT_IS_KEPT_AS_A_PART.md); atlas `tower.reader-holds-nested-located-cycles`, `aeon.own-cycle-cell-counts-once`, `pair.count-crosses-a-join-one-for-one`, `receipt.level-read-in-its-own-unit`; Lean `HNN/OwnCycleCells` | **November 26:** one level, whose epochs are cut at its own news (8.6 places of text by the read of November 23) and which has no face of its own, so nothing above it can be cut; the day's two boundaries were cut on a frame of 160 samples (the paired slice's loudness and the tube limb's controls and return) and were stopped before they trained, and a steady act of the tube read on those frames moves the place of its return's band under 500 Hz by 20 to 194 sixteenths of an octave at pitch periods of 88 to 200 samples and by none on cells of whole periods (atlas `wave.frame-beats-against-a-steady-act`); read by depth, what the past older than 64 places is worth to her stood at 0.128 to 0.135 nats a place through the joined line's four states and older than 128 at 0.076 to 0.082, while those rows' mean fell from 1.0978 to 1.0917 (atlas `store.reach-by-age-stood-through-four-laps`); a boundary whose acts are events counted in the source's own cycles and whose return is cut on whole cycles, and the level's own face with its join as a product of two parts, are not built (guesses G-Z1 to G-Z4) |
| A write is a join of strings: each a store that rings (a bank circle, a head's row at a tick, a play), read at a symbol through that symbol's chart and never through a free row of its own, joined in the exponent with grips that count identical strings once, and timed by a clock every string shares | [the record of November 30](../research/records/2026-11-30_A_STRING_IS_READ_THROUGH_ITS_SYMBOLS_CHART_STRINGS_JOIN_WHERE_IDENTICAL_ONES_COUNT_ONCE_A_SHARED_CLOCK_BOUNDS_THE_DRIFT_A_CHAIN_WALKS_AND_A_CHANGE_OF_TEMPO_SHIFTS_THE_BANK.md); atlas `receiver.string-read-through-symbol-chart`, `holarchy.join-counts-identical-strings-once`, `deposition.held-variance-three-fates`, `wave.tempo-shifts-geometric-bank`; Lean `Foundation/OneJoin` | **November 30:** the bank's columns of `W` are founded at zero and reach the symbols through each class's own rows (`Constitution::with_circle_bank`); on a synthetic voice a prime bank read through the level's chart and founded by one tension read wrote the period within 4% at three periods, while free rows fitted to rest coded the prompt 0.17 bits a sample better and lost it (that record §3, part A). The woven grips are founded at one (`field::heard::woven_joint`), so copies of one string join at a temperature of one over their count (part B: 3.5 bits); the second face joins as a mixture (`heard_mix`); the ensemble's reconciliation (#1311) is not built. Text has no clock its places share, so each place is found from the one before, a chain whose slips grow with the offset (part C). The free bank melted (B1) and the held one cannot follow a tempo, which on a geometric bank is a shift (part D). That record §4 ranks the changes |
| Growth is play: every part is played at its own store's spread and none is retired by an audit of its present answer; a joint wiggle reads the weave no part's own tension read sees; a balance is held by play; attention is the null of two receivers, calibrated by her own loud act and moved as a fovea that coincidence places and its own news releases | [the record of December 1](../research/records/2026-12-01_GROWTH_IS_PLAY_A_JOINT_WIGGLE_READS_THE_WEAVE_A_SHAKEN_GRIP_HOLDS_A_BALANCE_AND_ATTENTION_IS_TWO_RECEIVERS_CALIBRATED_BY_HER_OWN_ACT_AND_MOVED_AS_A_FOVEA.md); atlas `holarchy.growth-is-play`, `swing.joint-probe-reads-weave`, `motion.shaken-pivot-holds-inverted`, `receiver.stereo-null-calibrated-by-own-act`, `receiver.fovea-moved-by-coincidence-released-by-news` | **December 1:** the contact meets the near field whole and far sources by class, each weighed down by the octave of its distance (§3, the contact's `z_ij`): one fixed fovea at the present, with none that moves. At 06:09Z the lead reported (through the coordinator) every coherent facet founded at zero as a try with a play controller's grips every 600 sections, the stereo read built as a balance against the period before, and next: a part's act drawn from the spread between a lap's states, the movable fovea, the calibration by her own loud acts and the joint wiggle |
| A propagation closes where its loops close: two receivers that disagree meet at their precision-weighted place and keep a heat there that no round removes (confusion); a place that hears itself turns, and friction charged by the turn ends it in a choice; a dwell's rounds are its own, halted on its own contraction; the heat closes only by a deposit, and grokking is that deposit closing the squares | [the record of December 1](../research/records/2026-12-01_A_PROPAGATION_CLOSES_WHERE_ITS_LOOPS_CLOSE_CONFUSION_IS_A_HEAT_TWO_RECEIVERS_KEEP_FRICTION_CHARGED_BY_THE_TURN_ENDS_IT_IN_A_CHOICE_AND_GROKKING_IS_THE_DEPOSIT_THAT_CLOSES_THE_SQUARES.md); atlas `receiver.two-receivers-meet-keep-heat`, `swing.self-hearing-round-turns`, `release.dwell-halts-on-own-contraction`, `deposition.heat-cooled-by-deposit`, `holonomy.flat-table-fixed-by-axes`, `receipt.square-defect-reads-grokking` | **December 1:** every place takes the same four ticks and one draw (the lead's §6.8), so a place's rounds are the declaration's and a frustrated place is drawn in one shot at the stop band, where face and fovea disagree by one to four bits; the law and its refinements went to the lead at 20:57Z and after the reads, with the guess that a dwell in the writer alone leaves the free copies' stop at item 8 and its heat deposited to the habit in training moves it past item 13 |
| A why is a nested dwell that closes on sufficiency; a needless term is cut from the act's loop, never from her body; a move that serves every set of symbols is the identity on the symbols and only chooses the place, copy a translation of the source index and reverse its half-turn | [the record of December 1](../research/records/2026-12-01_THE_CHILDS_WHY_CLOSES_ON_SUFFICIENCY_A_NEEDLESS_TERM_IS_CUT_FROM_THE_ACTS_LOOP_AND_A_MOVE_THAT_SERVES_EVERY_SET_OF_SYMBOLS_ONLY_CHOOSES_THE_PLACE.md); atlas `release.why-descent-halts-on-sufficiency`, `receiver.needless-term-kept-in-a-loop`, `helical.move-is-identity-on-symbols`, `helical.reverse-is-a-half-turn-of-the-lag`, `receipt.rate-carrying-fovea-reads-reversal` | **December 1:** on November 30 the lead read 192 rows of copy and reverse on symbols her world never moved and none written as its move, her moves fixed on the span of the digits' rows; the fovea as the play record designed it holds a lag and no lag rate; the law went to the lead after 21:37Z with the guess that a fovea carrying a lag and a rate, located by coincidence, writes those rows as their moves in most rows |
| A square of moves closes up to its commutator: copy and reverse up to the screw by twice the lag; a tiling's carry is the curvature of the square its two axes make, of order gcd of the periods, removed only by the residues of coprime periods; the twiddle is the carry's phase | [the record of December 1, 23:17](../research/records/2026-12-01_A_SQUARE_CLOSES_UP_TO_A_GYRATION_A_CARRY_IS_THE_CURVATURE_OF_THE_SQUARE_TWO_TILE_AXES_MAKE_AND_ONLY_COPRIME_TILES_ARE_FLAT.md); atlas `helical.square-closes-up-to-the-screw`, `radix.carry-cocycle-flat-on-coprime-residues`, `radix.twiddle-is-the-carrys-phase`, `holarchy.launch-chart-carries` | **December 1:** the lead's square ruler compares content, so it reads the copy-reverse squares up to the gyration already, and the 9 of 48 that do not close are content defects, mostly substitutions by a neighbour symbol (the lead's read at 23:20; guess H, which put them at the stop, missed); 125 kernels in `kernels/field.cu` index in the division chart (`blockIdx.x * blockDim.x + threadIdx.x`) with 256-thread resident blocks, which costs a carry only where a lag is carried through a block-local store; the rotate-reverse square and the residue launch went to the lead after 23:17Z; **December 2:** the mirror arm (FWM) cut lowercase reversals' teacher-forced code by 13 to 15 bits a row, and its free writes stayed at 0 of 96, failing at the first item, where no evidence can place the fovea; a store over classes of places relative to her act's start went to the lead at 00:10Z (record §11) |
| A store's rate is its own uncertainty: a newborn store turns small news into a large step, so a store every set reaches is credited on the moved sets and carries to sets never moved, and a leak prices routes only in the long limit; two receivers meet at the precision-weighted place, each weighed by the code it pays, read from its own state and held from the comparison | [the record of December 2](../research/records/2026-12-02_A_NEWBORN_STORE_LEARNS_AT_ITS_OWN_UNCERTAINTY_SO_A_SHARED_ROUTE_IS_SELECTED_BY_ITS_GAIN_AND_A_LEAK_PRICES_ROUTES_ONLY_IN_THE_LONG_LIMIT.md); atlas `deposition.newborn-store-gain-credits-the-shared-route`, `receiver.meet-weighed-by-the-code-each-pays` | **December 2:** every store deposits at the line's fixed rate `2^-12`, so a bias moves at most 0.44 bits in an arm of 1,800 sections, and at a fixed rate a store's standing spread is `η/2` whatever it holds; the fovea joins her face under a budget whose gate is learned by the joined comparison (`HeardJoin::Fovea`), which the lead read shut on the moved sets (0.00 to 0.01) and at 0.09 at a lowercase reversal's first items, where the fovea holds 0.54; the `1/H` meet read with no training lifts lowercase reversals from 12.3 to 4.7 bits a row; G4 (the centres alone at their own gain) and the `1/(τH)` spread (G5, G6) went to the lead at 05:49Z and 05:57Z; read with no training on FWA, the series `p·f` took lowercase reversals to 2.82 and copies to 3.34 bits a row and cost close-capitals 5 bits, so the fovea's evidence sits behind a switch, the posterior that it applies against her face; a switch per kind fitted on the joint code kept every gain and turned the fovea off on close-capitals (whole panel 3.07 against 3.43 for the calibrated parallel meet), and the joint comparison credits that switch by agreement (06:20Z, G9 reads it on her read); a switch held over the act and read from the question alone (F26) stayed shut on the lowercase moves and lost the reversals' later items, and the switch run along the act by Bayes, each written place's evidence `log₂ f(x) − log₂ Σ p f` read into the later places' log-odds (`fovea … switched running`, built at 08:12Z with its card twin), reads the lowercase reversals at 4.7 bits a row against 20.9 on FWS's mean; at the field's own temperature `Σ_rows 2^(−c_row)` read 447.0 whole writes against the 447 written, so a whole write is read from its code before a build |

## 12. The modules

Every module of the three crates: its lines (`wc -l`, read on December 3) and the object or law its own first lines
name. [§3](#3-the-pipeline) places the law's modules in the forward. `python3 tools/engine_guide_check.py`, which gate 1 runs, holds
the first two tables to [`lib.rs`](../crates/engine/src/lib.rs)'s declarations and to the files under
`crates/engine/src/field/`, and [§7](#7-the-commands) to the words the binary dispatches: a module or a word enters with
its row in the change that adds it. Reason: on December 3 the binary dispatched 118 words and §7 listed 64, and this
guide named four of the thirteen files under `field/`.

Two modules are called `units`, and they hold different objects: [`units.rs`](../crates/engine/src/units.rs) is the
boundary codec's units, and [`field/units.rs`](../crates/engine/src/field/units.rs) is the level's founded units with
their rise store.

**The engine** (`crates/engine/src/`): the 26 modules [`lib.rs`](../crates/engine/src/lib.rs) declares (33 lines).

| Module | Lines | What it holds |
|---|---|---|
| [`adjoint.rs`](../crates/engine/src/adjoint.rs) | 1,958 | the return through the producing operands |
| [`carry.rs`](../crates/engine/src/carry.rs) | 650 | the strand: the pair, the carry circle, the junction and the triad; the circle bank's periods and chart |
| [`census.rs`](../crates/engine/src/census.rs) | 142 | the measured need of a declared width: a census read's counters |
| [`closed.rs`](../crates/engine/src/closed.rs) | 198 | the closed face, an attempt the card refuses |
| [`codec.rs`](../crates/engine/src/codec.rs) | 177 | the boundary chart: a passage's units read as the classes a region's sites carry, and back |
| [`constitution.rs`](../crates/engine/src/constitution.rs) | 746 | the constitution: the store and its loci, and the field's text |
| [`contact.rs`](../crates/engine/src/contact.rs) | 2,714 | the contact and the tick |
| [`coupling.rs`](../crates/engine/src/coupling.rs) | 476 | the receiver's coupling at temperature one |
| [`declaration.rs`](../crates/engine/src/declaration.rs) | 1,001 | the declared extents: the head line and the constitution's loci |
| [`deposit.rs`](../crates/engine/src/deposit.rs) | 625 | deposition, the only law that changes the constitution; the lap's mean |
| [`face.rs`](../crates/engine/src/face.rs) | 741 | a receiver's face and its code; the heard rows', the chart's and the fovea's joins into it |
| [`field.rs`](../crates/engine/src/field.rs) | 211 | the field: a problem is one relatively complete region; its first lines state the whole forward, and it re-exports the law's modules and declares those under `field/` |
| [`founding.rs`](../crates/engine/src/founding.rs) | 2,974 | founding a part at zero: growth that reads every face as before |
| [`learner.rs`](../crates/engine/src/learner.rs) | 2,331 | a section: read, return, deposit; the learner's text, the pass and its terrain |
| [`level.rs`](../crates/engine/src/level.rs) | 58 | a level on its news: landmarks of surprise |
| [`moment.rs`](../crates/engine/src/moment.rs) | 748 | the source moment and the opening |
| [`navigator.rs`](../crates/engine/src/navigator.rs) | 569 | rings, clocks and paces: the navigators' phase |
| [`passage.rs`](../crates/engine/src/passage.rs) | 626 | the passage's cut and a pass's place |
| [`ratio.rs`](../crates/engine/src/ratio.rs) | 369 | the Ratio: the undivided pair and its one release |
| [`realization.rs`](../crates/engine/src/realization.rs) | 281 | the port a realization implements |
| [`region.rs`](../crates/engine/src/region.rs) | 491 | a region: its support and its ports |
| [`release.rs`](../crates/engine/src/release.rs) | 1,027 | reading until agreement, and writing |
| [`ruler.rs`](../crates/engine/src/ruler.rs) | 1,482 | readings no law consumes |
| [`units.rs`](../crates/engine/src/units.rs) | 507 | the boundary codec's units: units founded by their code length, adjacent units merging when the whole code falls. Consumed by `codec.rs` and by athena's `exterior.rs` and `store.rs`. It is not the level's `field/units.rs`, below |
| [`width.rs`](../crates/engine/src/width.rs) | 136 | precision: the declared grains every term is released to |
| [`number/mod.rs`](../crates/engine/src/number/mod.rs) | 176 | the number of the theory, a class on a graph of places; with the nine files beside it (`accumulation`, `closing`, `inverse`, `register`, `release`, `shear`, `value`, `word`, `tests`) 2,332 lines. No path outside the directory names it, so nothing the engine runs consumes it; it stands for #1088, every width derived or read |

**The field's modules** (`crates/engine/src/field/`): every file, declared by `field.rs`.

| Module | Lines | What it holds |
|---|---|---|
| [`field/chart.rs`](../crates/engine/src/field/chart.rs) | 713 | the circle bank read through the symbols' chart; the facets and the balance |
| [`field/fovea.rs`](../crates/engine/src/field/fovea.rs) | 1,481 | the fovea: a second read at the place of most coincidence evidence, its kinds, weighing, meet and switch |
| [`field/heard.rs`](../crates/engine/src/field/heard.rs) | 188 | the heard rows in the lift, and the heard shares as a second face under one budget |
| [`field/moment.rs`](../crates/engine/src/field/moment.rs) | 887 | a site carries its helical moment |
| [`field/moment/tests.rs`](../crates/engine/src/field/moment/tests.rs) | 888 | the moment's tests |
| [`field/scale.rs`](../crates/engine/src/field/scale.rs) | 1,972 | the level above: its restriction, ticks and prolongation, and every word of its line |
| [`field/symbol_word.rs`](../crates/engine/src/field/symbol_word.rs) | 352 | the symbol's word at first order: rows on coprime rings, the fold and the unfold |
| [`field/tests.rs`](../crates/engine/src/field/tests.rs) | 9,976 | the field's host tests (`mod tests` of `field.rs`) |
| [`field/unit_bank.rs`](../crates/engine/src/field/unit_bank.rs) | 1,348 | the unit bank: circles charged by the level's closed units through a gate, read into her face at the weight each place asks with |
| [`field/unit_count.rs`](../crates/engine/src/field/unit_count.rs) | 303 | the face counts the units met in the passage |
| [`field/unit_face.rs`](../crates/engine/src/field/unit_face.rs) | 609 | the level's face over the next unit |
| [`field/walkers.rs`](../crates/engine/src/field/walkers.rs) | 1,593 | the walkers: the reader as one walk, its moves, entries, Bayes's rule at the written symbol, its founding and its return |
| [`field/ring.rs`](../crates/engine/src/field/ring.rs) | 983 | the ring: a figure's density over each ring coprime to the radix, its located kernels, stride, addresses, operators and tables, the stores, the join at every compared place, its founding and its return |
| [`field/unit_join.rs`](../crates/engine/src/field/unit_join.rs) | 357 | the level joins her face by its news, under a located exponent |
| [`field/units.rs`](../crates/engine/src/field/units.rs) | 624 | the level's founded units and the rise store that cuts them. Consumed by `field/scale.rs`, the four `field/unit_*` modules, `constitution.rs` and `contact.rs`. It is not the codec's `units.rs`, above |

**The commands** (`crates/athena/src/`).

| Module | Lines | What it holds |
|---|---|---|
| [`main.rs`](../crates/athena/src/main.rs) | 606 | the binary: the dispatch of [§7](#7-the-commands)'s words |
| [`lib.rs`](../crates/athena/src/lib.rs) | 12 | the crate's modules |
| [`store.rs`](../crates/athena/src/store.rs) | 5,878 | `train-store`, the store's trainer, with the store line's writer, state tools, panels' writers and readings |
| [`world.rs`](../crates/athena/src/world.rs) | 1,816 | the arithmetic world, a receiver at the boundary that answers the field's own act; the cross, unfolded, worked and rules worlds' records |
| [`sentences.rs`](../crates/athena/src/sentences.rs) | 294 | the sentence world |
| [`code.rs`](../crates/athena/src/code.rs) | 139 | the code world |
| [`parity.rs`](../crates/athena/src/parity.rs) | 220 | `parity-store`: the card's realization held against the host's |
| [`exterior.rs`](../crates/athena/src/exterior.rs) | 132 | the exterior the commands share: a pinned read, a write that never overwrites, the printed readings |
| [`ruler/mod.rs`](../crates/athena/src/ruler/mod.rs) | 5 | the live readings, one file each |
| [`ruler/cavity.rs`](../crates/athena/src/ruler/cavity.rs) | 506 | `read-cavity`, the store line's live reading |
| [`ruler/loudness.rs`](../crates/athena/src/ruler/loudness.rs) | 186 | `read-loudness`, loudness beside surprise; `read-switch-passage` |
| [`ruler/tension.rs`](../crates/athena/src/ruler/tension.rs) | 5,060 | `read-tension`, the tension at the strand's return, with the trials (`try-passes`), a ruler's writer (`write-next`), the covector readings, and the chart's, the facets' and the fovea's foundings and readings |

**The card realization** (`crates/engine-cuda/src/`). Its kernels stand in `kernels/field.cu` (10,491 lines) with
`kernels/field_cavity.cuh` (453) and `kernels/field_moment.cuh` (353), compiled by `build.rs` (230).

| Module | Lines | What it holds |
|---|---|---|
| [`lib.rs`](../crates/engine-cuda/src/lib.rs) | 13 | the crate's modules |
| [`cuda.rs`](../crates/engine-cuda/src/cuda.rs) | 837 | the safe typed layer over `ffi` |
| [`ffi.rs`](../crates/engine-cuda/src/ffi.rs) | 87 | the bindings to the driver library |
| [`hnn/mod.rs`](../crates/engine-cuda/src/hnn/mod.rs) | 19 | the card and the field's resident realization: its modules |
| [`hnn/card.rs`](../crates/engine-cuda/src/hnn/card.rs) | 379 | the card: one context owning its stream and buffers, and its census |
| [`hnn/resident.rs`](../crates/engine-cuda/src/hnn/resident.rs) | 3,554 | the resident realization: a batch's state on the card and the schedule of its phases |
| [`hnn/clock.rs`](../crates/engine-cuda/src/hnn/clock.rs) | 318 | rings, clocks and paces, on the card |
| [`hnn/moment.rs`](../crates/engine-cuda/src/hnn/moment.rs) | 457 | the source moment and the opening's cavity, on the card |
| [`hnn/contact.rs`](../crates/engine-cuda/src/hnn/contact.rs) | 531 | the chart, the contact and the tick, on the card |
| [`hnn/carry.rs`](../crates/engine-cuda/src/hnn/carry.rs) | 28 | the strand's triads, on the card |
| [`hnn/level.rs`](../crates/engine-cuda/src/hnn/level.rs) | 871 | a level on its news, on the card; the level's face, join and unit bank on the host beside it |
| [`hnn/adjoint.rs`](../crates/engine-cuda/src/hnn/adjoint.rs) | 1,057 | the comparison's covector and the return through the producing operands, on the card |
| [`hnn/profile.rs`](../crates/engine-cuda/src/hnn/profile.rs) | 467 | the card's readings of itself: times, launches and yardsticks |
| [`hnn/field.rs`](../crates/engine-cuda/src/hnn/field.rs) | 2,269 | the module that re-exports the realization, with the card suite's tests |
