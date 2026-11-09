# A turned band is a resonator at its port, so the tick field keeps its amount and closes its energy

Status (2026-11-09): built and measured on the host and the card; the acceptance lap is launched by the coordinator. Refs #73,
#406.

**Occasion.** Today's audit ([the energy line's writes](2026-11-09_THE_ENERGY_LINE_WRITES_STAY_UNORDERED_THROUGH_259_AND_THE_WORK_STOPS_TO_AUDIT_ITSELF.md))
moved the next attempt onto the November 6 face field (hnn-field-v14), whose writes carried +2.0 nats of letter order where the
energy field's carried −0.04. Theory read that field's ticks as accumulation alone, `x ← x + O y + b_o`: nothing held a kept
amount, nothing balanced its power. Its statement (November 9, 18:05) joins the field to the ring's parametron (campaign 2,
`hnn::ring`, Lean `HNN/Ring`), which already exists, proved, on the card.

## 1. The law as built

[definition; theory, November 9 18:05; agent-inferred where marked] The owner is
`crates/holonics/src/hnn/tower/field/resonator.rs`; its module doc states every equation. At each site, each turned band (a turned
head's `n` complex modes, realified: the real part the in-phase side, the imaginary the quadrature):

```text
pump       K_t = K − 2p R(0) = diag(K − 2p, K + 2p)        a standing pump on the shells' in-phase axis a = 1
solve      M ω = 2C w + β − K_t u,   M = 2C + 1 + D + K_t/2   β = y, the current at the band's port; h = Y = 1
state      u′ = u + ω,   w′ = 2ω − w                          ω on 2^(−16), carried with its remainder (ties upward)
emission   s′ = β − 2ω
face       x = x⁰ + O s′ + b_o, then the strand pair contact   the standing part with the emissions, never accumulated
balance    E′ − E = pump + port − dissipation + chart,  port = ⟨ω, β⟩ − |ω|² = ¼(|β|² − |s′|²),  dissipation = ⟨ω, Dω⟩,
           pump = 0,  |chart| = |⟨ω, Mω − r⟩| ≤ ‖ω‖₁ ‖M‖∞ 2^(−16)        on 2^(−57), checked every tick, refused otherwise
return     z̄ = ū′ + 2w̄′ − 2s̄′,  r̄ = z̄/M,  β̄ = s̄′ + r̄,  ū = ū′ − K_t r̄,  w̄ = −w̄′ + 2C r̄
           δC = ⟨r̄, 2(w − ω)⟩,  δK = −⟨r̄, u + ω/2⟩,  δD = −⟨r̄, ω⟩,  δp = ⟨r̄, R(2u + ω)⟩
```

- The bands open at rest at every region's first tick; the opening `x⁰` is read by every tick, so its covector is summed over
  the ticks, and a tick's input face is read only through its chart.
- C, K, D and p are four families a turned band and mode (`res_c`, `res_k`, `res_d`, `res_p`, on `2^(−24)`), after every
  family a state before the join carried, learned through the one deposit by the return above. Their certificate is ring.rs's
  signed form, `C, D, p ≥ 0` and `2C + D + K/2 − p ≥ 0`; a deposit's step that would leave it is held on that mode (a
  negative capacity, dissipation or pump carried halfway to zero, ring.rs's midpoint).
- [agent-inferred] **Still heads pass their current through** (`s′ = β`): theory's law names turned bands, and a still mode
  has no turn (its ring has no period); a still band is then a lossless wire of the interconnection, holding no amount and
  doing no work at its port. It stops accumulating with the rest of the face.
- [agent-inferred] The founding (and the opening of a state written before v16): `C = ½`, `K = 2`, `D = p = 0`. Lossless and
  unpumped; the closed tick is the quarter turn (the Cayley multiplier `(2 + 2i)/(2 − 2i) = i`, the rational turn of finite
  order), and the storage's admittance `2C` is the port's `1/Y`.
- The head line is `hnn-field-v16`. A v13–v15 non-energy state loads with its resonators at the founding, its moments,
  remainders and lengths opened for them (`Field::from_lines_opened`, `FieldLearner::from_text`), every learned family as saved.
- `train-field` prints `FIELD_BALANCE` per band at lap −1 and after each lap, on the held regions (`Field::balance`,
  `FieldRealization::read_balance`, the card's own).

## 2. What was read

[measurement] Host (`cargo test -p holonics --lib hnn::tower::field`, 125 passed):

- `a_band_s_tick_is_ring_s_executed_tick_bit_for_bit`: 8 bands of three modes, four ticks from rest each, against
  `ResonatorOperands::step` (exact solve, lattice `2^(−16)`): the rate, its remainder, the state, the emission, both stored
  amounts, the port's and dissipation's work, the chart term and its bound equal as exact rationals; the split zero.
- `a_closed_lossless_unpumped_tick_conserves_its_storage_bit_for_bit_with_ring`: at the founding's mode, closed, the stored
  amount equals ring.rs's `ResonatorMaterial::energy` before and after; a rate on the grain keeps it exactly, any other
  changes it by its chart term alone, within the bound.
- `each_band_closes_its_ticks_within_its_bound_on_a_small_field_and_a_line_shaped_one`: every band closes on the small field
  and on a 40-site, four-head, four-tick field.
- `a_band_s_return_matches_its_central_differences` (64 sides) and `covector_matches_the_codes_difference` over every family:
  4,316 probes read, none on a seam. The four resonator families are read by a slope fitted to 17 reads, as the temperatures'
  are: a band's material moves that band at every site at once, so one difference sums every site's rate carry (at `2^(−9)`
  one read stood 30% off its slope; at `2^(−5)` the reads converge on it).
- `a_state_before_the_join_opens_its_resonators_at_their_founding`.

[measurement] Card (`field_pass parity complete-language parity-field`, exact62's sampled read at K = 4: GSM8K, D 32, H 4,
n 8, still 2, f 32, paces drawn, three training sections, eight withheld problems, one write of eight sweeps; RTX 4080 SUPER
under `.local/gpu.lock`, host 8 threads; projection 600 s, deadline 900 s, wall 632.5 s, peak resident set 4.0 GiB):
`reads_unequal=0 faces_unequal=0 covector_unequal=0 releases_unequal=0`, the resonators' covectors among the entries; every
section's learner text, near field, rows, shares and currents equal. One reading differed: section 1's blank clocks
(`clocks_equal=false`, the first region's last four sites), while that region's faces and covector were equal in the
section's own read and sections 2–4 read every clock equal. The base binary before the join (0bc1e9310's code, the same read
at K = 4 with one section) reads the same `clocks_equal=false` at section 1 with every face, covector and write equal: the
blank clocks' reading differs between host and card at K = 4 before the join, and the join leaves it as it was (owed to the
clocks' reading, not to the bands). Receipts: `parity.sh`, `parity.out`, `parity_base.sh`, `parity_base.out` in
`*_receipts/`, beside the acceptance lap's `launch.sh`.

## 3. Where the build departs from theory's statement

- Still heads pass their current through; they are no resonators (§1).
- `h = Y = 1` are declared units, and `C`, `K`, `D`, `p` are new families founded at declared values, not read from the
  field's existing families; the band's frequency is `√(K/C)` through them, not a parameter of its own.
- The pump stands on the shells' axis, so it does no work: the pump term is zero at every tick.
- The emission returns through the existing `O` and `b_o` onto the site's standing part; the readout reads that face, not the
  emission itself. The strand pair contact adds onto each tick's face as before (it no longer accumulates either).
- A deposit's step outside the certificate is held on its mode, not refused as a whole (ring.rs refuses the candidate).
- The balance is printed on the held regions at each lap's end (every read's ticks are checked, but only that read's sums are
  printed), and the bands' state opens at rest in every read: the stored amount does not carry across reads.

## 4. The writer as one passage, and the walk's heat (theory, November 9 19:02 and 19:05)

[definition; theory, November 9 19:02] Theory's scope correction: the measured drain lives between reads (each refine read
reopens a place, reads the region afresh from its contents and redraws it at T = 1), so a join confined to one read's K ticks
never reaches the walk. Built so far, of its three parts:

- **(b1) The bands carry across the writer's reads** (`Field::sample_runs_carried`, the `carried-field` command; `BandState`,
  `Field::faces_carried`, `FieldRealization::read_faces_carried`, the card's own): every read of the release, the sweeps' and
  the refine passes', opens each problem's turned bands where its last read left them instead of at rest, so a changed letter
  enters through the currents at the bands' ports and the question drives there at every read. The draws are the release's
  own. The release as it was (`length-field`) stands beside it: the two are separate writers, not a switch.
- (b2) still modes as the `ω = 0` resonator charged by class counts, and (b3) a letter changed at its band's transition, are
  not built: theory's law for the charge and for the transition was asked for (19:15) and has not arrived.

[measurement; theory, November 9 19:05] **The walk's Landauer heat** (`PassDrive::heat`, both writers): at each redraw of a
place, `log f(new | rest) − log f(old | rest)` read on that read's own whole face at the place, on the codes' `2^(−20)` bits;
`FIELD_HEAT` prints each refine pass's sum over the problems (in nats) with its changed places, `FIELD_HEAT_TOTAL` each
problem's running total, and `PASSES.tsv` gains a heat column. A reading only.
