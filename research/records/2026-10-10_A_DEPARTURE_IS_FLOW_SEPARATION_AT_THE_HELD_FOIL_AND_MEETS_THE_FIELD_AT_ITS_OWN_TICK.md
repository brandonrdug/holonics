# A departure is flow separation at the held foil, and meets the field at its own tick

**Date:** October 10, 2026. **Issues:** #73, #386, #148. **Grade:** lens record and design. The
acceptance is fixed before code. Nothing here is built. Follows
[the shift record](2026-10-10_THE_RETAINED_FIELD_MEETS_A_SHIFT_IN_ITS_SOURCE.md) §8–§9.

## 1. The correction (Brandon, October 10, relayed)

The shift record's frozen-key arm (§8) carried the five `W3` departures to the decoder as a residual.
They never reached the field. Brandon:
- "It skips learning from failures? That's stupid."
- On the foil: holding the mapping fixed means that the motion is in free fall relative to the foil,
  read literally as an airfoil or hydrofoil, and "the learning is pivoting off of that field".

Both corrections hold.
- **The omission.** `encode_cells` passes only the in-dictionary ordinals to the run. At a departure tick
  the field does not refine, release, compare, deposit or ingest. The decoder still steps the physical ring
  on every original tick (`decode_with_residual`). So the departure is reconstructed exactly but never
  learned.
- **A second confound.** Deleting the tick makes the departure's two neighbours adjacent in the moment, so
  the native pair contacts and the source's phase and age differ from the passage that actually arrived.
- **A rekey does not repair this.** It can locate a familiar navigator configuration, but it cannot learn
  an encounter the field never met.

## 2. The foil, literally

- **The held body.** The held reference is the foil: the located `[7, 2]` chart and the reference `B = E₀`.
  The provisional-founding record (October 9, §7.6) holds `B` fixed for this reason:
  - `pair_slip` reads `E − B`;
  - `closed_pairs` reads where `E` differs from `B`;
  - resetting `B` to the learned `E` would erase the learned contact readings.
  A held foil is not a frozen response. The constitution moves under reached covectors relative to the
  foil.
- **Attached flow.** An arrival inside the located chart follows the foil's surface. Relative to the foil
  it is in free fall: the shear `u` of a move's coordinates
  ([the notation record](2026-10-09_A_SONG_IS_HOLONS_PER_EPOCH_JOINED_INTO_A_HOLARCHY_OF_ITS_AEONS.md)
  §5, D4), which is inertia alone and does no work against the foil.
- **Separation.** A departure is where the flow leaves the surface and exerts force on the foil. The
  comparison reached there is the pivot the learning turns on. It is a grip with power, a turn or a
  boost. Holding the foil is what makes the departure a measured force rather than noise.

## 3. What the encounter supplies

- **The departure is read exactly in the machine's own complete chart.**
  - Every tick lands in one of the section's four landing classes (`dynamic_section::quadrant`, `land`).
  - The advance is the difference between landings, with its winding.
  - The near-return defect code already carries the departure exactly (its `γ(gap)` and 3 advance bits).
  - The located `[7, 2]` chart covers only the advances the prefix exhibited, a sub-alphabet of that
    complete chart. "Out of chart" means outside that sub-chart, not outside the encounter.
- **The observation, pulled back.**
  - Pulled back to the located chart, the arrival meets no class: the actual observation is `q = 0` on
    every located class.
  - `Encoded::through` refuses the arrival as `EncodingError::Unencoded`. That refusal is correct and
    stays: no false class is coerced.

## 4. The consequence the existing comparison law already fixes

- **The covector.** At `q = 0` on every located class, `ReceivingFaceRatio::covector` (`hnn/ratio.rs`)
  gives a magnitude of `p̃_c` and a phase of `0` on each class.
  - This is exactly the cross-entropy gradient, with respect to the located logits, of an arrival on a
    cell outside the extent whose produced mass tends to zero.
  - Its descent lowers each class in proportion to its released mass: the most confident prediction
    pays most.
- **Two blocks.** Together these are the missing join:
  - (a) the comparison's extent check refuses the pairing (`Unadmitted`: "complete class extent");
  - (b) the code length `−log p(outside)` is unbounded, because the HNN's released face reserves no mass
    outside the located chart (`hnn/receiving.rs`: "nothing is reserved").
- **The existing owner of uncovered mass** is the receiver population's reserve
  (`receiver/population/evolution.rs`: `Σ_f m_f = M`, with `1 − M` reserved; birth from reserved mass
  `2^(−ℓ_g)`, `receiver/population/birth.rs`).

## 5. The join (design; agent-inferred)

**Join 1, the reserve cell.** The receiving face gets one more cell, the located chart's complement inside
the section chart.
- It carries a reserve mass, under a law ported from the population's reserve.
- It carries the arrival's exact section reading (advance, landing, winding) as its plural fibre.
- It is not a false class. Its members are every section reading the located chart does not carry, and
  the fibre keeps which one arrived.

With the reserve cell, a departure:
- **ticks the moment at its own station.** Adjacency and the source's phase and age are those of the
  actual passage. The departure is an arrival with a cell, not an erasure, so the erasure law
  (`SourceMoment::station_section`, `DamagedSection`) is not needed here;
- **compares** at a finite code length `−log₂` of the reserve share, with `ReceivingFaceRatio`'s arithmetic
  and the acoustic boundary as its producing owner (below);
- **deposits** through the ordinary certified path, with `B = E₀` held;
- **keeps its exact reading in the fibre.** The `γ(gap) + 3` residual becomes the fibre's index rather than
  a side channel.

**Representation (follow-on, not join 1).**
- The reserve cell supplies a binary alphabet, located against reserve, on which `SectionFounding` decides
  a direction: `λ_r = q_(y′)(ρ_reserve − ρ_located)`.
- It is triggered by the population's own section rule: the code paid since the previous section passes
  `ℓ_g`.
- The live continuation transport stays its own join and is not part of this step:
  `E′π = PE`, `G′P = PG`, clock compatibility, `D′E′ = ρ`.

**Navigation (after join 1).**
- A crib containing a departure becomes encodable, so `locate_closing` at the aeon boundary after the
  shift reads the key over the ticks that actually arrived.
- The bridge read of the shift record §7 is meaningful only after join 1.

**Scope of the reused comparison.** `ReceivingFaceRatio` is reused as the arithmetic owner of the
comparison. Its doc comment assigns the chart, source, clock and encounter provenance to the producing
interaction owner.
- Its implemented consumer does not admit the tone's chart. `BoundJointWorld::new`
  (`hnn/physical/action/world.rs`) requires a cell-free identity decoder, no located chart, no Preimage
  Fibre, equal clock steps and a fixed receiving-map rate. `Word::admit_source_boundary` requires a
  nonloaded native source storage port.
- The acoustic reception owner already exists: `MatchedWave` and `WavePort` (`hnn/wave.rs`).
  - `MatchedWave` carries the exact calibrated pressure, `Y` and `h`.
  - `WavePort` keeps the loaded ring's `(u, w)`, its remainder and its clock, and books the actual reflected
    wave power at every tick.
  - The recording is a nonparticipating matched source, not a World changed by its return. The module header
    places the port outside any Word and says it is not yet joined to a resident (owed).
  - `BoundJointWorld` does not replace it, and `SectionReader` reads the actual ring's signed chord, lift and
    crossing. No predicted symbol answers are authored.
- **The missing join is concrete.** The persistent loaded ring and current, the actual acoustic face and the
  producing native Word on a common clock are joined to the native receiving-return law
  (`Word::return_observed_receiving`, `ReceivingFaceRatio`), with the same producer, clock and publication
  checks. Obstructed chart evidence is kept as a typed fibre: never discarded, and never labelled as an old
  class.
- **An out-of-dictionary arrival is not by itself a new observable dimension.** The comparison is returned
  first. The founding law runs only when its reached form separates the old quotient, and its closure assumes
  known admitted transports: it does not locate an unknown physical transport.
- `word/variation/rebase.rs` transports a full contact first variation through material publication. It
  is a parameter and material rechart of fixed coordinate shape, not the support extension of the
  representation follow-on. `Resident::admit_receiving_chart` keeps the same complete producing chart.

**Owner candidates.**
- `hnn/ratio.rs`: the extent of `Face` and `Faces` with the reserve cell.
- `hnn/encoding.rs`: the located chart's complement as a founded plural cell. `through` then refuses only
  an arrival outside the section chart.
- `hnn/wave.rs`: `WavePort` joined to the resident and the producing Word on a common clock, as the
  producing interaction owner of the comparison (the owed join of its header).
- The reserve law, beside `receiver/population/evolution.rs`.

The owners are agreed with Codex before any source change.

## 6. Acceptance (fixed before code)

On the shift passage of the shift record (tick 360, 3 samples), with the same `W1` chart and key:
- **A1, exactness.** Every sample of `W1 … W6` decodes exactly.
- **A2, the clock.** The moment ingests one tick per section crossing (120 per window), and a departure's
  neighbours meet it at its station.
- **A3, the comparison.** At each departure the comparison is admitted. Its magnitude covector on the
  located classes equals the released `p̃` exactly, and its reserve component is `p̃_reserve − 1`. Both are
  read from the staged comparison.
- **A4, the deposit.** Each departure's deposit is either certified or refused with a typed error, and
  both are counted. Nothing is unwrapped.
- **A5, the reading, not asserted.** Each window's class code (now including the reserve cell) and its
  fibre bits, reported as a series against the skip arm's §9 series: `W3` 61 + 39, `W4` 22, `W5` 17,
  `W6` 12. No recovery is claimed from A5.

## 7. Recorded failures checked

- **An authored routine standing in for learning.** The reserve cell names no class for the departure; the
  field's own comparison and deposition move the constitution.
- **A located cause carried unrepaired into a new consumer.** The deleted tick is repaired at its owner,
  the clock, before the bridge read consumes it.
- **Seen material graded as unseen, and bits read as progress.** A5 is a reading with its series. It is
  not claimed as recovery or superiority (shift record §5).
- **Thinking in the programming language.** The join is stated as a chart's complement, a fibre and a
  reached covector, not as an array or a filter.
