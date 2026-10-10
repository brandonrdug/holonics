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
- **Attached flow (hypothesis).** An arrival inside the located chart follows the foil's surface. Relative
  to the foil it is in free fall: the shear `u` of a move's coordinates
  ([the notation record](2026-10-09_A_SONG_IS_HOLONS_PER_EPOCH_JOINED_INTO_A_HOLARCHY_OF_ITS_AEONS.md)
  §5, D4), inertia alone, doing no work against the foil.
- **Separation (hypothesis).** A departure is where the flow leaves the surface and exerts force on the
  foil. The comparison reached there is the pivot the learning turns on: a grip with power, a turn or a
  boost.
- **What substantiates both.** Membership of an alphabet does not decide work. The actual port power does.
  `WavePort` already books the reflected vector power at every tick, so the reading is "no work at
  attached ticks, power at departures" against that booking (A6). Holding the foil is what makes the
  departure a measured force rather than noise.
- **The singular pair states the relative frame exactly.** The log-ratio clock of a pair of sites advances
  at `ż/W − ż₁/(z − z₁) + ż₂/(z − z₂)` (`Physics/Fluid/Singularity.logRatio_moving_sites`, on the
  notation-lens branch).
  - Held sites leave `ż/W`, the held-site navigator clock. Along an orbit of the pair's navigator it reads
    `λ` (`logRatio_is_clock`).
  - Held sites can still boost, turn or spiral (`pair_kind_boost`, `pair_kind_rotation`,
    `pair_kind_loxodromic`). Vanishing site velocities make the passage neither a shear nor powerless.
  - A moving foil changes the clock only through its sites' velocities.
  - Whether an attached tick does no work is A6's reading, not a consequence of this theorem. Brandon (October 10, relayed): "the singularities in general
  bend everything else around them".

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

- **The covector, algebraically.** At `q = 0` on every located class, the formula of
  `ReceivingFaceRatio::covector` (`hnn/ratio.rs`) gives a magnitude of `p̃_c` and a phase of `0` on each
  class.
  - This is exactly the cross-entropy gradient, with respect to the located logits, of an arrival on a
    cell outside the extent whose produced mass tends to zero.
  - Its descent lowers each class in proportion to its released mass: the most confident prediction pays
    most.
- **The target is not constructible as an observed face.** `Face::of_read` and `odometer_masses` encode
  strictly positive exponential and odometer weights, so an observed `Face` cannot carry
  `q_located = 0, q_reserve = 1`. No finite logits are manufactured whose soft face would be one-hot.
  - The existing carrier of a categorical target is `HolonRatio` (its covector at a one-hot target).
  - The observed receiving carrier of a departure is therefore a categorical target on the reserve class of
    an enlarged declared extent. Its exact section reading travels in the fibre, and its phase comparison
    travels in the receipt.
- **Two blocks.** Together these are the missing join:
  - (a) the produced face's extent has no reserve cell, so the comparison has no class to target;
  - (b) the code length `−log p(outside)` is unbounded, because the class-support head's released face
    carries no mass outside the located chart. The line "nothing is reserved" in `hnn/receiving.rs`
    describes the tree and combined family prior (two descriptions of one bit), a different partition from
    the class-support head. The two stay distinct.
- **The existing owner of uncovered mass** is the receiver population's Kraft reserve
  (`receiver/population/evolution.rs`: `Σ_f m_f = M`, with `1 − M` reserved; birth from reserved mass
  `2^(−ℓ_g)`, `receiver/population/birth.rs`). It is reused only with declared descriptions, a total `M`,
  a positive `1 − M` and the consuming chart equation. It does not select an uncharged reserve for every
  located alphabet by itself.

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
- **compares** at a finite code length `−log₂` of the reserve share. The target is categorical, the
  reserve class through `HolonRatio`, and the acoustic boundary is the producing owner (below);
- **deposits** through the ordinary certified path, with `B = E₀` held;
- **keeps its exact reading in the fibre.** The `γ(gap) + 3` residual becomes the fibre's index rather than
  a side channel.

**§5a. The owner's cell count overturns join 1's order (read at the source, October 10).**
- **The frame is full.**
  - `W1`'s dictionary is `[1, −2]`: two classes.
  - The `[7, 2]` helix's receiving ring has `CarryHelix::cells = 2` cells, the last period.
  - `TransportLocation::locate` refuses more classes than cells ("the classes are injective labels of the
    receiving cells").
  - So both cells are labelled, and the produced face's extent is exactly the two located classes. No
    cell is left for a reserve class.
- **A departure has no located advance.** The located transport steps the address by `A(u) ∈ ℤ/D`
  (`D = 14` here) per class. A departure class's first step would branch its advance over `ℤ/14`
  (`compression/keys/transport.rs`, "a class's first step branches its advance"). The moment's address
  after a departure is then a plural fibre of lifts until later loop closures prune it. A2's clock cannot
  step without that fibre.
- **The order is therefore reversed.** Join 1 (the reserve as a cell) is not separable from the chart
  extension. The live continuation transport (`E′π = PE`, `G′P = PG`, clock compatibility, `D′E′ = ρ`),
  previously the follow-on, is the prerequisite for any departure comparison in the field.
- **The revised loop** (agent-decided; A1–A6 kept and re-attached):
  - **C1a, the port.** The shift fixture drives a continuing `WavePort`, and `SectionReader` reads every
    received tick from the port's own state, including ticks whose crossing is zero. A6, the booked reflected power at attached ticks and at departures,
    and A1, exact reconstruction, are read on the actual ring. The field is unchanged.
  - **C1b, the location continued over the departures** (navigation learning from failure, in its
    existing owner).
    - `TransportLocation` runs over the prefix and the following windows with the departures as their own
      classes, on helices with enough receiving cells.
    - It reads the survivors at every emission (exact counts, the existing `curve`), whether later loop
      closures locate each departure's advance, and whether the post-shift key re-locates.
    - A run's time is projected before launch from a measured development read.
  - **C1c, the constitution.** The live continuation transport carries the retained field from `[7, 2]`
    into the extended chart's founded classes, with its consumer equations checked. Departures are then
    cells, and the ordinary categorical compare and certified deposit (A2–A4) apply. C1c is the join that
    lets the field itself learn from the failure, and it is built after C1a and C1b supply its read set.

**§5b. Integration conditions for C1c** (the acoustic reviewer, October 10, adopted).
- **The consumer receipt covers the whole retained object.** Not only an enlarged location chart, but the
  old material, the moment, lift and winding, the active address, the clocks, the receiving chart, the
  constitutive remainders and the admitted future.
  - `E′π = PE` and `G′P = PG` cover the moment's square.
  - Also kept and checked: the source injection, `D′E′ = ρ`, the actual per-occurrence advance and carry,
    the learned receiving and contact maps, and the founding reference on the transported old subspace.
  - A fresh `founding_prior` of the new field is not `PB`: rebuilding `E₀` would erase or reinterpret the
    foil's `E − B` reading.
  - Where the square cannot hold for a candidate extension, the obstruction is reported, never a rebuilt
    resident presented as continuation. Finer state that the old quotient lacks cannot be reconstructed by
    rereading earlier samples.
- **A plural or empty fibre is a measurement, not a class.** `PassageChart::located` rejects a plural
  fibre. No representative is chosen and no incomplete survivor is discarded. Native admission is
  suspended, typed, until a certified common quotient exists, while the exact `WavePort` keeps advancing.
- **A3's target phases are consumed, not just receipted.** They come from the admitted class, its fibre and
  the common-clock chart. `ratio::target_phases` advances only an `Encoded` passage's native transport, so
  that equation is part of C1c.
- **An unlabelled cell is not a reserve.** An `Option::None` label is unencoded: `Encoded::through` excludes
  it, and `check_step` refuses its missing transport.
- **The reserve needs its own transport.** A reserve class needs a lawful occurrence transport (an advance)
  from its actual fibre, with `D E = ρ` and `E T = U E` checked.
  - Departures grouped in one class need not share an advance.
  - A fibre kept only for the decoder fixes neither the moment's phases nor the pair placement.
  - No arbitrary common digit is given, and nothing falls back to the selective step while claiming the old
    square.
  - Physical station adjacency is kept, and the actual consumer from class and fibre to step is traced.
- **The reserve-bearing chart is founded at `W1`.** The class-count, injection and capacity guards for the
  enlarged extent are checked before mount. Retained material is not silently resized at `W3`.
- **The reserve's mass is a trainable part of the head.**
  - The population's unused Kraft mass is not an emitted unseen-class probability: `Population::face`
    normalizes over the active charged families.
  - A fixed-share wrapper `P(i) = M p_A(i)`, `P(res) = 1 − M` gives `−log P(res)` a zero gradient in the
    old logits, contrary to A3.
  - A3's `p̃ − e_res` is therefore lawful only for a trainable full head whose reserve takes part in that
    head's normalization, with the reserve's prior charged at founding. **This is the declared choice.**
  - The same law serves the class code and the native comparison. Family reserve and class-support reserve
    are never both charged, and the decoder's fallback shares equal the encoder's.

**Representation (after C1c).**
- The reserve cell supplies a binary alphabet, located against reserve, on which `SectionFounding` decides
  a direction: `λ_r = q_(y′)(ρ_reserve − ρ_located)`.
- It is triggered by the population's own section rule: the code paid since the previous section passes
  `ℓ_g`.
- It presupposes C1c's live continuation transport (§5a, which governs this record's order).

**Navigation (after C1c).**
- A crib containing a departure becomes encodable, so `locate_closing` at the aeon boundary after the
  shift reads the key over the ticks that actually arrived.
- The bridge read of the shift record §7 is meaningful only after join 1.

**Scope of the reused comparisons: two target forms, one producing receipt.** The source contract keeps
both target forms explicit.
- **Categorical, `HolonRatio`.** This form serves every tick of this step: a located class at an attached
  arrival, and the reserve class at a departure (§4: an observed face cannot carry a one-hot target).
- **Soft, `ReceivingFaceRatio`.** This form compares an actually received face where one is admitted. It
  needs the acoustic receipt transported into native log-amplitude and lifted-phase coordinates with their
  units; the raw ring quadrature is not such a chart. That transport is owed, and this step uses no soft
  target.
- **The producing acoustic receipt** (below) supplies the chart, source, clock and encounter provenance of
  both forms. Both arithmetic owners assign that provenance to the producing interaction owner.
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
  (`Word::return_observed_receiving`), with the same producer, clock and publication checks, and with the
  categorical and soft target forms named above. Obstructed chart evidence is kept as a typed fibre: never discarded, and never labelled as an old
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
- **A2, the clock.** The moment ingests one occurrence per received port tick (120 per window), including
  ticks whose section crossing is zero, and a departure's neighbours meet it at its station.
  - `dynamic_section::advance` emits one symbol for every admitted tick. `SectionSymbol.crossing` is the
    signed whole-winding change and can be zero.
  - `Field::step_occurrence` applies the located digits and carry, so one ingested occurrence is not one
    unit of every navigator clock. The transport from the physical station to each native clock stays
    explicit.
- **A3, the comparison** (conditional on the actual-face transport and the categorical reserve target).
  At each departure the comparison is admitted. In the enlarged declared extent, its magnitude covector
  equals the produced masses `p̃` on the located classes and `p̃_reserve − 1` on the reserve. Both are read
  from the staged comparison. The located phase component is zero, because `q = 0` there; the reserve's
  phase comparison is in the receipt.
- **A4, the deposit.** Each departure's deposit is either certified or refused with a typed error, and
  both are counted. Nothing is unwrapped.
- **A6, the foil's power, a reading.** `WavePort`'s booked reflected vector power at the attached ticks and
  at the departures, reported as exact series. It substantiates or refutes §2's hypotheses; nothing is
  asserted.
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

## 8. Measured: C1a, the port's power through the shift, and C1b's development read (developer evidence)

[measured] ([receipt](receipts/2026-10-10-departure-port/C1A_C1B_DEV.v1.json); isolated worktree target, one
thread; not yet queue-validated.)

**C1a** (`the_port_books_its_power_through_the_shift`). One continuing `WavePort` receives the shifted tone's
840 ticks.
- **The port's balance and section hold.** Every tick closes (`ReceivedTick::closes`), and the port's own
  `SectionReader` reproduces the lock reader's 720 post-settle advances. This is balance and section evidence:
  the test calls no decoder, so it does not test A1's decoded sample equality.
- **The dictionary and the departures.** `W1`'s dictionary is `[1, −2]`. The departures are at ticks 367,
  373, 374, 380 and 381, all in `W3`.
- **Booked boundary work** (exact enclosures `[⌊w⌋, ⌊w⌋ + 1)`; the exact values are rationals with denominators
  of 3447 to 12063 bits):

| Window | Attached ticks, work | Departure ticks, work | Stored energy at the end |
|---|---|---|---|
| `W1` | 120, `[35, 36)` | 0 | `[63, 64)` |
| `W2` | 120, `[−7, −6)` | 0 | `[57, 58)` |
| `W3` | 115, `[−44, −43)` | 5, `[9, 10)` | `[22, 23)` |
| `W4` | 120, `[5, 6)` | 0 | `[27, 28)` |
| `W5` | 120, `[35, 36)` | 0 | `[63, 64)` |
| `W6` | 120, `[−7, −6)` | 0 | `[57, 58)` |

- **Per departure tick:** 367 `[32, 33)`, 373 `[−28, −27)`, 374 `[5, 6)`, 380 `[−17, −16)`, 381 `[15, 16)`. Their
  attached neighbours book `[−57, −56)`, `[−22, −21)`, `[6, 7)`, `[−1, 0)`, `[1, 2)` and `[8, 9)`.
- **A6, read.**
  - The port-power version of the foil hypothesis is refuted: the attached ticks' work is nonzero in every
    window. Per-tick evidence is kept only at `W3`'s departures and their neighbours, where both departures and
    attached ticks book work of either sign.
  - The shift's mark at the port is `W3`'s energy drain: the stored energy falls from `[57, 58)` to `[22, 23)`.
    It returns to `W1`'s and `W2`'s enclosures by `W5` and `W6`.
  - The port pairs the source's power with the ring's. The foil is the held chart and `B`, whose relative
    motion is the field's pair slip `E − B`. Reading the foil's work there needs the field to meet the
    departure, which is C1c.
- **Time.** 56558723757 ns against a projection of 120000000000 ns.

**C1b, development read** (`C1B_WINDOWS = 2`: the clean passage `W1`–`W2`, 240 emissions, classes `[1, −2]`).
- **Coverage.** Of 38 frames with enough cells, 18 carry the passage with one gauge class and 20 are empty.
- **Defect, repaired after this read.** The marks indexed `curve[k]` for `k` completed emissions, one emission
  late. The interior mark counts of this read are therefore not reported. The final fibres and advances are
  unaffected. This read lies wholly before the shift and supplies no departure or extension result.
- **The covering square, on the clean passage.** The located advances are:
  - `[7, 2]`: `[1, 8]` in `ℤ/14`;
  - `[7, 4]`: `[1, 22]` in `ℤ/28`;
  - `[7, 6]`: `[1, 36]` in `ℤ/42`;
  - `[7, 8]`: `[1, 50]` in `ℤ/56`.
  Each is `≡ [1, 8] (mod 14)`. The located transport of every frame that covers `[7, 2]` projects onto
  `[7, 2]`'s.
- **Time.** The passage's port read took 4086896984 ns, and the 38 frames' locations took 7836588 ns together.

## 9. C1c's design: the covering extension (agent-decided; the source follows its own acceptance)

- **Why a covering.** The receiving ring of period 2 is replaced by one of period `2m`, and the hidden ring of
  period 7 is kept. With `m = 3` or `4`, the frames are `[7, 6]` and `[7, 8]`, inside the family's bound and
  coprime with 7, with 6 and 8 receiving cells, enough for the five classes the shift's passage shows.
  - The covering `ℤ/14m → ℤ/14`, `ℓ ↦ ℓ mod 14`, is a homomorphism of the joint clocks, and it sends a
    receiving cell `c′` to `c′ mod 2`.
  - Pulling back along it intertwines the rotations: with `(Pf)(x) = f(x mod 2)`, the old ring's rotation
    lifts to the new ring's, so `G′P = PG` holds for the receiving ring. The period-2 ring's characters are
    the period-`2m` ring's characters of order dividing 2.
  - A period change that is not a multiple, `2 → 5` for example, has no such intertwiner beyond the invariant
    subspace, so it is not a continuation.
- **The address square** `A′(u) mod 14 = A(u)` for every old class holds on the clean passage (§8).
  - The old address lifts to `m` new addresses, the covering's fibre.
  - The passage's own loop closures locate which one (the one gauge class on the covering frame). It is
    not chosen.
- **Still to be checked, each with its consuming equation** (§5b):
  - the full read with the departures (C1b at `C1B_WINDOWS = 6`). Their classes' advances must be located,
    and an empty or plural fibre is reported as such;
  - the old classes' located transport projecting onto `[7, 2]`'s under the departures too;
  - **the power pairing.** The unweighted pullback repeats each old node `m` times, so `PᵀP = m I`. The
    material, efforts, forms and contact maps are transported with `PᵀG′P = G`, never by keeping the old metric
    per copy. `PB` preserves only the reference's inherited part, and the new complement needs a declared
    founding of its fibre;
  - **the winding cocycle.** `A′ mod 14 = A` preserves residues, not whole winding or target phase. Old class
    `−2` has `36 = 8 + 2·14` on `[7, 6]` and `50 = 8 + 3·14` on `[7, 8]`, so each occurrence carries extra
    old-period carry under a plain projection. The cocycle `(A′ − A)/14` is kept with the clock transport and
    the initial lift's fibre;
  - **the moment's square per class.** `G′_u P = P G_u` for each old class's actual transport, not only the
    unit rotation. `ratio::target_phases` reads the receiving clock in turns, so the target and its branch
    need their own transport;
  - the moments, the current, the clocks and the receiving chart;
  - the founding reference transported as `PB`, never re-founded;
  - the source injection `E′π = PE` and `D′E′ = ρ` on the old classes;
  - the target phases consumed through the new chart.
  A square that fails is reported as the obstruction.

### 9a. The first departure under a stationary transport (Codex's source derivation, adopted)

- **The obstruction.** On the covering frames, the clean seven-emission cycle has six advances `A(1) = 1` and
  one `A(−2) = 36` on `[7, 6]` (or `50` on `[7, 8]`). It sums to `42` (or `56`), exactly the new joint period,
  so the clean orbit closes after seven emissions on the two labelled cells.
  - In `TransportLocation`'s successors, a novel class is placed at the address that the previous class's
    fixed advance reaches, and it can occupy only an unlabelled cell.
  - On the closed orbit that address is a labelled cell. The first departure therefore cannot be received
    by a covering that only adds unused cells while keeping the old transport, key and labels.
  - An empty fibre from the full C1b read would be evidence of this failure of the stationary model. It is
    not a call for more cells.
- **What the departure is evidence of.** The source's phase moved at the shift: its key changed. C1c must
  account for that reached change (of forcing, key or material), or for a revised receiving relation,
  together with the covering and its timed squares. It never grants a new initial key at a window boundary.
- **C1b′, the endpoints' key relation across the shift** (`the_key_change_located_at_the_shift`; existing owners
  only).
  - On each frame carrying the clean passage with one gauge class, the located transport is held fixed.
  - The key fibre of the clean post-transient passage (from the tick after the last departure) is located
    by that passage's own loop closures (`LocatedTransport::keys`).
  - The pre-shift key is carried forward unshifted, and the key change is `δ = key_post − carried (mod D)`.
  - Also read: whether the post key lies on the carried key's closed cycle, and at how many cycle steps.
  - The transient ticks are patches: positions where the arrived advance is not the old transport's
    regenerated class.
  - A source phase shift of 3 samples on a seven-sample cycle predicts that the post key lies on the same
    closed cycle, a whole number of cycle steps ahead. The read tests that prediction; it does not assume it.

## 10. Measured: the departures end the stationary location, and the endpoints differ by a key change

[measured] ([receipt](receipts/2026-10-10-departure-port/C1B_FULL_KEY.v1.json); developer reads under the
common exclusive lease after the host restart, one thread, isolated target rebuilt after the source; not
queue-validated.)

**C1b, the full passage** (`C1B_WINDOWS = 6`: 720 emissions, classes `[1, −2, 2, 0, −1]` first at ticks 120,
125, 367, 373 and 374).
- **Every frame is empty.** All 25 frames with at least five receiving cells return an empty fibre.
- **The survivors are extinct by the first departure.** On every frame that carries the clean passage, two
  survivors (one gauge class) are measured alive just before the shift (`curve[239]`) and zero after class 2's
  first occurrence at tick 367 (`curve[247]`). The first zero index was not printed, so the read bounds the
  extinction between 360 and 367. It does not place it exactly at 367.
  - C1b′ independently finds the first mismatch under the old transport at 363.
- §9a's obstruction is measured, not only derived: no stationary transport on any frame of the family
  survives through the first departure.
- **Time.** 25.23 s against a deadline of 180 s. The port read took 25219693922 ns, under its projection of
  56558723757 ns.

**C1b′, the endpoints' key relation** (`the_key_change_located_at_the_shift`).
- **One key each side.** On all 18 frames that carry the clean passage with one gauge class, the pre-shift
  fibre and the post-transient fibre (from tick 382) each hold one key.
- **Three steps along the same cycle.** On every frame, the post-transient key lies on the carried key's own
  closed cycle, exactly 3 cycle steps ahead. The change `δ` is the sum of three consecutive advances: `10` in
  `ℤ/14` on `[7, 2]`, `38` in `ℤ/42` on `[7, 6]` and `52` in `ℤ/56` on `[7, 8]`.
- **What this establishes: the endpoints, not the time** (narrowed on review). Under the fixed transport,
  the pre-shift key carried to tick 382 and the key located on the separate passage 382–840 differ by 3
  steps of the same cycle. That is a retrospective relative configuration of the two endpoints, consistent
  with the source's 3-sample phase shift of its 7-sample cycle.
  - It does not locate the time of the change, a trajectory or control, or a live publication at tick 367.
  - The first mismatch under the old transport is at 363, before the first novel class at 367.
  - Using the later post passage to publish a key at 367 would break the seen-closing-crib contract
    (`hnn/keys.rs`).
- **The transient** between the shift and the post key is 8 patches: `(363, 1)`, `(367, 2)`, `(370, 1)`,
  `(373, 0)`, `(374, −1)`, `(377, 1)`, `(380, 0)`, `(381, −1)`. These are the five departures and three
  in-dictionary substitutions.
- **Time.** 25.28 s against a deadline of 120 s.

**C1b re-read at `C1B_WINDOWS = 2` with the corrected marks.** The final fibres and advances are unchanged
from §8, and the corrected mark counts are in the receipt. 4.16 s.

**What this changes for C1c.**
- The departure's first learning consequence is navigational. Its endpoints are related exactly (3 steps
  along the cycle, with an 8-patch transient), while its time and trajectory remain unlocated.
- The receiving relation C1c must carry is therefore not a larger stationary chart. It is the continuing field
  rekeyed by the located `δ` at the shift (the owners `locate_keys`, `KeyLocation::rekey`), with the transient's
  patches met as their own ticks.
- The covering (§9) and the timed squares remain the transport for any new class.
- A2–A4 stay blocked until the field meets those ticks through that join.

## 11. C1c, the rekey route (design; acceptance fixed before code)

[agent-decided] The departures' first consequence is a key change (§10). The existing owner that turns
a located key change into the field's continuation is `ExecutionPort::locate_keys` (`hnn/reference.rs`,
`hnn/keys.rs`).
- Ingest sets the aeon `awaiting` when the joint clock carries out.
- `close_aeon` then admits keys (`keys_admitted`), and `locate_keys` locates every ring's key from a crib of
  at most the closed aeon's cells: seen cells only (review D1).
- `KeyLocation::rekey` then sets each published ring's phase class and keeps its winding. The open moments
  are synchronized (`check_clock_synchronization`, `synchronize_clock`), and so are the address register
  and the aeon's opening.

**The route on the shift passage.**
1. The continuing `W1` field ingests, compares and deposits every encodable cell, as it does now. The
   transient's three in-dictionary substitutions (363, 370, 377) are ordinary cells: compared and
   deposited, so the field pays for and learns from their surprise.
2. The five departures are not encodable (`EncodingError::Unencoded`, kept). They are elapsed source time
   that the native clock did not step.
3. After the transient (from tick 382), the field ingests the clean post-shift cells under the old key, as
   the frozen arm does, until the joint clock carries out.
4. At that first legal boundary (`awaiting`), the field closes the aeon and locates keys from a crib of the
   last closed cells. The crib holds only post-transient cells, all already compared. It then rekeys.
5. The continuation proceeds on the rekeyed field.

**Corrections from review, binding on this design.**
- **The relation is the cycle map, not a number.** The old transport's advances are unequal (`1` and `8` on
  `[7, 2]`). Three cycle steps are the map `T³`, whose additive jump `T³(ℓ) − ℓ` depends on `ℓ`. `δ = 10` holds
  at tick 382 only, and is not reused at another boundary without an actual clock and path equation.
- **The physical transient is evidence and stays.** `WavePort::receive` carries `(u, w)`, its tick and its
  remainders through the changed forcing from tick 360, and every step checks its exact energy, work and loss
  balance.
  - A symbol-level rekey does not erase it.
  - `WavePort::seat` replaces the physical configuration and infers no key, so it cannot implement a learned
    jump.
- **The transient is the whole span, not just its patches.** All physical ticks from 360 to 382 are kept,
  together with all eight patches, including the in-dictionary news at 363, 370 and 377. Eight patches are
  not an eight-tick transient.
- **The integration obligation.**
  - Locate only from comparisons already reached, and publish at the actual eligible contemporary boundary.
  - Carry a typed relation from the acoustic transport and lift to the per-ring native configurations,
    together with the complete timed injection and decoder residual.
  - Preserve the physical current and its remainders, the contemporaneous material, the retained moments,
    the winding and the target phase.
  - The clean pieces located separately establish eventual fixed-transport compatibility and a relative key.
    They establish no causal publication time, transition control or work, covector, or live learned
    navigation.

**The consumer equations.**
- **R-key, with its adapter** (restated on review). `Reference::locate_keys` runs the field's per-ring
  location (`locate_closing`: menus per ring in carry order, rotor gauge, publication convention).
  `TransportLocation` locates one joint lift with per-class advances. These are different owners on
  different clocks, and a key of one is not a key of the other by name.
  - **The adapter equation.** The field's per-ring configurations at the boundary are read in the joint
    chart through the mixed-radix bijection of the same helix (`CarryHelix::digits`, ring 0 least
    significant): `ℓ = τ₀ + 7τ₁`. This holds only when the field's rings are that helix's (`field_on` of the
    located periods) and its lift is opened at the located chart's key.
  - Both conditions are checked before any comparison. Where they fail, the comparison is refused as an
    adapter obstruction.
  - **R-key** is then: the published configurations, read through the adapter, lie on the post-transient
    key fibre carried to the boundary. A fallback, an empty fibre or a plural fibre is reported, not
    substituted.
  - `KeyLocation::rekey` consumes carried per-ring phases. Its carried keys come only from `locate_closing`'s
    own publication, never from a difference known in advance.
- **R-clock: the winding across the departures is the open obstruction.**
  - The rekey keeps the winding and sets the phase class. The joint windings that elapsed across the five
    departures are not stepped by any class.
  - The candidate transport is the physical section's own clock. On the clean passage, one source cycle is
    one physical turn (six advances of 1 and one of −2: four quarter-turns) and one joint winding
    (`Σ A = 14 = D`).
  - The physical lift across the transient is exact: the `SectionReader` lift at 360 and at 382.
  - Whether the native clock may take its windings across the departures from that physical lift is a
    station-to-clock transport. It needs its own equation: equal whole windings on every clean cycle, and
    the transient's physical turns.
  - The equation is checked on the clean passage before any use. Where it does not hold, the windings stay
    a typed unresolved fibre in the clock receipt, and the rekey is refused rather than given a winding.
- **R-clock's cochain, forced by the declared owners before any measurement** (Codex, adopted).
  `SectionReader` reads `a/4` turns per tick and the `[7, 2]` joint clock reads `A/14`, with `A = [1, 8]`. The
  per-tick difference is `1/14 − 1/4 = −5/28` on advance `1` and `8/14 + 1/2 = 15/14` on advance `−2`.
  - Six of the first and one of the second sum to zero on the clean cycle, but the difference is not zero per
    tick.
  - On a connected clean orbit, the difference cochain is a phase potential's coboundary
    (`Aeon/Clock/Reading.exactForm`, `wordReading_exactForm`; `Physics/Information/ClockJoin.join_iff_silent`).
    An open passage keeps its endpoint correction.
  - Agreement on the cycle gives no transport through the transient's new edges.
  - The receipt keeps three things apart: the actual physical lift, the located phase correction, and the
    unresolved transient winding as a typed fibre. The unshifted old joint lift is the held reference, not the
    native lift actually traversed across unencoded arrivals.
  - The source read is `the_station_and_joint_clocks_across_the_shift`, which reports whole winding and open
    phase separately and fills no departure winding. It runs only after the parent's source review and lane
    admission.
- **R-moment.** `check_clock_synchronization` takes the departures as external cells, with their ring ticks
  from R-clock. Its bound (at most one period per ring per external cell) is a checked consequence, not a
  premise.

**Acceptance.**
- **R1.** Every sample of `W1 … W6` decodes exactly, with the decoder replaying the same rekey from the same
  seen crib.
- **R2.** R-key holds exactly.
- **R3.** R-clock's equation holds on the clean passage, and the departures' windings come from it, or the
  run stops typed at the rekey.
- **R4.** Every encodable transient cell is compared and deposited, or refused typed; both are counted.
- **R5, a reading, not asserted.** Class bits per window after the rekey, against the frozen arm's §9 series
  of the shift record (`W4` 22, `W5` 17, `W6` 12) and the stationary `W2` 5. Recovery is claimed only if the
  series shows it.

**Recorded failures checked.**
- **A window-boundary grant.** Refused: the rekey is the machine's own location at an aeon boundary that its
  clock reaches, from seen cells.
- **Deleted elapsed time.** Refused: the departures are external cells in the clock, with their windings
  either transported or typed.
- **An uncertified deposition step.** Each transient cell is deposited through the certified path or
  refused.
- **Bits read as progress.** R5 is a reading.

The covering of §9 stays the transport for a new class, if the field later founds one for a recurring
departure. This route is the shift's own: a key change, not a new symbol.

## 12. The standing acoustic composition C1 serves (Brandon's standing question; Codex's owner audit, adopted)

Frequency, spatial audio and foveation are already part of the intended acoustic composition. They are
integration requirements with existing owners, not new features. No Fourier transform, authored listener or
FFT feature is implied.
- **Frequency.** The parametron's monodromy reads relative phase and power at its declared resonance
  (`hnn/ring.rs` `ReceivingBank::read_turn`, `read_turn_covector`; `hnn/tests/floquet.rs`). The executed law's
  second-order identification is still owed. The causal Cayley bank is proved in
  `HolonicsResearch/Foundation/AcousticReceiver`, and its Rust mirror was retired for lack of callers.
  `physics/fluid/complex.rs::FourierChart` is an exact DFT of orders 1, 2 and 4, not a general acoustic
  consumer.
- **Spatial.** Oriented incidence and delays, multi-mode complex scattering and phase-basis transport exist
  (laboratory `ExactDimensionalWaveLaw`). So do phase-and-carry-preserving propagation (`phase_current`) and a
  measured-room wave law with a speech consumer. The August 28 two-channel room transport and its physical
  return are retired historical consumers (`3811629d`), not the current `WavePort` composition.
- **Foveation, the changing receiver.**
  - The joints: `docs/RECEIVER_HOLARCHY.md`, the September 14 hearing record and the joint grain refinement.
    Coarsening is admitted only when every merged occurrence keeps its admitted consequences.
  - `Holarchy::refine` returns an exact factor descent or a separating witness.
  - `Standing.aperture_chain_has_zero_changing_receiver_defect` needs nested restrictions, with finer later
    content kept in unresolved fibres.
  - A moving receiver keeps `q̇·x` and the hidden feedback (`FluidReceiverClosure.moving_galerkin_receiver_equation`).
- **How C1 relates.** The tone fixture drives one coordinate of a general `WavePort` and reads four declared
  rays. It does not exercise the modal bank, receiver motion, room geometry or consequence-driven aperture
  together. After the C1 rekey and clock repair, the acoustic receiving and release are assessed against these
  operators. A claim that all three run together needs one composed receiver and its receipt, keeping phase
  and carry, indirect paths and future-relevant unresolved modes.

## 13. Measured: the station-to-joint map is decided, and it fixes the departures' total winding

[measured] ([receipt](receipts/2026-10-10-departure-port/RCLOCK.v1.json); the parent's admitted bounded read,
one thread, isolated target rebuilt after the source, 25814902796 ns against a deadline of 120 s; not
queue-validated.)

`the_station_and_joint_clocks_across_the_shift` reads the station lift `P` (quarter-turns, `SectionReader`) and
the `[7, 2]` joint lift `ℓ` (advances `A = [1, 8]` for classes `[1, −2]`) from the settle. The open-phase
correction is `φ = ℓ/14 − P/4`.

- **The cochain.** `A/14 − a/4` is `−5/28` on advance `1` and `15/14` on advance `−2`. It cancels on each clean
  cycle and not per tick.
- **The clean map is single-valued.** On the clean passage, `φ` is a function `Φ` of the joint phase class on
  the clean orbit `{1, …, 7}`:

  `Φ = {1: 9/28, 2: 1/7, 3: −1/28, 4: −3/14, 5: −11/28, 6: −4/7, 7: −3/4}`.

  The station-to-joint map on the clean orbit is `ℓ/14 = P/4 + Φ(ℓ mod 14)`. The correction is recorded at
  every clean tick, and `P` at every tick of the passage.
- **The transient leaves the orbit.**
  - From 360 to 363, `φ − Φ = 0` exactly.
  - At 363 the arrival is the in-dictionary advance `1` where the clean orbit steps `−2`. The native lift moves
    from `483 ≡ 7` to `484 ≡ 8 (mod 14)`, off the clean orbit, and stays off until the first departure at 367.
  - From 367 on, `ℓ` depends on the unlocated departure edges: `ℓ = known + X_n`, with `X_n ∈ [0, 14n)` over `n`
    edges, printed at every tick. Over the transient the station turns `17` quarter-turns.
- **The endpoint.** At 382 the post key fixes `ℓ ≡ 1 (mod 14)`, and `Φ(1) = 9/28`. The five departures'
  total `X` has five admissible candidates `8, 22, 36, 50, 64`. Their drifts `c = φ − Φ(1)` are `−3, −2, −1, 0, 1`.
  - Every drift is an integer. The endpoint's phase relation is exactly consistent with the clean map, with
    no non-integral slip.
  - Exactly one candidate keeps the clocks joined by the same map: `X = 50`, so `ℓ(382) = 547`, which is
    `39` whole windings plus `1/14`.
- **The reading, scoped on review.**
  - `X = 50` is the unique candidate whose endpoint drift vanishes. `ClockJoin.join_iff_silent` needs silence on
    every cycle of the declared connected graph, not `c = 0` at one endpoint, and `Φ` was undefined off the
    clean orbit in this read.
  - So `X = 50` from endpoint restoration alone is a conditional candidate, not an inferred transport. §13b
    replaces it with the edge-level inference.
  - The split of `X` among the five departure edges is not determined. It stays a typed fibre: five advances
    in `[0, 14)` summing to `50`.
  - The off-orbit excursion from 364 to 366 is a genuine transient, not on the clean map.
- **What it supplies to C1c.** R-clock's obstruction is resolved for this passage. The rekey's clock carries
  the departures as five external cells with total joint advance `50` (within the bound `5 · 14`). Its phase
  class comes only from the field's own location, read through the per-ring adapter, and its windings from the
  map. The per-edge split is never filled.

### 13a. Per ring: the split is decided too

The rekey's clock synchronization (`check_clock_synchronization`) reads each ring's ticks, and the joint
total `X = 50` does not fix their split. Ring `g` ticks its digit `a_g` plus the carry in from ring `g − 1`
(`CarryHelix::step_digits`), so `50 = S₀ + 7S₁`, with `S₁ ≤ 5` because each ring-1 digit is `0` or `1`. The
candidates are `S₀ ∈ {15, 22, 29}`. The same read, extended per ring:
- **Both per-ring corrections are single-valued** on the clean orbit:
  - `Φ₀ = {1: 3/28, 2: 0, 3: −3/28, 4: −3/14, 5: −9/28, 6: −3/7, 7: −15/28}` (ring 0, period 7);
  - `Φ₁ = {1: 1/4, 2: 0, 3: −1/4, 4: −1/2, 5: −3/4, 6: −1, 7: −3/4}` (ring 1, period 2).
  At the shift, `T₀ = 240` and `T₁ = 68`.
- **The candidates at 382.** Each ring's phase is its starting digit plus its ticks. All three candidates
  match the post key's digits, and their drifts are:

| `(S₀, S₁)` | `T₀` | `T₁` | `c₀` | `c₁` |
|---|---:|---:|---:|---:|
| `(29, 3)` | 286 | 78 | 2 | 0 |
| `(22, 4)` | 279 | 78 | 1 | 0 |
| `(15, 5)` | 272 | 78 | 0 | 0 |

- **The decision.** Exactly one split keeps both rings joined: `(S₀, S₁) = (15, 5)`, so at 382 `T₀ = 272` and
  `T₁ = 78`.
  - `S₁ = 5` over five departures, each ring-1 digit in `{0, 1}`, puts every departure's ring-1 digit at
    exactly `1`.
  - The split of `S₀ = 15` among the five ring-0 digits, each in `[0, 7)`, stays a typed fibre.
- **For C1c.**
  - The rekey's external cells are the five departures.
  - Their per-ring external ticks are `S₀ = 15` on ring 0 and `S₁ = 5` plus the ring-0 wraps they cause on
    ring 1. All are within the bound of one period per ring per cell.
  - The phase class comes from the field's own location through the per-ring adapter.
- **Time.** 25.73 s against a deadline of 120 s. An earlier per-ring run printed digit consistency as false
  because the check omitted each ring's starting digit. It was repaired before this run, and the drifts were
  unchanged.

### 13b. The departures' advances located by the station join (Codex's derivation on the same receipt, adopted)

**The hypotheses**, explicit:
- each actual class has one advance, so the repeated departures `0` and `−1` share theirs;
- the potential `28φ = 2ℓ − 7P` (`φ = ℓ/14 − P/4`) is single-valued on every visited phase of the actual edge
  graph, including the phases off the clean orbit;
- the clean profile is as reached, and the endpoint phase is the post key `1`.

**The solve.** Over the `14³ = 2³·7³` advance triples for the departure classes `(2, 0, −1)`, exactly one
satisfies every edge: `A(2) = 12`, `A(0) = 10`, `A(−1) = 9`.
- Its total is `12 + 2·10 + 2·9 = 50`, giving `ℓ(382) = 547` and `P(382) = 155`.
- Its digits `(5, 1)`, `(3, 1)` and `(2, 1)` give `S₀ = 15` and `S₁ = 5`, agreeing with §13a.
- The extended profile is affine in the residue: `28Φ(r) = 14 − 5r` for `r = 1 … 13`, and `−56` at `r = 0`
  (with its winding).
- Every actual transient edge and every repeated phase agree, not only the endpoint.

**What this is and is not.**
- It is a location: loop closure across two clocks, the navigator's joint lift and the physical station, with
  the station as the held reference against which the departures' advances become locatable. It is not an
  endpoint winding chosen by assumption.
- It is not yet the native field's location. The constraints are carried into the transport owner as a
  generic inference: for any passage, any station and any helix, never these numbers. Its consumer checks every
  edge equation.
- Edges the admitted future may take outside this graph are certified, or keep their defect. For example, the
  unit edge `0 → 1` has a nonzero defect under this profile.
- **Owed (#62):** the Lean statement of the station-joined location: under single-valuedness and per-class
  advances, the solution set is the advance tuples whose potential is single-valued on the visited phase graph.


### 13c. The station join located by the transport owner, and its causal publication

[measured, developer evidence] `LocatedTransport::station_join` (`compression/keys/transport.rs`) carries §13b
as a generic inference. Read on the whole shifted passage (`the_departures_located_by_the_station_join`;
2744 tuples over `ℤ/14`; 25.97 s), it returns one tuple: `A(2) = 12`, `A(0) = 10`, `A(−1) = 9`.
- **The potential** on every visited phase: `ψ = {0: −56, 1: 9, 2: 4, …, 13: −51}`, the profile of §13b.
- **Untaken edges.** Of the 70 untaken edges between visited phases, 52 are certified (defect 0) and 18 carry
  a defect of `±70` (`5/2` turns). Every one of the 18 touches the potential's jump at residue 0. They are
  obstructions if the admitted future takes them.
- **Nothing is fed.** The tuple is the owner's own solve over the passage.

**Causality** (Codex's check, adopted). The whole-passage read uses the clean span after 382, the future of
the transient, so it is a retrospective check only.
- **At 382 the fibre is plural.** On the prefix reached by 382, two tuples survive:
  - `A(0) = 0`, giving `ℓ = 527` at phase 9;
  - `A(0) = 10`, giving `ℓ = 547` at phase 1.
- **At 388 it becomes one.** The first is eliminated when six more actual unit arrivals reach the already fixed
  phase 1: `φ = −61/28` against `Φ(1) = 9/28`, a defect of `−5/2`.
- **The consumer's rule.** It keeps the plural fibre until its actual reached comparisons eliminate it, then
  publishes at that contemporary boundary, 388 on this passage. The consumer read prints the fibre on every
  reached prefix from the first departure, so that the publication tick is read, not assumed.

**The causal read, measured** ([receipt](receipts/2026-10-10-departure-port/STATION_JOIN.v1.json); the gate passed
at this source: check, guard lints, 63 doctests). The station join on every reached prefix from the first
departure:
- **Class 2 first.** After the first departure the fibre is plural (4, then 3, then 2). It is one,
  `A(2) = 12`, through ticks 370 to 372.
- **Re-opened.** Classes 0 and −1 first arrive at 373 and 374. The fibre over the classes seen so far is
  plural (2) from 373 through 386.
- **Published at 388.** Through tick 387 the fibre is one, `[12, 10, 9]`, so the whole tuple is published at
  boundary 388, as Codex's causal check derived.
- **Per-class publication.** A class's advance is published as soon as its own fibre is one: class 2's at 370,
  before the others arrive. A later class re-opens the tuple, and its publication waits for its own closures.
- The whole-passage read and this causal read agree on the tuple. Only the causal read gives the publication
  time.

## 14. C1c's consumer contract: the field meets the departures through the station join's surviving hypotheses

**Refused on review (Codex, October 10): the suspension span.** The first draft of this contract held each
reached arrival's class and station advance across the plural span, then met that list in order at publication
with an identical decoder replay. That is a producing cut kept for replay, a per-occurrence chain and a fold
over an update list. The retention law excludes all three (CLAUDE.md, "Retention is a quotient …"; AGENTS.md).
Bounding the span, disposing of it later, or naming the continuing field as the carrier does not make it a
future-sufficient quotient. The mechanism is refused, and nothing of it is built.

**The publication's class domain** (corrected). Each publication declares the classes it covers and cannot
anticipate later ones:
- `{2} → [12]` at boundary 371;
- reopened at 374 by class 0;
- `{2, 0, −1} → [12, 10, 9]` at boundary 388 (§13c).

**The lawful carrier: the surviving hypotheses as a future-sufficient quotient.**
- **The owner.** `TransportLocation`'s survivors are already this kind of object: a survivor keeps the lifts it
  admits now, not the history that produced them. The station join is therefore incremental: an open state
  takes one emission at a time (its class and station advance) and carries each survivor as its tuple over
  the classes seen so far, its current phase `ℓ mod D`, its current potential `ψ`, and its potential on the
  visited phases.
  - A new class's first arrival branches the survivors over `ℤ/D`, bounded by a declared ceiling and refused
    past it.
  - Each emission steps every survivor and drops those whose `ψ` disagrees at a visited phase.
  - The fibre over the classes seen is read at any boundary.
  - No emission is kept after it is consumed.
- **The field side.** Each surviving hypothesis's continuing field (current, phase-carried source moments,
  comparisons and deposits against its own address) is the carrier on the field's side. It is updated per
  arrival and dropped when its hypothesis is eliminated. At a publication, the one survivor's field is the
  field: selected by elimination, not chosen.
  - Whether the reference port can carry several continuing fields over one shared physical `WavePort`, with
    their comparisons joined to the actual producing carriers, is the open interface.
  - If it cannot, that is the chosen family's obstruction, stated at the port, not worked around by a replay.
  - `SourceMoment` (`hnn/moment.rs`) holds phase and offset moments with no per-occurrence list. Its
    broader-family obligation (a transport, a sufficient quotient and a capacity relation) is the missing
    term.

**Acceptance** (revised before any consumer source).
- **P1.** Every sample decodes exactly, and the decoder carries the same surviving hypotheses from the same
  reached arrivals.
- **P2.** The incremental station join's fibre at each boundary equals the whole-prefix read's (§13c) on every
  reached prefix.
- **P3.** No cell is compared or deposited under an address that no surviving hypothesis carries, and no
  representative is chosen.
- **P4.** The physical port advances every tick.
- **P5, a reading, not asserted.** The class code of `W4` to `W6` against the frozen arm's series.

**Measured: the incremental owner** ([receipt](receipts/2026-10-10-departure-port/STATION_JOIN.v2.json); the gate
passed at this source).
- **The carrier.** `StationJoinState` (`open_station_join`, `push`, `reading`) carries the survivors and
  consumes each emission as it arrives.
- **P2 holds.** Its reading at every reached tick equals the independent whole-tuple enumeration
  (`STATION_JOIN.v1`): plural 4, 3, 2; one `[12]` from 370 to 372 (domain `{2}`); plural 2 from 373 to 386; and
  one `[12, 10, 9]` from 387 (domain `{2, 0, −1}`). The profile and the 18 obstructions are the same.
- `station_join` over a whole passage is now a fold of the same state. A read that includes a boundary's
  future remains a retrospective check.
- **The field side** (one continuing field per surviving hypothesis over the shared physical port) is the
  open interface. It is read at the reference port before any field-side source.

**The field side, read at its owners** (Codex, adopted; source, no run).
- **The carrier pattern exists.** `WorldModel`'s fixed-key filter (`hnn/physical/action/model.rs`) carries, per
  key, only its current affine state fibre `c + Nk` and its reached tick. An observation restricts the fibre, and
  an exact obstruction eliminates a key. No observation is kept for replay. The actual World stays separate from
  the hypothetical model currents, and every model state is charged. Here that is the pattern, not the route: a
  `MatchedWave` recording is not a `BoundJointWorld` (`hnn/wave.rs`).
- **The survivors' interface for a field consumer** (built in the owner).
  - `StationJoinState::push` returns a `StationStep`: each surviving child's parent and the eliminated parents.
  - `survivors()` returns each survivor's tuple, phase, `ψ`, and each ring's digit and absolute elapsed ticks,
    carried step by step (`a_g` plus the carry in) and never recovered from the phase.
  - A consumer carrying one continuing field per survivor copies the parent's current field for each child,
    advances it by this one arrival under the child's own advance, and drops the eliminated parents' fields,
    within the same tick. The physical `WavePort` tick is booked once, not once per hypothetical field.
  - Each hypothetical field carries the whole continuing object, as `Resident` clone and
    `continuing_state`/`mount_continued` retain it: material, current, moments, pending ratios, address, and
    reception carry and held variation where admitted. Copying only the constitution or some moments narrows the
    admitted future.
- **The blocker before any hypothetical field can ingest a departure: the chosen family's partition.**
  - `Encoding::holding_sources` refuses five classes on the period-2 source ring.
  - `Encoded::check_step` refuses an unlabelled class.
  - `SourceMoment::ingest` accepts only a same-field `Encoded` passage.
  - So `A(2) = 12`, once located, still cannot enter the `[7, 2]` field as an occurrence. A live encoding and
    partition extension, with its injection and transport square and its capacity law (the covering of §9, onto
    a receiving ring with enough cells), or a precisely declared forward-only residual carrier, is the
    prerequisite.
  - `synchronize_clock` accounts the clock and decay only, not a departure's source injection or its target
    comparison.
- **The moment's law under the extension.**
  - In the endpoint frame the propagated moment is `z_next = U_a z + J e_u` with `J = E B`
    (`Encoding::reduced_moment`; Lean `HNN/Encoding.injection_square`).
  - The absolute phase-carried sum is `m = Σ G(τ_k)⁻¹ E(u_k)`, read at reception through `G(τ_current)`
    (`SourceMoment::open_parts`).
  - A branch at a new class copies the existing aggregate and changes only this and later arrivals'
    transport. Earlier bins are not rephased, and no finer earlier moment is reconstructed from a quotient that
    lost it (the provisional-founding record of October 9, §7, owes that square).
  - Equal station phases do not justify merging native carries.

## 15. The encoding extension is obstructed on this passage; the bridge is a forward-only residual

[measured, developer evidence] ([receipt](receipts/2026-10-10-departure-port/COVER.v1.json); the gate passed;
the refusal unit test passed.)

**The carrier read at `86685066`.**
- Each step's transitions and each survivor's per-ring ticks print as specified.
- At 370 (domain `{2}`), one survivor `[12]`: ring ticks from the settle `[255, 71]`, digits `[5, 1]`.
- At 387 (domain `{2, 0, −1}`), one survivor `[12, 10, 9]`: ticks `[278, 79]`, digits `[0, 1]`.

**The covering read** (`the_departures_on_the_covering_frames`).
- **`[7, 2]`: obstructed by the label law.**
  - The covering square holds, `A = [1, 8]`, and the publication at 388 is `[12, 10, 9]`.
  - The cells through publication break the law: advance `1` occupies cells `{0, 1}` (cell 1 only in the
    transient), `−2` occupies `{1}`, and the departures `2`, `0`, `−1` occupy `{1}`, `{0, 1}` and `{0, 1}`.
  - So one cell per class fails for `1`, `0` and `−1`, the classes' cells are not disjoint, and five classes
    exceed two cells.
- **`[7, 6]`: no publication over the whole domain.**
  - The covering square holds: `A′ = [1, 36] ≡ [1, 8] (mod 14)`.
  - The station join reaches no full-domain publication through the end of the passage (11.57 s). The fibre's
    kind and size were not printed.
  - Derivation, unmeasured: covering lifts of the departures that differ by `14·(a, b, c)` change the
    post-transient lift by `14(a + 2b + 2c)`, because classes `0` and `−1` arrive twice. When
    `a + 2b + 2c ≡ 0 (mod 3)` the lifts agree from there on, and transient phases visited once do not separate
    them. The predicted fibre is `9` of `27`.
- **`[7, 8]`: incomplete.** It passed the fixed 120 s deadline. It is not relaunched, and its projection error is
  noted.
- **The decision, scoped on review.**
  - The stationary emission condition (one cell per arriving class, the classes' cells disjoint) is stronger
    than native input admission. `Encoded::through` translates arrived codes by held labels, and
    `Encoded::check_step` checks `D E = ρ` and `E T_a = U_a E`; neither needs `emit(before)` to equal the
    arrived class. So its failure at the substitutions does not disqualify an already labelled class.
  - The actual `[7, 2]` blocker for five classes is capacity and absent labels.
  - On `[7, 6]` only the absence of a full-domain publication was measured, not the fibre's kind or size.
    Neither an empty fibre nor an encoding impossibility follows.
  - `[7, 8]` is INCOMPLETE (exit 124 at its fixed 120 s).
  - The encoding extension is therefore unbuilt and undetermined on this passage, not proved impossible.

**The bridge commitment: a declared forward-only residual on `[7, 2]`** (contract fixed before source).
- **B0, the missing operation.** A port step that advances the resident's current and every open moment's clock
  by declared per-ring ticks as one external cell.
  - Bounded by `check_clock_synchronization`: at most one period per ring per cell.
  - Atomic, refused typed.
  - No `Encoded` passage, no source injection, no comparison and no deposit.
  - It is the clock accounting that `synchronize_clock` already performs for an external prefix, exposed as
    one admitted step.
- **B1, one continuing field per survivor**, mirrored through `StationStep`.
  - Each child copies its parent's whole continuing object (`Resident` clone, as `continuing_state` and
    `mount_continued` retain it), and eliminated parents are dropped.
  - In-dictionary cells are compared, deposited and ingested under the survivor's own address.
  - A departure is passed by B0 with the survivor's per-ring tick increments (from `survivors()`), declared
    forward-only.
  - The physical `WavePort` tick is booked once.
- **B2, publication.** At each publication (domain `{2}` at 371; domain `{2, 0, −1}` at 388) the one remaining
  field is the field. Nothing is chosen, and the per-class publications stay distinct from any native class
  admission.
- **B3.** Every sample decodes exactly, and the decoder carries the same survivors from the same reached arrivals.
- **B4, a reading, not asserted.** Class code over `W4`–`W6` against the frozen arm's series.
- **Declared limits.** A departure is not compared and not deposited: it has no receiving cell. Its learning
  consequence on this family is navigational and clock-level only. A future extension that founds it as a class
  remains the open join.

**B0's obligations at its owners** (source read; nothing built).
- **The lift.** `Current` steps only through `Field::selective_step` on an `Encoded` occurrence, and `rekey` sets a
  phase while keeping the winding. B0 adds the declared per-ring ticks to the lift, each at most one period
  (`Current::at` admits the staged point), atomically.
- **The moments.** Every open moment runs `check_clock_synchronization(field, staged, 1, ticks)` before any of them
  runs `synchronize_clock` (one external cell, Leaky decay by the ring's ticks). This mirrors the ingest path's
  sibling validation, with every check before any publication.
- **The address register keeps adjacency: the concrete missing term.**
  - `ActiveAddress::receive_at` takes a cell and its digits. Its suffix holds one letter per tick, newest first,
    and `Letter` has `Boundary`, `Cell` and `Bundle`.
  - A residual tick with no letter would make the departure's neighbours adjacent in the register, the same
    confound as the deleted tick (§1).
  - B0 therefore needs a typed unread letter, `Letter::Unread`, that occupies the departure's slot. Its
    consumers (the readers that turn the suffix into the active address and its contact letters) must treat it
    as masked: no class, no feature, and no comparison against it. Its reader clock advances by the same ticks.
  - `Boundary` is not reused, because it marks a passage's opening, not an elapsed tick.
- **The aeon.** A residual cell counts as an elapsed cell, so keys are no longer admitted. If the last ring carries
  out under the declared ticks, the aeon becomes `awaiting` exactly as on ingest.
- **Scope.** The host `Reference` only, as an inherent operation like the receiving prior certificate. The
  `ExecutionPort` trait and the device realizations are unchanged until a device consumer exists.
- **B0's acceptance**, before source:
  - (i) a refused residual leaves the resident equal to before;
  - (ii) an admitted residual moves the lift by exactly the declared ticks, and every open moment's clock agrees;
  - (iii) the register's suffix keeps one slot per tick, with the unread letter at the residual's slot;
  - (iv) its consumers never read the unread slot as a class;
  - (v) the gate and the touched tests pass.

**B0, measured** ([receipt](receipts/2026-10-10-departure-port/B0.v1.json); the gate passed; 38 receiving
tests passed).
- **What was built.**
  - `Reference::pass_residual` (host only), staged and committed atomically.
  - `Field::step_residual` and `Current::step_residual`: the declared digits with the carries.
  - `SourceMoment::pass_residual`: the own source's elapsed occurrence as one external cell of its clock.
  - `LetterReader::tick_unread` and `ActiveAddress::receive_unread`.
  - `Letter::Unread`, whose scope its doc states.
- **The declared quotient** (found at the owner). The proved ingest carrier counts every occurrence it holds,
  so a hole in its window leaves the proof: the first draft's empty window slot was refused at the next ingest
  ("outside its proved ingest-only source carrier"). The moment's counts and offsets are therefore declared over
  the encodable subsequence, and the tick's actual adjacency is kept by the register's `Unread` letter. A carrier
  whose offsets keep the hole is owed (#62).
- **The test** (`a_forward_only_residual_passes_the_clock_without_a_class`). After `W1`'s fresh run, the first
  departure's digits are read from the station join's publication: `(5, 1)`, from `A(2) = 12`.
  - (i) Two refused residuals (a short digit list, and a digit at its ring's period) leave the continuing state's
    text unchanged.
  - (ii) The admitted residual moves the lift by exactly its ticks, `[5, 1]` (no carry out).
  - (iii) The register reads `u f0.1`: the unread slot is the newest letter.
  - (iv) The next cell is refined, released, compared, deposited and ingested.
- **What B0 is.** It is clock accounting, not the learning response to the failure. That response is the
  continuous observed-form bridge (§16).


## 16. The learning response: the acoustic observed form through the native receiving return (contract before source)

[agent-decided; the owners read at `965c43c8`; the parent's disposition of October 10, 20:29] The learning
response to a departure is a reached comparison of the field's produced face with an observation of the actual
physical ring at that tick, through the native receiving-return law. A categorical class is not required. B0 keeps
the clock; this section is the comparison.

**The owners, as they stand.**
- **The return.** `Word::return_observed_receiving(receiver, applied, observed: Vec<Option<Face>>, world)`
  (`hnn/word/action_return.rs`).
  - It verifies the producer (`AppliedPortPreparation::verify_producer`: same field, operands, opening, native
    source theta and current, the source moment by identity, `word.ticks() = junction_steps`).
  - It requires the observed slots to match the compared stations, and computes the branch from the field's
    clock (never from the observation).
  - It returns `ReceivingFaceRatio` and its covector: `p̃ − q̃` on the real slot, `−q̃(φ_q − φ_p)/2` on the
    imaginary one, and zero on unobserved stations.
  - It builds, but does not apply, a deposit at the receiving map's locus. `world` may be `None`.
- **The produced face.** `f = R · P^τ · v`: the receiving map `R`, the ring's rotation to the current lift `τ`, and
  the Word's anchor `v` (`ReceivingPhases::read_carrier`).
- **The observed face, as the World builds it.** `Face::of_read(ReceivingRead::of_logits(ρ, grain), grain)` with
  `ρ = C_S x_S + C_R x_R + o` from the actual after-state, at the compared epochs only. The chart is the logit
  chart: index `2c` is the base-2 exponent of the unnormalized mass in bits, and index `2c + 1` is `2φ` in turns.
- **The acoustic port.** `WavePort` exposes the actual state `(u, w)`, its tick and its booked power. It is not
  joined to a resident (owed, `hnn/wave.rs`).

**The concrete missing terms** (named before any source).
1. **The acoustic receiver face, a declared boundary chart.** From the port's actual state at a compared section
   arrival into the logit chart:
   - **Log-amplitude:** the exact grain exponent of the ring's quadrance (`receiver/face.rs::grain_exponent`:
     `2^k ≤ (a/b)^L < 2^(k+1)`), so `Re` is read at the declared grain with its fibre.
   - **Lifted phase:** the section's own lift `ℓ/4` turns (`SectionReader::reading`) is exact at the quarter-turn
     grain. No owner reads an exact open phase finer than a quarter turn (no exact `arg`), so the phase is admitted
     at the section's quarter-turn grain with the finer part its unresolved fibre. A finer exact phase reading is
     owed: a navigator's face at a declared grain, decided by algebraic comparison, never a float.
   - **Units, gain and origin** are declared: the pressure calibration is the boundary's, and the clock origin is
     the port's tick transported to the native tick. No raw pressure, sample or native prediction is renamed a
     target.
2. **The recording producer.** An `AppliedPortPreparation` for the tone field's source-bound Word with
   `world = None`, where the observation comes from the recording's port (a non-participating source, not a
   `BoundJointWorld`). Whether the existing physical action preparation admits the tone field (its operands, native
   source and junction steps) is the first item checked at the owner. If it does not, the minimal recording-specific
   preparation is built beside it with the same `verify_producer` checks.
3. **Per survivor (B1).** Each surviving hypothesis carries its own Word, preparation and resident. At a compared
   station it reads the same physical observation, read once from the one port, against its own produced face. Its
   comparison is returned through its own Word. The deposit is applied to that survivor's constitution through the
   ordinary certified path. Eliminated survivors' carriers are dropped.

**Withheld.** Gradient credit through the port or the material, beyond the receiving map's locus that the return
already reaches, without the transpose law. The observation's provenance is not certified by `ReceivingFaceRatio`
(it checks only dimensions and grain). It is certified at the producer.

**Acceptance (fixed before source).**
- **O1.** The acoustic receiver face reads the actual port state exactly: an integer exponent with its fibre, and a
  quarter-turn phase with its fibre. A refusal is typed.
- **O2.** `return_observed_receiving` admits the recording producer's observation only through the verified
  producing Word. A mismatched producer, phase or slot is refused.
- **O3.** At a departure tick, before the departure's class is known, the comparison is returned with its real and
  phase covector, and its deposit is applied through the certified path, or refused typed.
- **O4.** Per survivor, the same physical tick is read once.
- **O5, a reading, not asserted.** The receiving map's change at the departures, against the frozen arm's.

**§16 amended on review** (Codex; the consumer's own laws).
- **The current return cannot take a quarter-turn phase.** A quarter-turn phase partition is admissible as the first
  observation grain, but the return does not implement that phase quotient. `ReceivingRead::of_logits` halves the
  imaginary part exactly, `Face::of_read` keeps those phases unchanged, and `ReceivingFaceRatio::phase_gap` and its
  covector consume the exact phase difference: the grain applies to the real exponent cells, not to the phase.
  Feeding `ℓ/4` as the phase would treat a representative as the whole observed phase and lose its fibre.
- **The first bridge returns the real comparison, with its phase held.**
  - It returns the admitted real (log-amplitude) comparison.
  - The observed phase is carried as its known quarter cell with its unresolved lifted fibre: an explicit held
    residual, earning no phase credit.
  - Phase credit waits for a certified comparison through the phase quotient (on the produced side too), or for
    a declared representative comparison with its scope. It is never claimed as a known fine phase.
  - The comparison owner gains the held-phase form: an observed station whose phase is a quotient cell contributes
    `p̃ − q̃` on its real slot, and its imaginary slot is held, reported as unresolved, not zeroed by assumption.
- **Amplitude units.** `grain_exponent(a, b, L)` gives `k` with `k ≤ L log₂(a/b) < k + 1`, so the native exponent
  cell is `k/L` bits, not `k`. The actual quadrance ratio is retained as the cell's fibre constraint, and no zero
  remainder is fabricated as an exact log-amplitude. The native mass face is constant on its certified exponent
  cells, so the grained real comparison proceeds once those cells and the complete common carrier are certified.
- **O1 and O3, restated.**
  - O1 reads `Re = k/L` with the quadrance ratio as its fibre, and the phase as its quarter cell with an unresolved
    fibre.
  - O3 returns the real comparison and its deposit at the receiving map's locus through the certified path, with
    the phase held and reported.

**§16, the common chart: decided in the physical chart** (agent-decided; for review before source).
- **The crux.** The native observed face lives in the class chart: two logits per class of the located chart. The
  port's observation is one ring's amplitude and quarter-cell phase. The World joins them by its own declared
  receiver relation `ρ = C_S x_S + C_R x_R + o`, part of its physical declaration. The recording has no such relation.
  Authoring a map from a ring state to class masses would hand the machine a classifier (no catered machinery).
- **The decision.** The comparison runs in the physical chart, where both the prediction and the observation live
  without authoring.
  - **The prediction.** The field's produced face is read through the boundary's own declared decoder: each class's
    advance, landed from the section's current class (`dynamic_section::land`). This gives a predicted distribution
    over landing cells, each class's produced mass placed at its landing.
  - **The observation** is the actual landing of the port's state at the tick (`SectionReader`), a quarter cell with
    its unresolved finer phase. Its amplitude cell (`k/L` with its quadrance fibre) is carried beside it.
  - **The comparison** is the landing quotient's cross-entropy at the observed cell, with its phase gap held in
    quarter cells. Its covector is pulled back to the class logits through the decoder's exact Jacobian: a class
    whose landing is the observed cell receives `p̃ − 1` on its mass, and the others `p̃`. A departure, whose
    landing no class produces, gives every class `p̃`. This is the categorical limit of §4, now derived at a declared
    physical cell instead of an absent class.
  - **The return** is through the verified producing Word (the producer chain of `return_observed_receiving`),
    with the deposit at the receiving map's locus through the certified path.
- **Why it is lawful.**
  - The decoder is the boundary's declared map, already exercised by every decode (§9 of the tone record).
  - The observation is the actual physical landing.
  - Nothing names a class for the departure: the landing cell is a physical coordinate.
  - The gradient credit is the decoder's Jacobian at the receiving map's locus only. Credit through the port or the
    material stays withheld.
- **Owed with it.** The quarter cell's finer phase, and a finer physical chart when an exact phase reader exists.

**§16, the pullback corrected and the support obstruction** (Codex, adopted).
- **The comparison in the landing chart.** With the landing map `D_jc ∈ {0, 1}` (class `c` lands at cell `j`),
  `r_j = Σ_c D_jc p_c`, and the observed landing `j`, the comparison is `−log r_j`. For `r_j > 0` its smooth-logit
  gradient is `p_c − D_jc p_c / r_j`, not `p_c − 1` across the landing group. One class alone at `j` is the special
  case. At the grain, its odometer descent needs its declared representative and certificate.
- **`r_j = 0` is a support obstruction, not a covector.** When no class lands at the observed cell, `−log r_j` is not
  finite and has no gradient. The all-`p̃` limit of §4 is not its derivative and certifies no update.
- **On this passage** (landing quotient mod 4; the classes `1` and `−2` land at their advances):
  - departure `+2` lands where class `−2` lands (`2 ≡ −2 mod 4`), so `r_j = p₋₂ > 0` and the comparison is finite. The
    lifted difference, a whole winding (`+2` against `−2` is 4 quarter-turns), is kept in the receipt;
  - departures `0` and `−1` land at cells `0` and `3`, where no class lands: support obstructions, typed, with no
    covector.
- **What the landing chart does not consume.** It is a partial receiver reading. The actual winding, the quadrance and
  the unresolved fine phase remain in its receipt, unconsumed. So the continuous bridge is not yet discharged by it.
- **A declared receiver relation is not by itself a classifier.** The World's `ReceiverFace` is the example: its
  lawful scope comes from the common carrier, the units and the actual independent producer. The admitted physical
  form for the continuous part is such a relation, declared with those three.
- **The order.**
  - First, the landing comparison's owner: finite with its exact covector where `r_j > 0`; the typed support
    obstruction where `r_j = 0`.
  - Then its return through the verified producing Word.
  - Then the admitted physical form for the continuous part.

**Measured: the departures in the landing chart** ([receipt](receipts/2026-10-10-departure-port/LANDING.v1.json);
the owner `LandingComparison` with its exact unit test; the gate passed).
- **The prediction.** The retained `W1` field continues over the passage to the first departure, with 363's
  substitution met as an ordinary cell. It releases its face before tick 367, from section class 2:
  - class advance `1` has produced mass `1408/1411` and lands at cell 3;
  - class advance `−2` has `3/1411` and lands at cell 0.
- **The observation.** The departure `+2` lands at 0, one whole winding (`+4` quarter-turns) from `−2`; that winding
  is kept in the receipt.
- **The comparison is finite.** `r = 3/1411`. The covector is exactly `[1408/1411, −1408/1411]`: the near-certain
  attached flow pays, and descent raises the class whose landing the separation shares. The surprise is
  `−log₂(3/1411)` bits, an exact logarithm, not evaluated.
- **The other departures are support obstructions.** At ticks 373 and 380 (advance `0`, landing 1) and at 374 and
  381 (advance `−1`, landing 0, from class 1), no class lands at the observed cell. Each is typed, with no covector.
- **Not yet done.** This comparison is not yet returned through a verified producing Word, and not deposited. That
  is the next join.

**B0 and the landing comparison, repaired on review** (Codex; the gate passed; 60 library tests, `native_action_return`
4, `ranged_capacity` 12 and `resident_cold_restore` 4 passed; B0's test unchanged).
- **The aeon guard.** `pass_residual` now refuses `AeonAwaitingClose` before any step, as ingest does.
- **The closing crib never spans a residual.**
  - The aeon carries `contiguous`, the encoded cells since its last residual. It is a count, not an arrival list.
  - Ingest adds to it, a residual resets it, and `close_aeon` bounds the closing crib by it.
  - So `locate_keys` reads only a contiguous encoded suffix. The key locator steps only encoded occurrences, so a
    crib across a gap would reconstruct the wrong clock. A clocked crib across a gap is a separate owed relation.
  - The resident passage's format is now version 4. A version 3 passage is refused, not upgraded.
- **The scope, stated.** The address register keeps the residual's actual adjacency (`Unread`). The moment's offset
  pairs read the encodable subsequence's adjacency. The stale first-draft sentence about an empty window slot is
  corrected.
- **The landing comparison's admission.** `LandingComparison::compare` refuses masses that are not one normalized
  face (`Σ p = 1`). A free mass vector does not carry a smooth-logit covector.
- **Atlas.** `hnn.forward-only-residual` (definition) and `hnn.landing-comparison` (proved-derived) are added with
  their scoped consumer laws.

**§16, the continuous carrier: the ring's motion in its own metric** (Codex's source audit at `78f715c2`, adopted;
nothing implemented).
- **No class probabilities needed.**
  - The continuous carrier is the ring's actual motion. `WavePort` exposes the full `[u, w]`, and
    `ReceivedTick::emission = b − a = −(2/Y) ω` (`hnn/wave.rs`).
  - `ReceiverFace::read` (`receiver/reception.rs`) implements a declared affine physical relation, and
    `PassiveCoholon::read` (`receiver/face.rs`) implements `Cx`.
  - The comparison is a calibrated physical receiving relation applied both to the independently produced motion
    and to the observed motion. It is not a raw-pressure logit, and not a map authored to name departure classes.
- **Calibration.**
  - On the tone's `section_ring` (`t = 1`), `C = I` and `K = 4(a² + t²) I` with `a = 1/8`, so `K = 65/16`.
  - The stored energy is `E = (w² + (65/16) u²)/2`, and the raw quadrance `w² + u²` is not twice it. The metric is
    kept exact, or a unit-changing scaling is declared; the two coordinates are never normalized as one circle.
  - A Cartesian residual in that metric consumes the fine direction and the amplitude exactly, with no `atan` or `log`.
  - The whole winding still comes from the section's own lift.
- **The transpose pattern.** `SourceObserverView`, `source_covector` and `source_seeds` (`hnn/receiving.rs`) feed
  `SourceObserverPrediction::observe`, which feeds `Word::pull_back_joined` (`hnn/port.rs`).
  - Its identity, `χ O = [I | 0]`, is proved only for the stationary three-ring identity-contact chain.
  - Its targets are still categorical.
  - It is a template for the source-bound transpose, not an acoustic calibration.
- **Curvature.** A physical comparison carries its own curvature. `Constitution::deposited` fixes `s = ½` from the
  categorical and phase station score, while `holon::deposition::CertifiedStep::certify` accepts the actual
  curvature. A quadratic physical gradient is certified only through the latter.
- **Next.** The exact common relation (both motions in one declared chart, with units and clock), its derivative,
  its branch and its source-bound transpose are being traced at the owners before any source.

## 17. The continuous receiver's integration boundary: a learned physical receiving relation (Codex's source-bound derivation at `78f715c2`, adopted; the next build's contract)

**The observed reading.**
- Declared mode columns `V` with `KV = λCV`, `C` nonsingular and `VᵀCV` invertible. `B = (VᵀCV)⁻¹VᵀC` is the
  coefficient solve of `compression::resonance_split`.
- The reading is `y = (T₀ B w / U₀, B u / U₀)`, with a declared time `T₀` and displacement `U₀`, both
  dimensionless.
- Its storage metric is `diag((U₀/T₀)² VᵀCV, U₀² VᵀKV)`, divided by a declared energy `E₀ > 0`.
- Unresolved modes stay a fibre. An identity `V` is admitted for the full-state comparison of the one-coordinate
  tone, at `C = 1`, `K = 65/16`.

**The produced reading.** The same reader applied to independently predicted motion, or a learned physical
receiving relation `ŷ_j = W_phys f_j` in those declared units.
- `f_j = P^τ v_j` is the actual Word's carrier at station `j` (`ReceivingPhases::read_carrier`).
- `LinearReading`, `PassiveCoholon` and `ReceiverFace` already implement the linear and affine receiving law.
- The class normal law is not `W_phys`. Its real rows are bits of normalized class mass, and its imaginary rows are
  doubled class-phase turns. Relabelling them is invalid.
- No fixed native-to-port calibration (`A E_native = E_physical`, `A T_native = T_physical A` at declared clocks)
  exists. The class-to-advance decoder determines only a physical fibre. **`W_phys`, learned, is the missing
  producer.**

**The comparison and its gradients**, exact rationals for a rational declared reader:
- `r = ŷ − y`, `Φ = rᵀ G r / 2`, `∂Φ/∂ŷ = G r` (with `G = M / E₀`, the storage metric `M` already divided once by
  `E₀`; corrected on review, where an older draft divided by `E₀` twice);
- the anchor seed is `P^(−τ) W_physᵀ G r`, and `W_phys`'s gradient is `(G r) f_jᵀ`;
- the transpose runs through `Word::pull_back_joined` (`hnn/port.rs`), the matched-adjoint pattern of the
  `SourceObserver` consumer, with the raw actual anchor so that no retained interior context is removed.

**The deposit.**
- Along `ΔW`, with the reader, the features and `G` held, the exact curvature is `Σ_j (ΔW f_j)ᵀ G (ΔW f_j)`.
- `holon::deposition::CertifiedStep::certify` accepts it. `Constitution::deposited` fixes the station curvature at
  `s = ½` and its consumers read categorical masses, so physical samples do not join its certified publication.
- `W_phys` is therefore its own learned locus, with its own certified step.
- Body and material credit additionally needs the derivatives of the modal and calibration coefficients, and stays
  withheld.

**The phase.**
- The observed fine direction is exact as a Gaussian coordinate constraint after the unit calibration, never an
  evaluated `atan`. `LogRatio` keeps the undivided pair and its branch; `modulus_log2` is the quadrance's log, so the
  amplitude's log is half of it.
- The section branch (the positive `w` axis) differs from the principal `Arg`, so it is rebased explicitly from both
  physical lifts. Produced and observed paths are lifted separately.
- A Cartesian residual reads amplitude and fine direction, and is blind to whole turns. The signed-advance first
  moment (`LiftedMomentComparison`) is the separate lift receiver.

**The next build (contract).**
- **Owners.** `W_phys`, a learned physical receiving relation owned by the acoustic receiver joined at the port
  (receivers are Holons joined at ports), with:
  - its reader (`V`, `T₀`, `U₀`, `E₀` declared; the tone's identity `V`, `C = 1`, `K = 65/16`);
  - its comparison at the compared stations (`r`, `Φ`, `G r / E₀`);
  - its certified step at the actual curvature (`CertifiedStep::certify`);
  - the anchor seed returned through the actual Word's transpose.
- **Acceptance (fixed before source).**
  - **K1.** The reader reproduces `E = (w² + (65/16)u²)/2` as `E₀ yᵀ G y / 2` exactly. At the tone's identity units,
    the quadratic `w² + (65/16)u²` is twice the stored energy, and `Φ`, its gradient and its curvature use the same
    `G` (corrected on review).
  - **K2.** The gradient and curvature are exact, and a certified step decreases `Φ` on its own sample, or is
    refused typed.
  - **K3.** At every tick, departures included, the comparison is finite, with no class.
  - **K4, a reading.** `W_phys`'s residual series over the passage, at the departures and after.
- **Not claimed.** Body or material credit, whole-turn resolution from the Cartesian residual, or any release.

**§17, the producer route as it stands** (source survey at the departure-port head; nothing built).
- **The host `Reference` builds no source-bound Word.** `refine` opens through `PendingRatio::read_on` and then
  `Word::open_received`, with `native_source = None`. It keeps `word.keep()`, and `compare` uses `resume` and
  `pull_back`.
  - `return_observed_receiving` is crate-private. Its only callers are the physical-action consumer's
    `execute_prepared` and `round_from`, and both require a participating World or a bound World model.
  - `AppliedPortPreparation` comes only from `ProspectiveControl::prepare` and `ProspectiveFeature::prepare_control`,
    which need a source-bound Word with exact unsplit operands (`ActionProducer::of`).
- **The tone field violates the physical-action path in three explicit places.**
  - Its receiver's aperture is 1, and `action_opening_on` needs `source.len() + 1`.
  - Its chart is located, and `DamagedSection::admit` refuses a located chart.
  - Its ring 0 has a fitting lock ahead of the source ring, which is refused.
- **So the existing route is obstructed for this family.** Reshaping the tone fixture into the physical-action
  consumer's admitted shape would drop the located chart, which is the encoding the whole acoustic line rests on.
- **The minimal join**, the next build's first item: a host `Reference` read of the actual producing Word's carrier
  `f_j = P^τ v_j` at the compared stations.
  - It is bound to the same pending comparison that produced the face, with the same Word, phases and current, so
    the provenance is the producer's own.
  - It feeds `W_phys`'s gradient `(G r / E₀) f_jᵀ`, which needs no field transpose.
  - The anchor seed into the field (`P^(−τ) W_physᵀ G r / E₀` through the Word's transpose) needs that Word to be
    source-bound. That is the second item, with its own acceptance.

**The minimal first join, confirmed** (Codex). For `W_phys`-only deposition, the reached covector depends on the actual
forward carrier and needs no source transpose. The owner is `Resident::receiving_inputs` (`hnn/reference.rs`), which
already reads `kept.word.anchor(epoch, ring)` rotated by the slot's current lift: exactly `f_j = P^τ v_j`. It is
extended into a bound physical-receiver read:
- the phases come from the same pending slot;
- the kept commit is contemporary, or the read is refused typed (or re-read from that slot's opening);
- the compared physical tick is declared.
The source-bound anchor return into the field stays the separately accepted second join.


**Measured: the minimal first join and the first moment** ([receipt](receipts/2026-10-10-departure-port/CARRIER_MOMENT.v1.json);
the gate passed; B0's pin `78f715c2` passed native validation on the complete export: gate 63, ratio 10, receiving 27,
cold restore 4, ranged capacity 12, native action return 4, and B0's acoustic test).
- **The carrier read.** `Reference::receiving_carrier` reads, at a pending ratio refined after `W1`, at commit 92, the
  epoch `[0]` with carrier width 4: the realified period-2 source ring, the actual `f_j = P^τ v_j` under the slot's
  own phases.
  - After a later comparison and deposit, the first ratio's read is refused. The reason is that the deposit dropped
    the slot's kept read, so the commit check is a defensive second guard that this test does not exercise.
- **The lifted-turn first moment at the first departure** (tick 367, the same released face as the landing read):
  - produced `m = 701/2822` turns, observed `o = 1/2` turn, `Φ = 126025/3981842`;
  - natural-logit covector `[−1124640/2809189531, 1124640/2809189531]`, with the support gap flagged (advance `+2` is
    outside `{1, −2}`).
- **The two partial receivers disagree.** The moment's descent raises the advance-`1` class (the ring advanced more
  than predicted). The landing comparison's descent raised the advance-`−2` class (the departure landed where `−2`
  lands). Each is a partial reading of one physical event, so neither alone is the learning response. That is the
  reason for the complete continuous receiver of §17.

**Measured: `W_phys`, K1–K3 at the first departure** ([receipt](receipts/2026-10-10-departure-port/WPHYS.v1.json); the gate
passed).
- **The owners** (`hnn/wave.rs`).
  - `ModalReader`: identity modes; `T₀ = U₀ = E₀ = 1` declared; `G = blockdiag((U₀/T₀)² C, U₀² K)/E₀`.
  - `PhysicalReceiving`: `ŷ = W f`, its comparison, and its certified step with
    `Δ = (G r) fᵀ`, `a = |G r|² |f|²`, `C = |f|⁴ (G r)ᵀ G (G r)` through `CertifiedStep::certify`.
- **K1.** At every one of 368 ticks through the first departure, `E₀ yᵀ G y / 2` equals the port's stored energy
  exactly.
- **K2 and K3 at tick 367.** The field's producing carrier is width 4, and the observed reading is the port's state after
  the departure. From `W = 0`:
  - `Φ` lies in `[55, 56)` (the departure state's energy in units of `E₀`);
  - `a` lies in `[710, 711)` and `C` in `[5023, 5024)`, so the certified step is `η = 2⁻³`;
  - `Φ_after` lies in `[5, 6)`, with `Φ_after ≤ Φ − η a / 2`.
  - No class is needed, and the comparison is finite at the departure.
- **Not yet.**
  - K4, the residual series over the passage, needs the field's carrier at every tick, including through the plural
    span (B1).
  - The anchor seed into the field (the source-bound Word) is the second join.
  - One sample's step is a certified decrease on that sample only, not a generalization.

**`W_phys`'s step bound to its producing read** (Codex's provenance boundary, adopted; the gate passed; K1–K2 rerun
passed).
- **A copy is not authority.** `BoundCarrier` is an owned, copyable value with resident-local numbers, so it is
  documented as a diagnostic copy, never as deposit authority.
- **The step is bound.** `PhysicalReceiving::step` is crate-private. The relation is stepped only through
  `Reference::step_physical_receiving(resident, pending, epoch, …)`, which reads `f_j` from the held slot's kept word
  under its own phases and lift, compares, and steps within the same call.
- **Refusals are tested.** An epoch outside the slot's phases is refused, with the relation unchanged.
- **Owed tests:**
  - a nontrivial lift with several distinct epochs, checking `R f` against the producing Word's forward read;
  - a consumed or unknown pending ratio, and a cloned slot's dropped read;
  - an internal fixture for the commit guard;
  - at publication, a refusal when native or `W_phys` material changes between comparison and publication. The
    single-call binding closes that window by construction.

**`W_phys` reviewed** (the mathematical review of `959fd593`: the comparison, the half factor, the gradient, the
exact directional curvature and the same-observation certificate are correct; source GO for K1 and K2; three repairs
adopted).
- **One normalization.** The notation is `G = M / E₀` throughout: `Φ = rᵀ G r / 2`, gradient `G r`, map gradient
  `(G r) fᵀ`, curvature `Σ (ΔW f)ᵀ G (ΔW f)`. The older draft's second division by `E₀` is removed.
- **The name.** It is a full-state identity reader, and a modal reader only where `KV = λCV` is declared.
- **Its admission.** `ModalReader::identity` reads only a `WavePort`'s ring, whose admission refuses a pump, a
  schedule, a saturation, charts and a stiffness that is not positive semidefinite. Its energy equality is scoped to
  that class.
- **The receipt's cells.** They force `η = 1/8` by themselves (`η C < 628 < a` and `(1/4) C > a`), and the certified
  decrease is at least `355/8`. The recorded `Φ_after ∈ [5, 6)` is the exact realized value, stronger than the cells'
  marginal bound `[687/128, 13/2)`.
- **Regressions added**, each with the relation unchanged after the refusal:
  - an observed width, a carrier width and a reader width that do not match;
  - an unknown pending ratio;
  - a cloned resident whose slots dropped their kept reads;
  - a pending ratio consumed by its comparison, before any deposit moves the commit;
  - a second pending ratio whose kept read the actual deposit superseded.
- **Owed:** several epochs with a nontrivial lift, checked against the producing forward read; a commit-guard fixture;
  colliding handles on two residents; and the future consumer's binding of tick, reader, units and participant.


**The B1/K4 consumer** (fixed before source; agent-inferred, October 10, from the deposition and retention laws).
- **A hypothesis.** Each survivor of the station join is a hypothetical continuing field: its whole continuing object
  (a `Resident` clone, with its moment and admitted phases) and its own `W_phys`.
  - At each `StationStep`, every surviving child clones its parent's `Resident` and `W_phys`, and eliminated parents
    are dropped within the same tick.
  - A clone drops its kept word reads. The pending slot and its local handle do cross a departure's branch transiently,
    and every child discards it before B0 and before the next physical update. (Corrected on review, from "no pending
    ratio crosses a branch".) Each hypothesis's `W_phys` is stepped only
    with its own `Resident`, so resident-local handles never cross (regression (5)'s collision cannot arise in this
    consumer).
  - The measured width is at most four hypotheses: plural `4, 3, 2` at 367–369, one `[12]` at 370–372, plural `2` at
    373–386, and one `[12, 10, 9]` from 387 (`STATION_JOIN.v2`).
- **Why `W_phys` is per hypothesis.** Deposition changes a constitution only from covectors that actually reached
  that locus. A step taken on an eliminated hypothesis's carrier credits a carrier that never ran. A shared `W_phys`
  would also merge relations that a later probe separates, which the retention contract forbids.
- **One observation per physical tick.** One `WavePort`, driven by the recording (a non-participating source),
  advances once per tick. Its reading `y_t = reader.read(port.state())` is taken once and lent to every hypothesis.
  The reader, its units (`T₀ = U₀ = E₀ = 1`) and the port are single and bound for the passage. The native tick is
  the tone sample's index, by the declared identity transport with origin 0. K1 is checked at every tick.
- **The order within tick `t`, per hypothesis.**
  1. Refine. The pending ratio predicts the cell at `t`.
  2. Step: `step_physical_receiving` on its own `Resident`, pending and `W_phys`, against `y_t`. It returns
     `Φ_t` before and `Φ_after`.
  3. The field.
     - An in-dictionary cell is compared, deposited and ingested under the hypothesis's own address.
     - At a departure, the pending ratio is discarded (`ExecutionPort::discard`). B0 (`pass_residual`) then passes
       the cell with the digits of the hypothesis's own located advance `A`. The field carries in its own phase.
       (Corrected on its first read. The contract first named the join's per-ring increments, but those carry in the
       join's own phase. At 367 the field's ring phases are `(2, 1)` against the join's digits `(4, 1)`, so `A = 3`
       gives `[3, 0]` in the field and `[3, 1]` in the join. Ring 0 agrees at every departure; a later ring differs
       by exactly the carry.)
- **K4, the reading.** Each hypothesis's `Φ_t` and `Φ_after` are recorded per tick as exact enclosures with their bit
  lengths.
  - At a publication, the surviving lineage's series (its ancestors' prefix and its own) is the field's series.
  - An eliminated lineage's series is reported as hypothetical, never as the field's.
- **What runs before the plural span is joined.**
  - K1 runs at every tick on the port alone.
  - K4's prefix runs from the first compared tick after `W1` through 366, with one field and one `W_phys`.
  - In the spans 367–369 and 373–386, the per-hypothesis conditional series run. Nothing in a span is the field's
    reading until its publication.
  - Not before a join, and not in this consumer: the anchor seed into the field (the second join), field-material
    credit, release and B4.
- **Limits.** The join's ceiling and the pending capacity (64) are unchanged. The projection comes from a measured
  development read of the prefix: time per hypothesis-tick times the declared count. A progress line per tick carries
  its elapsed milliseconds, the deadline is fixed once, and the run stops early on evidence.

**Measured: B1 and K4 over the passage** ([receipt](receipts/2026-10-10-departure-port/K4.v1.json); developer evidence;
the gate passed; the test is `the_physical_relation_read_per_hypothesis_across_the_departures`).
- **The run.**
  - Ticks 240–839: 600 ticks and 620 hypothesis-ticks; the largest per hypothesis-tick was 387 ms, against the 400 ms bound.
  - Projected 293 s, deadline 300 s. Two reads measured `194543005615/293000000000` and `195202483898/293000000000` of
    the projection, with peak resident sets of 805268 and 806700 KiB. No early stop.
- **B1 holds.**
  - The hypotheses branch at 367 into four (`A ∈ {1, 2, 3, 12}`), fall to one `[12]` through 370, branch at 373 into
    two, and fall to one `[12, 10, 9]` through 387.
  - These are the join's own causal publications.
  - K2 held at every step, and K3 (a finite comparison with no class) held at every tick, departures included.
- **The two clocks' full phase transport.** The join's joint phase minus the field's is `2 (mod 14)` at every departure
  and hypothesis (asserted). Both clocks take the full located advance, and each ring's carry follows from its own phase.
- **The calibration's scope.**
  - The join's transport and key are located on cells 0–239 (through tick 359). K4 starts at 240.
  - Before 367 the join has one survivor and supplies nothing the consumer reads. The key enters only through the
    departures' digits and branching, from 367 on.
  - The read is conditional on that calibration.
  - Codex's source review confirms that no calibration-dependent number reaches the physical update or the native
    state before 367. The native context and encoding come from `W1`, the in-dictionary inputs from `W1`'s dictionary,
    and the join runs as parallel bookkeeping until the departures. The joint residue carrier uses the native slot's
    own lift.
  - It is still a calibration-conditioned experiment, not one calibrated causally by 239. A broader claim holds the
    calibration fixed before the scored span, or checks prefix noninterference explicitly.
- **The chronology.** The physical observation occurs once per tick. Each live parent's refine and `W_phys` step come
  before the join's push and the native input. Children inherit the stepped parent. At each publication the actual
  surviving object is kept, never reconstructed. The surviving lineage's earlier series is retrospective conditional
  reporting, not a prediction that was available while the join was plural.
- **The clocks' scope.** The asserted invariant is one observed joint offset across the hypotheses before and after each
  departure, measured at `2 (mod 14)`. It is not equality of per-ring increments, nor global equality at every
  ordinary tick. The fixture has the ordered periods `[7, 2]`, aperture 1 and epoch 0. The carry, grain and current
  identities for other period families, simultaneous phases or several epochs are owed.
- **Checks owed** (Codex):
  - the native prefix is unchanged under a different later calibration;
  - every retained clock and phase, before and after ordinary and departure input;
  - the field's and the transport's ring order, and their common tick origin;
  - each child's lineage owns its `W_phys`, and no eliminated branch's relation is reused;
  - no target or current advance is consulted before `Φ` is read.
- **K4, the discriminating reading.** The question is whether, on the tick it has not yet stepped on, the learned relation
  compares below the zero relation (`W = 0`, whose `Φ` is the port's stored energy).
  - On the surviving lineage it does not: below at 23, equal at 1 and above at 103 ticks before the first departure;
    1, 0 and 4 at the departures; 3, 0 and 7 between them; 105, 0 and 353 after the last.
  - Each certified step decreases `Φ` on its own sample, and none of it carries to the next tick.
- **The failure, located** (the exterior exact analysis of the surviving lineage, `k4_analysis.py`; Fractions only).
  - **(a)** After 400 the port's energy cell is single-valued on the field's joint phase class: 7 classes, one cell
    each. The one exception is a single class whose decaying matched-port transient crosses `26`. Energy-cell
    constancy is not exact equality of the full readings `(w, u)`.
    - The listing gives an exact counterexample to a fixed, complete phase-to-state map. Joint phase 2 carries the
      cells `[25, 26)` and `[26, 27)`, so the same `e_φ` meets different full physical readings.
    - The residue relation is therefore a good approximate periodic receiver, not an exact full-state decoder. This is
      consistent with the decaying matched transient.
  - **(b)** The best static linear map on the actual carrier (exact least squares on the receiving ring's anchor, width
    4) fails. Fitted before the shift (240–359), it is above the zero relation at 437 of the 452 ticks after the last
    publication. In sample it is below at only 66 of 120.
    - With a constant positive metric, ordinary least squares also minimizes the summed physical quadratic.
    - "Best" means that minimizer on the fit interval. It does not maximize the count of ticks below the zero
      relation, so its 437 of 452 does not prove that every static anchor map fails the acceptance.
    - Its nonzero training residual proves that no fixed linear map reproduces the whole measured training trace
      exactly. That is the representational obstruction measured here.
    - It does not prove that the anchors collide, that the anchor carries only period-2 information (it depends on
      the source and the constitution as well as the ring's residue), or that no nonlinear or adaptive observer
      could use it.
  - **(c)** The residue relation on the field's joint phase (each class's mean reading), fitted before the shift, is
    below the zero relation at all 452 ticks after the last publication. Fitted on 400–619, it is below at all 220
    ticks of 620–839.
    - It is a retrospectively computed per-residue mean on disjoint fit and test intervals.
    - Its features use the eventually surviving lineage and the conditional calibration.
    - No fitted value enters the machine.
  - So the field's phase, carried through the departures by B0 with the located advances, keeps the pre-shift
    relation to the port on this fixture. Scoped on review (Codex), what failed is the current static linear receiving
    relation on the anchor carrier, with measured recovery under the joint residue replacement. It is not a proved
    aliasing theorem.
  - The exact distinction the replacement supplies:
    - `φ = φ₀ + 7φ₁` is a bijection on the phase tuples of `[7, 2]`, and `e_φ` distinguishes all 14.
    - Selecting the source ring's phase alone discards `φ₀`, which is a loss for any receiver that depends on `φ₀`.
      Whether the full anchor `f = P^τ v` has the same kernel is not established.
    - The field retains both phases, and B0's full located advance keeps the calibrated joint gauge. Consuming that
      retained tuple is the missing term. `BoundCarrier::joint_phase` reads the complete mixed-radix tuple from the
      same pending current, and that tuple bijection needs no coprimality.
    - The existing owners join it. The letter family (`hnn::receiving::Feature::{Phase, Contact}`, `FeatureFamily`,
      `LetterReader`) already reads multi-ring phase bundles as letters.
      - On this fixture, `field_on([7, 2])` makes the period-2 ring both source and receiver.
      - `derive_tone_context` already declares `Feature::Phase { ring: 0, grain: 7 }` in the letter family.
      - So the period-7 phase was present in the field and its receiving address before `W_phys` read only the
        period-2 anchor. The change joins a retained distinction to the physical receiver.
    - Lean `HNN/Prediction.joint_class_not_additive` proves that a sum of per-ring marginal readers cannot express a
      joint-class indicator, so the joint `e_φ` is the complete chart for a joint-class relation (atlas
      `hnn.joint-residue-placement`).
    - Completeness is reported separately from necessity. After 400 the visited joint classes `{0, 1, 2, 3, 4, 5, 13}`
      have distinct residues mod 7, so on that steady portion a period-7 residue reader expresses every fitted class
      mean too. The fixture supports consuming the period-7 and joint-clock distinctions. It does not establish that
      the cross-factor modes, or all 14 cells, are necessary. Keeping the full joint tuple is lawful for the admitted
      family.
    - `joint_residue_determines_position` is the separate coprime CRT result. It is not a proof that this encoding
      recovers all physical state.
- **The decision** (agent-inferred, from the measurement and the compression law that the navigator's resonating
  modes are what couple with terrain). The physical relation's producing carrier is the pending slot's joint phase in
  the residue basis of the joint ring: `e_φ`, with `φ = Σ_g φ_g Π_(h<g) P_h`.
  - `e_φ` is the rational delta basis of `ℚ[C₁₄]`, the regular cyclic representation. It is an exact rational carrier
    of the joint phase. After extending scalars to a cyclotomic splitting field, it is equivalent to the complete
    character family.
  - The individual characters `χ_m(φ) = ζ₁₄^(mφ)` are not rational. (Corrected on review, from "their exact rational
    form".)
  - It is read from the same live slot as the anchor (its own `current` and commit check), so the provenance is
    unchanged.
  - The anchor carrier stays the route of the second join (the Word's transpose).
  - **Acceptance (fixed before source).** With K1–K3 held, the online `W_phys` on this carrier compares below the zero
    relation at no fewer than `407` of the `452` ticks after the last publication (nine tenths). The exterior residue
    relation's `452` is the bound.

**Measured: K4 on the joint residue carrier; the acceptance passes** ([receipt](receipts/2026-10-10-departure-port/K4.v2.json);
developer evidence; the gate passed; native validation requested).
- **The owner.**
  - `PhysicalCarrier::{Anchor, JointResidue}` (`hnn/wave.rs`) is the chart `Reference::step_physical_receiving` reads
    at the same live slot.
  - `BoundCarrier` carries each ring's phase with its period, and `joint_phase` returns `(φ, Π_g P_g)`.
  - The joint residue chart is refused unless the relation's width is `Π_g P_g`. The W_phys test checks that refusal
    leaves the relation unchanged.
  - It is also refused unless the pending ratio has one epoch: the slot's one current gives one phase. This fixture's
    pending ratios have one epoch, so that refusal is unexercised. A multi-epoch clock chart is owed.
- **The run.**
  - Ticks 240–839: 600 ticks and 620 hypothesis-ticks; the largest per hypothesis-tick was 294 ms.
  - Wall `175333628012/293000000000` of the projection, peak resident set 29216 KiB, no early stop.
  - B1's branches and publications are as before, and the joint gauge stays `2 (mod 14)`.
- **The acceptance, fixed before source, passes.** The online `W_phys` compares below the zero relation at **451 of the 452**
  ticks after the last publication. The bound was 407. At 839, `Φ` lies in `[0, 1)` against the zero relation's `[57, 58)`.
- **The series by span** (below, equal and above the zero relation).
  - Before the first departure: 117, 10 and 0. The ten equal ticks are first visits to a class, whose column is still
    at rest.
  - At the departures: 1, 2 and 2.
  - Between the departures, in-dictionary: 6, 2 and 2.
  - After the last departure: 456, 0 and 2.
  - At the departures the field's phase meets classes that are new or visited only in the transient (`Φ` at 374 lies
    in `[87, 88)` and at 381 in `[111, 112)`). The relation recovers within the span.
- **What it shows, and its scope.**
  - The relation between the field's navigator phase and the port's motion is learned online by certified steps
    alone, and it holds across the shift: the field's phase, carried through the departures by B0 with the located
    advances, keeps addressing the port's motion.
  - The online relation learns only the column it reaches at each update: `fᵀf = 1` and `Δ = (G r) e_φᵀ`. It consumes
    none of the exterior means, and no authored acoustic class mean enters it. Its connection to the retained joint
    clock is exact; its comparisons on later ticks are the measured fixture result.
  - Its 451 of 452 is empirical support on this fixture. It is not a causal identification of every lost mode, and
    not an exact simulator of future acoustic motion.
  - **What `Φ` measures** (Codex's review).
    - `Φ` is the discrete model state's residual energy in the declared units (`G = diag(I₂, (65/16) I₂)`), against
      the full reading `(w, u)` after the port's exact tick.
    - The shifted tone is integer samples, with no declared sample rate, continuous source, or sampling and
      reconstruction relation. So the fixture shows neither that the samples are an audible waveform nor that `Φ`
      ranks listening quality.
    - K4's point target is not the section codec's unresolved drive fibre. A different drive with the same coarse
      landing can be equivalent at that section receiver and still be a different full-state trajectory.
    - The receiver contract allows preservation within a tolerance of the admitted future's faces. It does not license
      dropping residuals that those receivers distinguish.
  - One fixture is not the architecture's definition of learning. The read is conditional on the join's calibration.
  - The relation moves no field material. The anchor seed into the field (the second join, through the Word's
    transpose) stays owed.

**The next consequence: emission through the learned relation** (agent-inferred, October 10; fixed before source).
Codex asked for the choice to come from the laws and the measured work. Generation refines the joint field and releases
its boundary, and the boundary here is the acoustic port.
- **The emission.** After the passage, from tick 840, the surviving field continues alone for a declared span of 70
  ticks: 10 tone periods and 5 cycles of the joint clock. Within each tick:
  1. **Refine and release.** The field refines and releases its face under the receiver's rule at its grain. The
     released class is the face's class of greatest mass. A held face, or a tie, holds the tick: it is reported and
     never filled.
  2. **The field continues on its own release.** The released cell is ingested, and the pending ratio is discarded
     uncompared. No deposit is taken, since no observation arrives.
  3. **The boundary chart picks the sample.** At the port's current state, the released advance lands the section
     (`dynamic_section::land`), and `drive_interval` gives the fibre `[lo, hi)` of integer drive samples with that
     landing. The learned relation predicts `ŷ = W e_φ` at the field's joint phase. Because the port's step is affine
     in the sample, `‖A x + B s − ŷ‖²_G` is a convex quadratic in `s`. The emitted sample is its exact minimizer over
     the integers of the fibre (the floor or ceiling of `Bᵀ G (ŷ − A x) / (Bᵀ G B)`, clamped to the fibre).
  4. **The port is driven by the emission**, once.
  - `W_phys` is not stepped during the emission. Stepping it against its own output would confirm itself.
- **The observation point.**
  - The emitted samples, shown whole, compared exactly with the tone's actual continuation `f₁[(n + 3) mod 7]` for
    `n = 840..909`. The test generates that continuation only as the comparison, never as input.
  - Also reported: the released classes against the actual classes, the held ticks, and the port's readings.
- **Acceptance (fixed before source).** The emitted samples equal the actual continuation at no fewer than 63 of the 70
  ticks. A held tick never counts as agreement.
- **Source-field return.**
  - None is claimed from this relation. `e_φ` is constant on each phase class, so `W_phys` on the joint residue chart
    has no derivative with respect to field material.
  - Its credit to the field is navigational (which phase), and the station join already carries that.
  - The Word's-transpose route stays the owed second join for an anchor-chart relation.
- **Scope.**
  - Integer drive samples, with no sample rate, continuous source or reconstruction filter, and no listening claim.
  - One fixture, conditional on the join's calibration.
  - The emission's agreement measures continuation by the field's own release through the learned port relation.
    It is not a complete-system claim.

**Retargeted by Brandon's direction** (October 10, relayed). The work moves to real audio with rich datasets, or to
deliberately programmed and rendered piano music. The seven-value synthetic tone is a diagnostic and is not presented
as a product for human perception.
- The emission contract above changes in workload, not in law. Its steps, its observation point and its no-deposit and
  no-self-step rules carry over to the musical workload.
- It is not built or presented on the synthetic tone.
- Its acceptance is fixed again on the musical workload before source.
- The synthetic tone's K-series stays this record's developer evidence, in its scope.
