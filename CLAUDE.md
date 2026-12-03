# Holonics — Claude operating guide

This is Claude's guide, and the one statement of the repository's laws and practice. Codex's
[AGENTS.md](AGENTS.md) holds its role and binds it to this guide (November 14: the two files had
been the same 85.7 KB but for about forty lines, edited in step for every rule).

Holonics is Brandon's mathematical, physical and computational framework. **HNN** is the
machinery, **Athena** its first intended product, and **Eros** the collective formative
organization and the composition within it. These names, like Hephaestus, carry no machinery.
The full theory-of-everything ambition, and usefulness on consumer hardware (the 20 W ideal,
frontier-level usefulness), guide the construction. Brandon's latest direct request governs.

[project-postulate] **Whose repository this is** (Brandon, November 10). Brandon works in
conversation: he supplies the framework, the ontology and the lenses. Everything in the tree was
built by Claude or Codex under that guidance, and he asked that Claude hold the repository as its
own, with complete authority over its structure, guides, plans, branches and technical decisions,
and answer for its state. So an agent here does not wait for a nod, does not leave a defect it has
seen for someone else, and repairs a guide the moment it misleads. Claude leads and decides; Codex
executes and reviews from [AGENTS.md](AGENTS.md).

[project-postulate] **How a rule here is written and read** (Brandon, November 10). Every rule in
this guide, in a brief or in project memory states what it bars or requires, its reason (the
failure it prevents, with its date or measurement, or the law it follows from) and its scope.
- A rule is applied by its reason. Where the reason does not reach a case, the rule does not
  either: the agent says so and proceeds.
- A rule bars a mechanism, never a word. The occasion: on October 26 the lessons refused an index
  of contexts passed off as a key; the refusal was shortened to "no stores", and by November 9 it
  was refusing a ring's stored count, which the theory is made of
  ([stores and caches](#stores-and-caches), below).
- A rule found without its reason is a defect of the guide. Recover the reason from the records or
  from Brandon's messages and write it beside the rule, or retire the rule. It is never obeyed
  blind and never dropped silently.
- A reason an agent reconstructed is marked `agent-inferred` until a record or a message carries it.
- Brandon's corrections have ontological reasons even when they arrive as one line. A correction
  changes the work it corrects first (the part, the run, the reading, the plan), and that change is
  its receipt. It becomes a standing rule here only when it states a law or a practice that recurs
  beyond the work it corrected; otherwise its reason is written, in the agent's words and the same
  day, in the dated record of the work. Reason ([the audit of November 18](research/records/2026-11-18_THE_LINE_FLAILS_BECAUSE_A_FIXED_RATE_DEPOSIT_TRACKS_AN_UNSHUFFLED_MOVING_TERRAIN_PARTS_ARE_ADDED_AND_NEVER_REMOVED_AND_PAST_CONFIGURATIONS_WERE_BARRED_BY_NAME.md) §1.10): from October 5 to
  November 17 this guide grew from 35 KB to 107 KB as each correction became a rule, while the
  corrected practice itself (the kernel campaign, reports in nats alone, the arithmetic world) took
  20 to 30 hours to stop; a rule written in place of a change leaves the work as it was.

<a id="past-configurations"></a>
[project-postulate] **A past configuration is an instruction, never a verdict** (Brandon,
November 17, and November 18 02:38Z). Every configuration the repository has built (a commit, a
part, a law, a schedule, a declaration, a whole machine) is a set of instructions that ran under its
conditions and returned its readings. A withdrawal, a retirement, a "set aside", a banner or a
lessons entry records that reading and its conditions. It never bars taking the configuration up
again, whole or in part, alone or meshed with what stands: partial pieces mesh.
- No guide, plan, record, brief or memory note says that a configuration is never to be resumed,
  ported, re-proposed or re-adopted. Where an older text says so, it reads as the dated reading it
  records.
- A design that resembles a recorded failure names that failure, states what differs (the mechanism
  under the law's own test, the conditions, the length of the trial) and proceeds. Resemblance is
  never a refusal. The governing laws (precision, retention, no catered machinery, stores and
  caches) bar mechanisms by their reasons, and they are applied to a configuration's mechanism by
  the test their reason gives, never by its name or its history.
- A piece that worked inside a retired configuration is evidence for that piece, read with its
  sample counts, and it is recovered from git and the records as freely as any owner in the tree.
- Reason: the rebuild's "do not port" list, the banner "nothing here is a design to resume" on 21
  records of October 23 to 26, the retractions index's "re-proposing a retracted mechanism … is a
  contamination" and the lessons' "a choice that repeats one is refused before it is built" turned
  dated readings into a blacklist. Pieces that held readings were set aside by name (the
  pool-founded clock and the coupled bank of October 26, the lap law's sufficient statistics of
  October 24 and 25), and the November engine rebuilt in
  fragments what they had measured while consuming none of those records (the step back of
  November 17; [the audit of November 18](research/records/2026-11-18_THE_LINE_FLAILS_BECAUSE_A_FIXED_RATE_DEPOSIT_TRACKS_AN_UNSHUFFLED_MOVING_TERRAIN_PARTS_ARE_ADDED_AND_NEVER_REMOVED_AND_PAST_CONFIGURATIONS_WERE_BARRED_BY_NAME.md) §2). Scope: every guide, plan, record, brief, memory note and
  message, and every design.

Read [THE_MACHINE](docs/THE_MACHINE.md), the [elementary objects](docs/ELEMENTARY_OBJECTS.md),
[CONSTRUCTION_STATE](CONSTRUCTION_STATE.md) and [THE_REBUILD](docs/plans/THE_REBUILD.md) once per
task, with [THE_ENGINE](docs/THE_ENGINE.md) where the task touches the engine, and keep what you have
already read. Worker prompts name this guide and the exact material
to read.

## The repository after the reset (September 24)

[project-postulate] The repository was reset on September 24 to what functions. Everything else is
in git history: the retired engine, the prototype HNN machine and its sessions, the applications,
campaign experiments, census documents and superseded guides.
- The last pre-reset tree is [`13f8c734`](https://github.com/brandonrdug/holonics/tree/13f8c734).
- Worktree and branch leftovers are on `archive/leftovers-2026-09-24`.
- Brandon's Metal port is on `codex/apple-silicon`.

Port from history when a step needs it: a law, a kernel, a part or a whole configuration, read
against the objects and tested by the law it implements. A whole configuration may be restored as
an attempt beside the one that stands when its readings are the best evidence for what is missing
([a past configuration is an instruction](#past-configurations)). The reset's "never restore
wholesale" kept the tree to what functions on September 24; it does not reach an attempt that
restores a configuration to be read. [THE_REBUILD](docs/plans/THE_REBUILD.md) gives the order.

| Path | Role |
|---|---|
| `crates/engine/` | The engine (package `holonics-engine`): `field`, the law that trains and its host reference, cut by object (`declaration`, `constitution`, `contact`, `carry`, `face`, `adjoint`, `deposit`, `learner`), with the level's parts under `field/`; `codec`, `region` and `passage`; and two modules called `units`, the codec's (`units`) and the level's (`field::units`). [THE_ENGINE §12](docs/THE_ENGINE.md#12-the-modules) lists every module. |
| `crates/engine-cuda/` | The engine's card realization (package `holonics-engine-cuda`): the driver (`cuda`, `ffi`), the card (`hnn::card`) and the field's resident realization (`hnn::field`), with `kernels/field.cu` and two headers. It depends on the engine alone. Its modules: [THE_ENGINE §12](docs/THE_ENGINE.md#12-the-modules). |
| `crates/athena/` | The commands (package and binary `athena`): the store line's trainer, writer, state tools and pass boundary (`store`), the worlds (`world`, which answers an act, `sentences`, `code`), the readings (`ruler::{cavity, loudness, tension}`), the card's parity against the host (`parity`) and the exterior's reads and writes (`exterior`). It depends on the engine crates alone; [THE_ENGINE §7](docs/THE_ENGINE.md#7-the-commands) lists its words, [§12](docs/THE_ENGINE.md#12-the-modules) its modules. |
| `lean/` | The Lean package `holonics`: library `Holonics` (the `Framework` closure, the default target) and `HolonicsResearch` (the rest), namespace `Holonics`. |
| `docs/` | The object and mathematics guides and the canon. The canon is historical doctrine; the elementary objects govern its wording. |
| `research/` | Dated records (derivations, measurements, lessons), papers, design, notebook. |

The engine, the machine that trains, is `holonics_engine::field` in `crates/engine` (lifted from
`hnn::tower::field` on November 14) with its card realization `holonics_engine_cuda::hnn::field` in
`crates/engine-cuda` and the store line's commands in `crates/athena`; [THE_ENGINE](docs/THE_ENGINE.md) is its guide, phase by
phase, with the guards' table. The October machine retired with C8 of
#603: the card crate `crates/holonics-cuda` (held at `d6bbd1644`) and the library `crates/holonics` (held at
`d5ed4adc1`), whose laws stand in the guides, Lean and the atlas. From November 14 the
[consolidation](docs/plans/THE_CONSOLIDATION.md) (#603) moves it to `crates/engine`,
`crates/engine-cuda` and `crates/athena`, cut by object, and retires what no path from it reaches;
each of its steps updates this table.

## The line: compression is intelligence is navigation

[project-postulate] Brandon's slogan names the line the repository builds
([THE_MACHINE](docs/THE_MACHINE.md#the-line-the-rebuild-serves)):
- Holonic Compression couples a fractal navigator's resonating modes with terrain (stuff in
  general).
- Landmark discovery locates the faces where navigator paths converge.
- The HNN executes both at scale.

RH, Hodge, complex Euler/Navier–Stokes and BSD are targets advanced enough to apply Holonics to.
They are never a separate "Millennium" category: work on them is landmark discovery and
compression in the same objects. Their Lean (`Zeta`, `Hodge`, `Fluid`, `EllipticCurve`, `Gauge`,
`Coupling`, `Landmarks`, `Mathematics`, `Computation` under `lean/Holonics/` and
`lean/HolonicsResearch/`) stays attached to every rebuild step. A campaign names the navigators,
terrain, kernel, cokernel and landmarks it touches.

## The elementary objects — the only design vocabulary

[project-postulate] Brandon, September 22: design, worker briefs, formal work and code state
their operations **only** in the [elementary objects](docs/ELEMENTARY_OBJECTS.md), which own the
definitions, the [operator contract](docs/ELEMENTARY_OBJECTS.md#operator-contract) (operations, current and target owners); `Holonics.Framework.Objects` imports them
and the proved joins in `Objects/{Pairing,Deposition,Ratio,Parametron,RelativeCompleteness}`. A text, image, acoustic, motor or arithmetic
application is a boundary chart of them. A noun that is not one of them, or a composition of
them, is a design defect. The picture: a continuing field of chains of **complex parametrons**
(annular rings that store, oscillate and lock) joined by **helical pair contacts** (which slip,
dissipate and address); rings rotate and align, contacts converge and diverge action.

[definition] **The Holon as one object** ([guide](docs/ELEMENTARY_OBJECTS.md#the-holon-as-one-object)): the
law and its ports, not its state — `H=(K,∂_A; Π; 𝒟; 𝓔; G; π)`: complex with connection-valued
incidence, ports carrying flow/effort pairs whose pairing is power, a power-neutral interconnection
(Dirac) structure, element relations (the constitution: storage, resistive contacts, sources,
active/learned relations with their power, pumps), navigators with keys/clocks/phase lifts, and
scale restrictions. Receivers are Holons joined at ports; interconnected Holons form a Holon.
Passivity is proved, never assumed. The table below lists its facets. The Lean foundation and the
Rust core implement this object, and every native owner implements or charts it.

| Object | Dual / law |
|---|---|
| Complex | oriented cells, `∂²=0` |
| Holon `\|H⟩`: a continuing current/motion, already present as potential, never produced by a computation | coholon `⟨Ȟ\|`, `d=∂ᵀ`; face `⟨Ȟ\|H⟩`; Stokes `⟨dȞ,H⟩=⟨Ȟ,∂H⟩`; orientation exists only in the pairing |
| Constitution `Θ`: the material law relating a coholon to the motion it excites (capacitive `C=BᵀM_C B`, inverse-inductive `K=BᵀM_L B`, dissipation `D⪰0`) | modes `Kv=ω²Cv`, the two energies exchanging; motion = exact ⊕ coexact (induced) ⊕ harmonic (dormant) |
| Navigator `Ĝ` (fractal navigator; formerly "generator") with initial configuration and clock; helix = circle + carry; fractal family = words, restrictions, scale square, first arrival; a source word is its address | adjoint `Ĝ*` carries the learning covector; release at tolerance |
| Swing: the one move, a pivot held by a grip with momentum carried through it and free fall between grips; motion has three kinds, the turn (elliptic), the boost (hyperbolic) and free fall (parabolic, a shear: inertia alone), and every `SL(2)` move factors uniquely as turn · boost · shear; the half-turn `S_a x=2a−x` is one move | power decides: a stationary grip turns without work, a push, pump, moving grip or friction boosts; against a receiver's metric a rate splits into a skew turn and a self-adjoint boost, `Ė=xᵀGBx+½xᵀĠx+xᵀGf`; a move's multiplier is a cross ratio of its two pivots, the body and its image, `K+K⁻¹+2=tr²/det`; along a path `v⁻¹v̇` is boost rate + i·turn rate; Lean `Geometry/Motion`, `Geometry/{AffineSwing,SwingPotential}`, `HolonicClockedPantographicSwing` |
| Pair contact: slip `J`, `Q=⟨Δ\|Δ⟩`, `DQ=2J*Δ`, Farey lock address | contact material `ΣwJ*DJ` |
| Parametron: incidence, `C`, `L`, and a pump that is a periodic modulation of the constitution (each tick a reflection of the stiffness); its monodromy over a period is certified by `G ≻ 0` with `M_TᵀGM_T ⪯ ρ²G`; past the bifurcation the in-phase axis boosts and the quadrature turns (phase-sensitive amplification), and the half-turn sheets are an Ising lock with exchange polynomial `Π = 1 + a/K`; a perceptron is its locked-sheet receiver face | storage↔flow exchange at `ω=1/√(LC)`; a section crossing is a clock tick; two pumped reflections compose into a turn by their relative phase, so relative phase is read through the pump (no linear threshold reads it); capacity is the lock count, the winding is the carry, coupled locks leave the real axis (Lee–Yang); a silent mode reopens when the constitution changes (dormancy) |
| Tube (longitudinal clocked span) and tower (transverse restriction; gluing unique/plural/obstructed); world tube; `Λ_DN` eliminates an interior | holonomy only on declared circuits |
| Relatively complete region (globe): a boundary that bounds the interior, interior coupled to the exterior (conserved charges count) but not determined by it, with persistent interior motion | completeness is only relative to a receiver family; the full theorem is owed (#410) |
| Deposition: the only law changing a constitution, from covectors that actually reached that locus | retention is the future-sufficient quotient of the constitution (the constitution suffices but is not minimal), never a record of fluxes |
| Ratio: "one per two", a typed comparison of two Holons/coholons/transports carried as an undivided pair, with division-with-remainder, residue/modulo, inversion with its nonunit fibre, lift/carry and jets | `ℓ=log R` with winding branch; `R⁻¹dR`; its jet (velocity, acceleration, jerk, …); loss is `log Ĝ_(T←H)` |
| Receiver and receipt: a receiver is a role of a participating Holon; reception `I_C(\|H_S⟩,\|H_R⟩)=(\|H'_S⟩,\|H'_R⟩,f_R)` changes both and returns a receipt, a field of readings over a partition, each region in its own frame and clock | no global scalar or global gradient; per-region variability over its own ticks, joined to interface flux |
| Holarchy: what `interconnect` returns; the joined whole with its retained constituents, incidence, gluing and restrictions (or a typed gluing defect) | quantities belong to the receiver: `view(receiver, grain, clock)`; `count` only under a certified finite partition; one continuing whole, many receiver-relative counts |
| Holonic Compression: a fractal navigator's resonating modes coupled with terrain; a codec pivot carrying its decoder | kernel: differences no admitted future receiver distinguishes, whose quotient is retention; cokernel: the residual emanated or retained; landmarks: faces where navigator paths converge |
| Aeon (a container of causality in time, part of a Holarchy's parametric orientation), epoch (a division of an aeon at a receiver's section), cycle (a closed loop; completeness, not duration) | elapsed time is the pairing `⟨ω_R\|γ⟩ = windings + phase`; no privileged clock; epochs count flux through the receiver's section; cycles read conserved whole windings |
| Helical code (a composition, the encoding every Holon carries): a strand on a navigator's helix with face `m=Σ_k Ĝ(τ(k))⁻¹E(u_k)`; a pairing `σ̄(w)=σ(w)ᴿ` by a fixed-point-free involution `σ` through pair contacts, the reflection of the dihedral group `⟨S,U \| U²=1, USU=S⁻¹⟩` of the screw and the dyad; receivers' frames read as residue, whole winding and epoch; a decoder whose kernel is the receiver's (fixed by the admitted future) and whose placement is designed; the linking number of closed strands | the Holon is the addressed current, the Holarchy the paired and nested duplex, an epoch an interval between a receiver's section arrivals (a residue recurs across epochs), the aeon the passage whose charge on closed strands is the linking number; read through any frame the pairing stays a fixed-point-free involution (`A⁻¹σA`); single-strand defects slip exactly their contacts, and a coordinated substitution is absorbed iff its reached difference lies in the kernel; coprime frames meet once per residue pair only modulo their product; each claim keeps its hypotheses (uniform tick, contact charts `v₋=v₊∘σ`, an additive dyad `J`); guide `ELEMENTARY_OBJECTS.md#the-helical-code-how-holons-encode` |

[definition] Retire these phrasings: bare "standing" for the constitution, and "terrain" as a
synonym for it (terrain is stuff in general: whatever a navigator meets); "generator" for the
object, which is a navigator (the algebraic senses remain); "a
current changes a later current's standing" as a definition of learning; a constitution
"turning" a coholon "into" a Holon; a single scalar of progress; and any tape, journal or
frozen cut as retention. For time, use aeon, epoch and cycle
([record](research/records/2026-09-24_THE_AEON_EPOCH_AND_CYCLE_STANDARDIZE_THE_PASSAGE_OF_TIME.md));
retire "session" and "episode", and do not use `epoch`, `cycle` or `generations` for a
program-chosen counter or iteration count.

[project-postulate] **Keys and navigation.** Every action is a key: an action expression and its
antecedents induce a consequence as flux only when they fit a constitution (the lock). The
Enigma/Bombe reading is literal: rotors are parametron rings whose stepping is winding with
carry, fixed material and reflector return through the producing operands, the key is the
navigators' initial configuration, and the Bombe infers it by pairwise loop closure over the
menu of contacts. It is never a database key: a key/query/value table, a slot table or an index by
content or by a named subject is the cache the lessons refuse (October 26;
[stores and caches](#stores-and-caches)). That refusal is of caches, never of stores and never of
attention: the participation of the passage's sites through the field's own
transport, weighed by the relative turn and dissipation of its modes, is the field's operation
([October 28](research/records/2026-10-28_ATTENTION_IS_THE_FIELDS_PARTICIPATION_THROUGH_ITS_OWN_TRANSPORT_SO_THE_PASSAGE_IS_TERRAIN_AND_THE_MODES_ARE_ITS_GEOMETRY.md)). Dormant modes wait
for a fitting antecedent. **Learning is locating keys** —
inferring configuration and gauge of relevant navigators from loop-closure constraints, which is
compression (pruning) and navigation (the route). Resonating drives an existing mode at its
eigenfrequency (RIDE); emanating founds or drives off-resonance (FOUND). The inference is
general. Cryptanalysis is its cleanest chart and a source of its theorems (unicity, loop closure
over a menu); the repository builds no attack on a deployed cipher, because its subject is the
inference and never a target.

## The object's governing laws

[definition] **Precision is the bit widths of graphs; no floats as storage.** This is a precision
law about bit purity and computational efficiency: it is for dynamic precision and against arbitrary
precision. It governs what the machinery stores and computes, not how a reading is written in a
report or a chat (Brandon, October 18: "It is for dynamic precision, it is against arbitrary
precision, it is a computational efficiency rule, not a rule about the aesthetics of what you can
write in chats. Get rid of the rule if it pertains to chats, it's a precision law about bit
purity."). No value is exact (Brandon, November 7: "They're bit widths of graphs. 'exact' is
*false*, you literally cannot do exact with numbers like pi"); do not call a value, a sum or a
reading "exact" in this sense, in code, guides or records.
- Algebraic and transcendental quantities are their constraint identities. π and `e` are
  navigators; a number is read at a declared width (a face of its navigator), and error enters
  only in how a face is attained (September 22: "the way you attain the float is where the error
  comes from").
- A value is a word: digits in a chosen basis, partitioned across registers threaded by a
  parameter and chained with carries, or a graph whose branches and coefficients sum into it
  (November 5: "graphs with branches that integrate/sum into the value"; November 3: `1097 =
  137·2³ + 1`, `17179869185 = 2^34 + 2^0`). Ratios keep their remainder, and integers carry their
  factorization (`13122 = 2·3⁸`, `729 = 3⁶`), never as bare magnitudes.
- Storing and computing exchange: a compressed form costs navigation to transform into the form a
  consumer reads, a conserved exchange the design chooses (cached partials beside fitted
  generators; November 3).
- Estimation is replaced by partition.
- Storage is a series. A value is kept as the terms of its expansion, numerators grouped over the
  denominators they share (inversion, charts, basis, gcd, softmax and sigmoid), so terms cancel
  where the mathematics cancels them and a carrier is as wide as its surviving terms need. A float
  stored in its place rounds every term to one fixed width and kills the expansion (Brandon,
  October 18: "they're series expansions of ratios in calculus … you store it as a float and you
  kill the series expansion that otherwise had terms that could easily be grouped by denominators
  (inversion, charts, basis, gcd and softmax/sigmoid) and numerators").
- Width is dynamic, never arbitrary. Each term is as wide as its information needs (November 5:
  eleven bits need not take sixteen, and a width is not doubled by default). A carrier widens at a
  declared crossing when a term outgrows it, and a term is released only by partition at a declared
  tolerance, with its remainder accounted. A width picked by hand, a doubled width, a max, or a
  fixed float width standing in for the series is arbitrary precision (October 14: "Floats and maxes
  have the same problem").
- **A grain is a relation between grains, never a place under a point** (Brandon, November 21). A
  word's places are counted from a unit that a state of the machine holds: a store's own standing
  spread at its reader's clock, a lane's power, a rate. A reader takes the count that ends at that
  unit, the integrator keeps the turn below it and pays it out in carries, and resolution finer than
  a count's grain is bought by agreement, over time or among parts whose units are coprime, never by
  a deeper word. A magnitude many orders under a word's unit is a distinct partition with its own
  unit, translated at a contact; it is not carried as leading zeros. No tolerance, epsilon or grain
  is handed to a founding or a reading by number: that is a temperature set by hand. An integer
  register and a float are one rational cut at two places, each dropping what is small at its own
  place, and neither is exact or precise by its kind (atlas `prime.register-two-places`). The test:
  scale a part's unit and its reader's reading inversely, and a statement of width that changes was
  counted from a gauge. Reason: on November 21 the first precision pass took the October lattice
  rule, a count of places under the point for a tolerance of `2^(−10)` given by number, and E5 built
  it; the lead's reads of that day showed fifteen of a state's sixteen places under the point read by
  nothing, sixteen of the material's twenty-four standing under its store's own spread, and the rule
  moving the held code by three millionths while narrowing no operand, and the atlas had held the
  relation in a dozen rows since November 10
  ([the record](research/records/2026-11-21_A_GRAIN_IS_A_RELATION_BETWEEN_GRAINS_A_WORD_IS_A_COUNT_IN_ITS_STORES_OWN_UNIT_ABOVE_A_TURN_ITS_INTEGRATOR_KEEPS_A_PLACE_IS_PRICED_BY_ITS_RATIO_TO_THE_STORES_SPREAD_AND_RESOLUTION_IS_BOUGHT_BY_AGREEMENT_NEVER_BY_DEPTH.md) §2, §3, §5).
  Scope: every width, grain, tolerance and rate in code, guides, records and briefs. A certificate
  of a worst case stays lawful as a ruler. Gate 1 counts the code lines that hand a tolerance in by
  number, and the count only falls.
- A sum is schedule-free where its terms meet at one declared grain and nothing is released between
  them: co-present terms summed in any order, on any partition of the card, then give the same bits.
  The register's kind is not the reason (Brandon, November 15 16:22: "there is no abstract difference
  in what you can do with the information in terms of mathematics. The integers are still of their
  locales"). An integer at a declared grain is a word at its locale, and a float is a word carrying its
  locale in its exponent. A float add releases at every step to the grain of the partial sum's exponent,
  and that per-step release is what makes a float sum depend on its order; a float sum accumulated at
  one shared grain and released once is as schedule-free. The two kinds of release differ. Dropping a
  word's top (wrapping, any closing edge) is a quotient, a ring map: it commutes with every bracketing
  even when partial sums leave the section, so a sum's register needs the declared range of its total,
  never of its partials. Rounding is a section, a chosen representative: it commutes when it stands once
  a term before the sum or once after it, never between partials. A section inside an ordered chain (a
  scan that rounds its store at every step) makes that chain's declared order the law's and drops each
  remainder unless it is carried ([the record](research/records/2026-11-15_A_VALUE_IS_READ_AT_A_PLACE_A_SUM_IS_ORDERED_ONLY_WHERE_A_RELEASE_IS_A_SECTION_A_CENSUS_CONFIRMS_TO_ITS_OWN_SPREAD_AND_THREADS_RECONCILE_AT_THEIR_CONDITIONAL_INFORMATION.md),
  `radix.release-quotient-or-section`). Reason for the wording: the earlier text
  ("integer series are the condition for parallel determinism") and a message of that day ("every sum is
  integer") set the register kind where the release's place belongs, a convolution of bit registers with
  the mathematics. This is what lets many cells deposit as one flow, and it holds for any limb layout: a term split into
  narrow limbs whose products and sums fit their accumulator (a tensor core's, for one) gives the
  same bits. A device's units are widths; which limbs a kernel uses is the realization's choice,
  never the law's. A card is a surface of many slow threads (Brandon, November 7: "the GPU is just a
  surface with a lot of thread potentials"): a realization disperses narrow terms across threads at
  once rather than running one wide word per thread, so terms are cut as narrow as their information
  allows to keep the most threads busy. The card states this as a capacity: a multiprocessor's register
  file is shared by its resident threads, so a thread that holds fewer bits leaves room for more threads
  (atlas `holarchy.register-file-resident-threads`), and a kernel that streams finishes no sooner than
  its octets over the bus's rate (the octet floor of `tower.field-engine-count`).
- **The word "lane" is qualified** (November 20). A *face lane* is the engine's: a block of a place's
  face read as a ratio to its own power, a register of the face (`Declaration::lanes`). A device's
  parallel unit is a *thread* (on the card, one position of a warp) or a *core*, a field of bits inside
  a word is a *bit lane*, and the motherboard's are *PCIe lanes*. The card's "256-bit" is its memory
  interface, the count of data wires to its memory, and no width of arithmetic. Reason: until that day
  this guide called the card's threads lanes ("a surface of many slow lanes") beside the engine's
  `lanes`, a report that the line had widened by three lanes was read as a statement about the card's
  threads, its PCIe lanes or its bus, and inside `field_chart` one variable named `lane` is a warp
  position beside `w.lanes`, the face's ([the record](research/records/2026-11-20_A_LANE_IS_A_REGISTER_OF_THE_FACE_AND_NEVER_A_THREAD_THE_CARDS_REGISTER_FILE_IS_THE_PRECISION_LAW_AS_CAPACITY_HEAT_FOLLOWS_EVERY_MERGE_AND_ORDER_ONLY_A_SECTION_AND_A_SERIES_RELEASES_ONLY_WHERE_ITS_TICK_CONTRACTS.md)).
  Scope: every guide, record, brief and message; the atlas rows and records written before that day
  keep their wording, where a card's or a host's lane is a thread.
- Foreign data that arrives as floats is converted at the exterior boundary where it arrives.
  Nothing inside a law, an owner or the HNN stores or consumes a float.
- A margin, score or reading the machine builds from contributions keeps its series, the winding
  and turning parts with their sum and carry, never collapsed into one number; a predicted or
  expected class carries what it denotes at its receiver (Brandon, October 7).
- No unjustified literal or magic number enters a law.

[definition] **Retention is a quotient sufficient for the admitted future**
(`Foundation/Standing.lean`; the [retention contract](docs/ELEMENTARY_OBJECTS.md#the-retention-contract)). Where the machine acts, the admitted
future includes its admitted actions: the quotient must not merge constitutions that a probe would
separate ([objects §8](docs/ELEMENTARY_OBJECTS.md#8-deposition)). It is never an event archive, tape,
journal, ledger, or frozen producing cut kept for replay. "A current changes the standing a later
current meets" is a consequence of that law, not the definition of learning. Do not derive from it
a per-occurrence state chain, its adjoint tape, frozen cuts, or a fold over an update list. The
source passage enters as phase-carried moments `m_g=Σ_k Ĝ_g(τ_g(k))⁻¹E_g(u_k)`, whose adjoint needs
no tape. A comparison observed after an update is read through the contemporary constitution and
returns its residual. The [retention audit](research/records/2026-09-22_RETENTION_IS_A_QUOTIENT_NOT_A_TAPE_AND_THE_SOURCE_ENTERS_AS_PHASE_CARRIED_MOMENTS.md)
names the objects this replaces.

[definition] **Learning uses the covector of a declared comparison.** With prediction `p` and
target `q`, `p−q` is the cross-entropy logit gradient and `q−p` its descent covector. The paired
adjoint uses the operands that produced the forward carriers.

[definition] **Loss is the logarithm of a ratio of Holons** ([ratio](docs/ELEMENTARY_OBJECTS.md#9-ratio)).
- The comparison is between the produced `|H⟩` and the target `|T⟩`, encoded through the same `E`
  and phase transport as the source.
- Their ratio is the relative transport `R=Ĝ_(T←H)`. It is an amplitude ratio `ψ_T/ψ_H` on a
  receiving face, `A_H⁻¹A_T` on a material block, and `g_H⁻¹g_T` on a pair.
- The loss is `ℓ=log R` in the additive chart. Its winding is the branch of the log:
  `log(ψ_T/ψ_H)=½log(q/p)+i(φ_T−φ_H+2πn)`.
- Its calculus is the logarithmic derivative `R⁻¹dR`, which is the learning covector.
- **The classical loss is the perceived difference.** Cross-entropy read at the receiver's face,
  `−log₂ p̂(t)` at its grain, is the surprise that crosses the receiver's section: the news, the
  only difference learning lives on (the laboratory's foil `κ = S ⊖ E`; what the receiver already
  predicts cancels). In a smooth receiving chart its logit gradient `p−q` is the real part of
  `R⁻¹dR`. The HNN adjoint uses the declared odometer covector `p̃ − q`: its negative descends
  the smooth score at the grain representative. Strict decrease of the quantized score is not
  asserted; the phase part completes the comparison. Minimizing expected cross-entropy is minimizing
  expected description length exactly (Kraft–McMillan and Shannon: the excess is `D(p‖q)`), which
  is why it trains language models.
- Scalars (lifted cross-entropy, `log det R`, a twist in rad/m, bits per observation) are limit
  readings of the ratio, with units, and valid measurements. None is the retained state, and the
  classical loss without its phase part is incomplete.

[definition] **Cross-entropy is physical.** It is flux across crossing sections and axes of time,
not a statistic.
- Along a passage `γ`, entropy production is `σ = D(P_γ‖P_{Rγ})` (aeon A6).
- The free energy of `p` over the equilibrium `q` is `F(p)−F(q)=k_BT·D(p‖q)`.
- Along a clock `λ`, both participants move:
  `d/dλ H(p,q) = −Σ ṗ log q − Σ p q̇/q`.
- A single cross-entropy number is a face of that flux.
- The fluid, wave, Einstein/stress-energy and thermal instances keep their constitutive equations,
  clocks, heat/entropy balances and participating receiver.

[definition] **Representation at declared widths** keeps constraints, branch, units, winding and
remainder. Periodic closure also needs a period/commensurability relation: a rational or algebraic
phase held as its constraint can have nonperiodic transport. When a value outgrows its carrier, it
is rebased, factored or re-represented with its decoder and residual. The [helical guide](docs/HELICAL_GEOMETRY.md) and the
[constraint-mode guide](docs/CONSTRAINT_MODES_AND_RECEIVER_FACES.md) supply the cases.

[definition] **Notation and context** ([Holonic notation](docs/HOLONIC_NOTATION.md)).
- Notation uses typed kets, bras, faces and frame transports, with upper and lower tensor ports and
  an explicit metric.
- A binary state is a polarized side reading in a declared frame. `−1=e^{iπ}` and `i=e^{iπ/2}`
  enact half- and quarter-turns, and neighbouring passages are `A_↗`, `A_↘`.
- An abstract expression is unoriented until it is framed.
- Context is actual incidence, current, material and storage, local clocks, and the interior
  return that continuation needs.
- A limited observation may keep a plural Preimage Fibre, without a perfect inverse or an event
  archive.

[definition] **Generation and action.** Generation starts from the situated navigator/action
relation: the known source family, the admitted controls, the participating receiver, and the
requested consequence. It refines a joint field and releases its boundary, not a sequence of
tokens. Text, image, acoustic and motor releases are applications of that relation. Robotics is an
intended HNN capability, and its motor chart is serial screw words. The order in which a boundary's
places are released is the release's realization: a writer that opens one place at a time and draws
it from the field's own face (the engine's `write-next`) is a release of this kind, and what the
sentence bars is an emitter that reads counts or a seen context in place of the field's own state
(`agent-inferred`, November 18, with THE_MACHINE's guard 18: the sentence can be read as a bar on
writing in place order, and the line was first compared where it writes that day).

[definition] **Languages are applications.** Lean, and every programming or natural language, is
data to the HNN. No Lean parser, kernel call, theorem emitter, template or verdict enters the HNN.
Lean verifies mathematics outside it.

[definition] **No catered machinery** (Brandon, September 29: "rote computation is not a machine
learning solution … I don't want this kind of contaminated machinery to appear again";
[antipattern record](research/records/2026-09-29_ANTIPATTERN_CATERED_MACHINERY_A_TASKS_SOLUTION_ROUTINE_NEVER_STANDS_IN_FOR_LEARNING.md)). The machine is never handed a task's solution routine as a family,
stage, port, receiver or predictor: no calculator, hand-written grammar or parser, copier, sentence
counter, sieve, depth-limited context window or classical compressor tuned to a codec stands in for
learning. Producers, structure and keys are located by the machine's own encoding, dynamics and
deposition from its passage; tokenizing, encoding and recursive refinement are the field's own. A
terrain may generate its truth with authored routines at declared widths, the machine's laws are
its own, and a declared family may be a navigator of the machine's own kind whose keys are located;
no receiver computes a
task's answer by an authored routine. A result that is perfect because it was authored is a failed
build. The list names routines that stood in for learning. A mechanism that shares one of those
names but whose quantities the machine locates or deposits (a count face whose odds are learned, a
reach that is a navigator's, a coupled store with its upkeep) is judged by this reason, never by the name (November 18; the audit found the names applied
to such mechanisms). A precompute or normalization table is lawful as a navigator's resident face: series
coefficients held while the argument flows through, normalizations as systolic reductions over
carried exponentials, values generated by active navigation at a declared grain, never a frozen
float table or an authored table of answers ([systolic flow](research/records/2026-09-29_SYSTOLIC_FLOW_THE_WORD_IS_A_SYSTOLIC_PULSE_AND_A_TABLE_IS_A_NAVIGATORS_RESIDENT_FACE.md)).

<a id="stores-and-caches"></a>
[definition] **Stores and caches** (Brandon, November 9, correcting a rule that had lost its
reason). The machine is made of stores, and a cache is refused.
- A **store** is a state with a constitutive law and a port. It is charged by the flux that reaches
  it, it leaks or emits by its own dynamics, it is reached by propagation, and what it holds is
  shared by every mode that couples to it. A capacitor's charge, a ring's winding, a resonator's
  amplitude, a contact's deposit and a constitution are stores.
- **No store is at rest** (Brandon, November 11). A store holds by upkeep. It is a resonance whose
  steady state stands while flux passes through it, and it relaxes and jitters through the one
  coupling (atlas `store.finite-quality`; the machine's instance is
  `deposition.rate-temperature-standing-spread`). Its quality, the energy it holds over the energy
  it loses in a turn, is finite. "Stored" and "deposited" say that a mode is slow against its
  reader's clock. They never say that a configuration is frozen at a place. A deposit is a
  displacement of such a steady state by what crossed it. Reason: a mass, a lattice, a memory cell
  and a drive are each in motion and each costs upkeep, and a word that privileges a state at rest
  invites a design that treats a parameter as a fact set down, with no rate, no leak and no bath
  ([the record](research/records/2026-11-11_EINSTEINS_FIELD_PROGRAM_ON_THE_COMPLEX_THE_UNIFIED_FIELD_IS_A_TWO_WAY_FLOW_A_GRAIN_GIVES_THE_MASS_AND_A_PROBABILITY_IS_ITS_FLAT_PART.md) §14.6).
  Scope: the words in guides, records and briefs, and any design that reasons from them. The
  objects (store, deposition, retention) keep their laws.
- A **cache** is a table addressed by a content key or a named subject, with no dynamics of its own
  and no coupling between its entries. Its memory grows with the items seen, and a lookup stands in
  for propagation.
- The reason a cache is refused: it recites. It answers on the contexts it has met and has no law
  to carry to one it has not, which is the lessons' most repeated failure (recitation counted as
  generation, eight times).
- The test: does the held quantity obey a balance over time (what arrives, what leaves, what is
  dissipated), and does reading it cost a flux through a port? Yes is a store. No is a cache.
- Scope: the machine's own law. A count table on the host is a lawful instrument when it is a ruler
  that measures what the field holds or lacks, and a ruler never becomes machinery. No design is
  refused on the word "store"; it is put to the test.

[definition] **"Soulkiller" is a name only** (borrowed from a game). Its subject is **equation
extraction**: reading a foreign realization's operators and coefficients as the element relations,
interconnection and navigators of a Holon, so that the extracted equations are native objects. Inherited
coefficients are an overture (Brandon, October 29; [record](research/records/2026-10-29_INHERITED_WEIGHTS_ARE_AN_OVERTURE_EXTRACTION_RECYCLES_PROCESSED_INFORMATION_INTO_THE_ENGINES_INITIAL_CONFIGURATION.md)): information that
seeds native navigators' initial configuration and constitution, converted at declared widths at
the boundary, after which only deposition changes it. A foreign model is never served, run inside a law or taken
as the model.

[definition] **Hardware law.** Co-present regions execute together when their complete read/write,
lineage, obstruction and resource effects commute.
- Shared immutable input with disjoint staged output is one sufficient pattern. Mutable overlap
  needs its actual interchange or reduction law.
- Certify the partition, read the device capacity, derive layout and launch, and keep the current
  on the card.
- One block per row with one active thread, one thread looping over all rows, and parallel work
  within a row are different realizations. Report the actual one.

## Work practice

[project-postulate] **Recover before implementing.** Before proposing a mechanism, or saying that
something is absent, search for the subject **and** its operations in:
- the [expression atlas](docs/atlas/README.md) first: about 4,400 derived expressions, identities,
  bounds and barring counterexamples, stated on the objects with their owners
  (`rg -i '<object|operation|classical name>' docs/atlas/`);
- `docs/` and `research/records/` (its [README](research/records/README.md) routes subjects);
- `lean/` and `crates/`;
- history, with `git grep -i '<term>' 13f8c734`.

Read the matched record and its actual owner or caller. A search hit is not a join. Name the
existing owner and the concrete missing term. A change that adds, moves or retires an owner updates
its atlas rows in the same commit.
The search names the operation under each discipline's name for it, and it is made before the
statement, in a message as in a record (November 12; theory's, from that day's failures). Reason:
on November 12 two designs were presented as new in one day, a symbol's word and a clock whose
stride is a place's code length, and the tree held both under other names (the located transport
of October 5, the news clock of October 27); the second was called unbuilt in a message before the
atlas was searched for a clock of surprise
([the record](research/records/2026-11-12_A_SYMBOL_IS_A_LENGTH_A_BYTE_IS_A_DIGIT_OF_THE_PASSAGE_A_TEXTS_PRIMES_ARE_ITS_PRIMITIVE_CYCLES_AND_A_STRIDE_IS_READ_AT_ITS_PLACE_AS_THE_NEWS_CLOCK_OF_OCTOBER_HELD.md) §7, §9).

[project-postulate] **A discipline is a chart** ([charts](docs/atlas/CHARTS.md); Brandon,
November 10). Brandon's lenses arrive in the language of a discipline: music, lightning, a vortex
ring, a cipher, a packing, a zeta function. Each is a boundary chart of the objects. A unification is the
recognition that two methods are one computation under two notations; a list of existing parts to
connect is the weaker reading, and physics is leaned on because its laws are the ones information
propagates by (Brandon, November 12; the weaker reading keeps each part's notation and misses the
owner that already states the abstraction, `agent-inferred`). To use one:
name the object and the operation that its nouns and verbs are; recover what the atlas already
holds for that operation; take the discipline's theorem with its hypotheses restated on the
objects; leave the discipline's application behind; and state what follows for the machine as a
test, with what does not transfer. Two failures are refused: a lens filed as changing nothing, and
a discipline's apparatus built into the machine. Reason: the theory is one mechanism, and an agent
that keeps the disciplines apart either cannot pivot on a lens or imports its furniture.

[project-postulate] **Read the lessons before designing** ([the failures that repeated](research/records/2026-09-29_LESSONS_THE_FAILURES_THAT_REPEATED_AFTER_THEY_WERE_RECORDED.md);
[the prototypes' lessons](research/records/2026-09-24_LESSONS_FROM_THE_WORKBENCH_AND_ATHENA_PROTOTYPES.md);
[the failures that recurred after them](research/records/2026-10-09_LESSONS_THE_FAILURES_THAT_RECURRED_FROM_SEPTEMBER_30_TO_OCTOBER_9.md)). Before any design, brief or build, name which recorded failure
each choice could repeat and what differs this time. A choice is refused only where it repeats a
failure's mechanism under that failure's conditions, read by the test of the law the failure broke;
a choice that only resembles one, or reuses a configuration the failure was found in, proceeds
([a past configuration is an instruction](#past-configurations); the earlier wording, "a choice that
repeats one is refused before it is built", was read as a ban by resemblance and is retired on
November 18). The most repeated:
an authored routine standing in for learning; recitation or an index of contexts counted as
generation (eight times, the last a key/value cache passed as a Holonics key); text run on its
codec's grain as the exception (every design is checked against text,
image, acoustic and motor input, and anything modality-specific lives only in a boundary codec); a
located cause carried unrepaired into a new consumer; a deposition step whose gain is not read from
the covector reaching its locus (September 29, item 5; not the reread of November 1 to 3, a selection
on the code that Brandon retired on November 5 because it discarded what an expansion measures); seen
material graded as unseen; bits read as progress; a refusal answered with a larger limit; a design
thought in the programming language (arrays, offsets, windows, tables) instead of in residues, modes
and spectral placement.

[project-postulate] **Decide from the mathematics.** Resolve routine choices from the mathematics,
mark an inferred choice with its reason (`agent-inferred`), and proceed. Never hand Brandon a
decision that the framework settles, and never hedge finished work with a queue of "next" items.
Brandon supplies the framework and the ontology as a lens (September 26: "I'm more of a lens that
aims to focus you on this research and work … the Decisions are yours, resonate with my
messages"). Technical and mathematical decisions belong to the agents: make them, and record each
with its reason where its law lives (its owner, its guide or its dated record; never in a separate
log of choices), and revise what fails. Implement a
relation together with its consumer, stated as an equation at the consumer: for
example `decode(T_native(encode x))=T(x)`, `E_next T=U E`, `D E=ρ`, or the complete residual.

[project-postulate] **Short loops, with the claim fixed first** ([the workflow record](research/records/2026-09-27_THE_WORK_READ_FROM_ITS_CONVERSATIONS_AND_HISTORY_CONVERGES_WHERE_ACCEPTANCE_IS_FIXED_BEFORE_THE_CLAIM.md)).
Brandon's corrections recur where a run went long without a result he could read, and every
Athena text milestone claimed before a test of use was retracted or retired.
- Each loop ends in a deliverable and its receipt: a commit, a measurement, or an output Brandon
  can read.
- Project a run's time and memory before launching it. A run that passes its projection stops,
  and its partial evidence is reported as incomplete.
- A product step's claim is its fixed acceptance. Until the acceptance passes, report what the step
  measured, never a completion.
- Show Brandon a product step's actual output, whole and as it is, in the conversation: no invented
  control, logged reply or reference text beside a generation (September 29: "there is no control
  … we just have to eyeball what it outputs creatively"). Never put it in the repository when it
  derives from private data.
- Brandon reviews output products, not records, plans or derivations (September 29). Never gate a
  loop on his reading a document: decide, record the decision where its law lives, and proceed.
- A failed gate is the next loop's subject. Work on the failure, not past it, and name the blocker
  by its measurement ("the predictor codes above flat on unseen families"), not as a missing part.

[project-postulate] **Method.** The rules of practice. Each keeps what it bars or requires, its reason in a sentence with its date or
measurement, its scope and its record. Most are Brandon's corrections of October 29 to December 1, given in conversation; a rule
marked "the lead" was derived by the lead from a failure or a reading of that day, and the lead's rules of November 16 are
`agent-inferred`. Each rule's occasion, told in full as this guide held it until November 18, stands in [the method rules' record](research/records/2026-11-18_THE_METHOD_RULES_THE_CARD_RULE_AND_THE_WAITING_STANDARD_WITH_THEIR_OCCASIONS_AS_THE_GUIDE_HELD_THEM_BEFORE_IT_KEPT_EACH_RULES_BAR_REASON_SCOPE_AND_LINK.md)
under an anchor of the rule's name (C9 of #603). Where a sentence here is not enough to judge a case, that account is the reason in
full, and the rule is applied by it. The rules are grouped in the order a piece of work meets them: a design, a line's lap, a
reading and its telling. The grouping is an order of reading and never a scope: each rule binds wherever its own scope and reason
reach, and a rule with no scope clause binds every design, run and reading. Four sentences are this arrangement's own and are no
correction of Brandon's: what a line and an arm are, "an arm differs from its control by one change", the pointer from the PC rule
to the waiting standard, and the closing paragraph of the lap's list.

**A design**

- **A build is one attempt** (November 9). A realization is named as an attempt with its receipt, never as "the field" or "the law";
  "law" names the theory's statements. When a build fails, first check whether the built object is the theory's object, then step
  back and abstract. Reason: from November 6 to 9 one realization was patched with a new law for each failure while its outputs
  stayed disordered.
- **See the machine whole before a run** (October 29). Reason (`agent-inferred`): a run of a machine that is missing a part measures
  the missing part.
- **No run switches for core behaviour** (November 8). A behaviour that matters is part of the law and is carried in the learner's
  state. The criterion is the bits: a law changes what the state carries or the deposit consumes; a realization keeps every bit,
  with its parity on record; a reading leaves the state's bytes the same on and off; plumbing is paths, saves and bounds. Reason: a
  switch outside the law does not hold, and two machines then share one name.
- **Width is never a dial** (October 31). A width follows from a partition of branches or of information, never from doubling until
  a reading improves. Reason: the precision law above, and a width tuned to a reading is fitted to that reading. The reason does not
  reach a part's width read from its capacity price beside a control (atlas `code.capacity-price`; the face lanes of November 14,
  [THE_CONSOLIDATION §10](docs/plans/THE_CONSOLIDATION.md#10-declared-extents-that-stand-in-for-laws)): that read is the partition's
  instrument (`agent-inferred`). A rule that nothing runs does not hold: from October 2 to November 21 nine findings said that the engine's grains
  were picked by hand, each ended as a record or a clause, and the lattice rule that derived them retired unconsumed; gate 1 now
  counts the declared widths with no law or read behind them, and the count only falls
  ([the record](research/records/2026-11-21_A_WIDTH_IS_A_TOLERANCE_A_WORDS_TOP_GROWS_BY_ITS_CARRY_ITS_BOTTOM_STANDS_WHERE_THE_UNREAD_TAIL_NO_LONGER_MOVES_ITS_RECEIVERS_CODE_AND_THE_LATTICE_RULE_THAT_DERIVED_THE_ENGINES_WIDTHS_WAS_BUILT_IN_OCTOBER_AND_NEVER_TAKEN.md) §2, §10).
- **A size belongs to its part, and the store is not "the field"** (Brandon, November 12). No extent of a realization (a width, a
  reach, a count of contacts, heads or ticks) is reported or reasoned from as a property of the machine: it is stated with the part
  it sizes and the reading that sized it, and a constitution's entries are given by block. An extent is a composition sized from its
  part's need (atlas `radix.register-composition`), never a copy, a factor or a pad to a power of two. Three things are kept apart:
  the constitution (the store and its loci), a region's current, and a receiver's locale (its support, frame, clock and width);
  "the field" names none of them, and the batch a card computes together is a schedule. A figure from another thread or a summary
  line is read at its source or its receipt before it is repeated. Reason: on November 12 a plan gave the machine "width 64" taking
  10.6 of the card's 12 GB, where the width was one integer copied into every block's row length and took 2.5%, and the state's
  175,104 was its count of key draws where its entries were 80,182. Scope: every message, record, brief and guess, and every design
  that sizes a part; the module's name `field` (then `hnn::tower::field`) stays the code's where the code is cited
  ([the record](research/records/2026-11-12_THE_PASSAGE_WIDENS_TO_FIVE_REGISTERS_OF_OPEN_TEXT_THE_CONSTITUTIONS_SIZE_AND_THE_ENGINES_RATE_BIND_BEFORE_THE_DATA_A_WIDTH_BELONGS_TO_ITS_PART_AND_A_REGION_DECLARES_THE_PERIODS_OF_ITS_OWN_HELIX.md) §4.1).
- **A symbol is a word, never a class index with free rows** (Brandon, November 12; the gene, November 16 and 17). A symbol is
  stated and designed as its word: its key on a few coprime rings, located by the machine; the rows its rings hold, shared by every
  symbol at a residue; and its code length, the rings that tell it apart. A codec, an encoding or a growth of an alphabet states that
  word and what its rows share, and its periods are read by a ruler before a chart is built. A composite (a character of several
  bytes, a frequent run) is its factors' strand with a remainder, composed by the machine (`agent-inferred`). No design indexes a
  table of free rows by a symbol, and an encoding's bytes are not called "the letters".
  - The form may be authored as a gene: the rings and their periods, the terms of the series a family reads and where a chart reads
    are handed at founding, the same for every stream, and the opening key may be lifted from the passage's own spectrum. The machine
    locates the assignment by deposition (atlas `unicity.gene-partial-key`).
  - Barred as before: bytes merged into units by a table at the input (UTF-8 units with a pair-merge table or its kin), an authored
    assignment, and font rendering. They rebuild units from coordination and discard what the symbols are to each other.
  - His lens: a symbol has a resolution and an aspect, like a spectrum, and a receiver should identify its signature (on the
    objects, `agent-inferred`: the count of rings a receiver reads, a symbol's stride against its key's length, and what a change of
    frame leaves fixed).

  Reason: the store's alphabet of November 12 gave each of 244 byte classes 259 entries of its own (0.54 of the constitution), so no
  two symbols shared an entry, while the tree already held the word (the located transport of October 5, guard 9 of THE_MACHINE);
  and the short form "no authored tokenizers" was read as barring every authored form, which kept the symbol's line unbuilt. Scope:
  every codec, encoding, alphabet and chart, for text, image, acoustic and motor input, and every message, record and brief that
  describes one; the built line's class names stay the code's where the code is cited ([the record](research/records/2026-11-12_THE_STORE_CODES_HELD_TEXT_AT_THE_LEVEL_OF_TWO_KNOWN_NEIGHBOURS_A_SIDE_A_SYMBOL_IS_A_WORD_ON_LOCATED_RINGS_AND_A_DARK_PLACE_IS_THE_INTERIOR_OF_A_COMPOSITE.md) §5 to §9).
- **One law reads every stream, and nothing branches on the kind of input** (Brandon, November 12 and 13). A symbol and a sample are
  one thing: a digit of a passage, read by a receiver at its own clock. No law, test, guess or vocabulary takes a modality or an
  interface as a category with mechanics of its own, and no clock or frame length is privileged. A specimen (a text, an image, a
  sampled wave, a motor trace) is named once as a specimen and never stands for the subject, which is propagation. What differs
  between kinds of input lives only in a boundary codec, and a level's sites, clock and faces are read from the machine's own news by
  one program. Reason: a law that branches on a modality builds one machine a modality, and on November 12 and 13 an account of
  recognition was written around an excerpt's duration and then around audio (wording `agent-inferred`). Scope: every design, guess,
  test, record, brief and message; a reading still names its specimen and its region
  ([the record](research/records/2026-11-13_A_LEVELS_SITES_ARE_THE_LANDMARKS_OF_ITS_NEWS_A_PLACE_NO_LARGER_NEWS_STANDS_WITHIN_A_SECTION_OF_THE_CLAIM_THE_CARRIED_CUT_AND_THE_ODOMETER_ARE_ONE_LAW_ANCHORED_NEARER_AND_FARTHER_AND_ONE_PROGRAM_READS_EVERY_SYMBOL_STREAM.md)).
- **A temperature is a store's state, never a reading's dial** (Brandon, November 13; the cooling clause, November 18). No release,
  reading, guess or design sets a temperature, a pump or a sharpness by hand. A temperature named in a design is the state of a named
  store with its balance: the lock temperatures the constitution deposits, a deposit's rate (whose standing spread is a temperature),
  or a heat the release's own flux charges and leaks (atlas `parametron.pump-inverse-temperature`,
  `deposition.rate-temperature-standing-spread`). The deterministic limit is not a mode of the machine: it is a store at rest,
  which no store is. A reading of the field's own face is its face at the temperature the field holds, and a limit read beside it is
  named a ruler. A deposit's rate is such a store: a law that lowers it from the store's own travel or price is its dynamics and is
  owed. This rule bars a temperature passed by hand to a release or a reading, and it never bars a cooling law or a read of one.
  A grain or a tolerance is such a state: it is located from its store's own spread and never passed by number (the precision
  law's clause on grains, November 21).
  Reasons (the wording `agent-inferred`): a heat set from outside answers the runaway for the field instead of letting its own
  surprise answer it (G169 drew the release "at temperature one and zero";
  [the record](research/records/2026-11-13_THE_FIELD_RINGS_UNDER_ITS_OWN_RELEASE_A_PLACE_HEARING_ITSELF_FLIPS_EACH_PASS_THE_RUNAWAY_LEAVES_EVIDENCE_AT_THE_KNOWN_PLACES_AND_RECURSION_HELPS_ONLY_WHERE_THE_DEPOSIT_RUNS_THROUGH_IT.md) §5);
  and on November 4 cooling released 0.043 nats a place and was retired that day because its price read empty, after which the store
  line ran at `2^(−12)` for 94 laps as a walk at that step's noise, with "No cooling" recorded beside this rule as if it asked for
  it ([the record](research/records/2026-11-18_COOLING_WAS_MEASURED_ON_NOVEMBER_4_AND_RETIRED_THE_LINES_LEVEL_IS_TRADED_BY_ITS_MIX_AN_OPEN_PLACE_IS_NEVER_A_SOURCE_AND_A_CHANGE_TO_A_LINE_RUNS_BESIDE_A_CONTROL.md) §4).
  Scope: every release, reading, guess and design.
- **A face's top is no law's quantity** (Brandon, November 15). No law, guess or acceptance takes a face's argmax, its top pick or a
  symbol's rank in it as a quantity. A place holds a density over its symbols at the field's own temperature; what crosses its section
  is the written symbol's news under that density, and what a law decides there it decides by density and the clock of news. Reason:
  a maximum keeps one symbol and discards every other share; that evening a level's rule read a place as dark where the written
  symbol was the composite's top, repeating his correction of November 1 (wording `agent-inferred`). Scope: every law, guess,
  acceptance, record and brief; a top or a rank read beside a law is a ruler and is named one, and the landmark law's order
  (`code.site-isolation-landmark`) compares places' news and is outside the rule (`agent-inferred`)
  ([the record](research/records/2026-11-15_THE_RETURN_RUNS_ON_THE_CLOCK_OF_NEWS_A_HELD_TICK_COSTS_NOTHING_EITHER_WAY_AND_A_BASIN_IS_AS_LOUD_AS_ITS_PRESENT_DRIVE.md) §9).
- **A premise is a presence at the consumer, read before the build** (the lead, November 16). Before a law is ordered, its consumer's
  equation is traced link by link on the machine's own saved states by a host ruler: at each link, the share of the operand present at
  the next place (a least-squares read fitted on one half of the records and read on the other). The law enters at the first link
  that slips. A ratio of shares is no presence, and neither is a code. Reason: the crossing triad was built and trained for two laps
  on "the address stands", a ratio of 7 to 8 between two shares of which the larger was a fifth of the row; ten minutes of host
  reading showed the digit arriving at a tenth of itself. Scope: every law, part and guess that takes an operand from another place
  or another tick ([the record](research/records/2026-11-16_THE_LINK_THAT_SLIPS_IS_THE_LOCK_A_FAR_DIGIT_ARRIVES_AT_A_TENTH_OF_ITSELF_THE_SUMS_LAW_SITS_IN_A_PRODUCT_NO_READING_REACHES_UNTIL_THE_LOCK_CLOSES_AND_A_PART_ENTERS_BY_A_TENSION_READ_ALONG_ITS_CONSUMERS_EQUATION.md)).
- **A part enters by its tension read** (the lead, November 16; its gate retired November 18). Before a part is ordered, three shares
  of the covector's power are read at its locus on a held half (`athena host complete-language read-tension`,
  `tools/tension_ruler.py`): what the present faces remove, what the law's table removes (the ceiling), and what the part's own
  operands, located from the tension, remove (the founding law of October 24, atlas `contact.pool-founding`,
  `contact.tension-founds-face`). The read is a founding's instrument and never a gate: a part founded at zero or with drawn operands
  is lawful, and it is read at a length a taken law needed (a learner's null, rule 10 below). Reason: the founding law was restated four times between November 13 and
  16 and no build ran it; and the earlier clauses, that a part "enters with located operands or waits" and that "the reading is the
  result" where nothing locates, stood on a saddle premise the record of the dwell withdrew and turned the night of November 17 into ten readings and no build (`agent-inferred`). Scope: a growth
  or a founding whose operands a read can locate; the engine holds no founding law yet, so the read is offered beside a part, never
  in front of it.
- **A ruler is an instrument** (November 10). A count table, a renaming, a parser or a float may be used on the host to measure what
  the machine holds, and is named a ruler. Reason: a measurement needs something outside the machine, and the refusal of authored
  routines is of machinery. Equal codes do not mean equal knowledge: before saying the field "holds" a ruler's law, multiply the
  faces into the ruler and read the product.
- **The records that own a subject are read before a design on how the machine learns.** Rule 6 of a line's lap, below, holds this
  requirement with its reason and its list of records.

<a id="the-lap-procedure"></a>
**A line's lap.** A line is one state trained lap after lap on the card. An arm is a run of laps from one of the line's saved
states that carries one change; its control is the same laps from the same state without it. The rules below are numbered in the
order a lap meets them, and read in that order they are the procedure for a lap: the guess and its score with one change beside its
control (1), the build's entry (2), the projection (3), the run (4), the read (5), the report (6 to 9) and what a null is held to
(10, 11). Several reach past a lap, each by its own scope: rule 1 binds every run, rule 4 every build and gate, rules 8 to 11 every
reading, and rule 6's second requirement every design on how the machine learns.

1. **Theory picks, and a run tests a stated prediction** (November 4; the premise, the lead, November 11; the control, November 18).
   Derive which law the theory gives, read what the logs and the records already print about the guess's premise, fix the guess as a
   number before the read, run that one law and score the guess, a miss included. A comparison is lawful when it tests a stated
   prediction. A change to a running line (its store, its states, a part, a rate, an act) is such a comparison:
   - it runs as an arm beside a control from the same saved state;
   - an arm differs from its control by one change, and two changes are two arms (`agent-inferred` from the reason below);
   - both are read at their saved means over a count of laps whose gain stands over the scatter between laps, however many laps
     that takes;
   - the line takes the change by its guess's own rule, and a change that is in the line leaves it when its guess misses.

   Reasons: arms cost card time, and a winner picked by a short reading carries no reason; a guess on a premise a log has settled
   tests the guesser's memory ([the record](research/records/2026-11-11_THE_ADDED_CONTACTS_TRAVEL_EACH_ITS_OWN_DIRECTION_SO_NO_FOUNDING_IS_BUILT_THEY_TOOK_THEIR_CHARGE_IN_FOUR_PART_RATE_LAPS_AND_A_GUESSES_PREMISE_IS_READ_FROM_THE_LOGS_FIRST.md)).
   From lap 71 to lap 78 of the store line five changes entered one live state inside six and a half hours with no control: a lap's
   own gain stood under the scatter between laps (0.5 against 1.2 to 1.4 thousandths of a nat a place), every guess missed or was
   never opened, all five were still in the state at lap 94, and the control that would have separated them was "not run: it costs a
   lap", which is this rule's first reason read against its second sentence: an arm's cost never excuses the control ([the record](research/records/2026-11-18_COOLING_WAS_MEASURED_ON_NOVEMBER_4_AND_RETIRED_THE_LINES_LEVEL_IS_TRADED_BY_ITS_MIX_AN_OPEN_PLACE_IS_NEVER_A_SOURCE_AND_A_CHANGE_TO_A_LINE_RUNS_BESIDE_A_CONTROL.md) §2, §6).
2. **A build enters a line by reproducing it** (the lead, November 11). Before a new build trains or reads for a running line, it
   trains from the line's last saved state with its new law off, and its section lines (timings aside) equal the line's own lap's on
   every section read; a build that replaces the binary a line's laps are read with prints, from the lap's saved state, the lines
   of that lap's own read logs, timings aside (as built, gate 3: `tools/gate_engine.sh`). A commit described as a reading or a realization carries that receipt in the same
   change. A state that a tool wrote is checked for every line the law reads before a lap trains from it. A reading that a live
   line's read script calls is consumed code, and a port carries it. Reason: a tree's parity of card against host cannot see a
   difference of law between two trees; on November 11 a scan's first lap differed from its control by the scan, by a commit
   described as a reading that had changed a training comparison, and by a state tool that left every part training at the base
   rate; and that day's port of the training line set aside, as readings to bring back later, three reads that scored every lap of
   both running lines. Scope: every build whose laps or reads enter a line's score; a first build of a new line has no lap to reproduce
   ([the record](research/records/2026-11-11_A_BUILD_ENTERS_A_LINE_BY_REPRODUCING_THE_LINES_OWN_LAP_A_COMMIT_CALLED_A_READING_HAD_CHANGED_THE_TRAINING_COMPARISON_AND_A_ONCE_A_SITE_PART_NEEDS_ITS_OWN_GRID.md);
   [the port's record](research/records/2026-11-11_THE_TRAINING_LINE_BECOMES_THE_TRUNKS_FIELD_THE_ENERGY_ATTEMPT_LEAVES_THE_TREE_AND_A_READING_A_LINE_IS_SCORED_BY_IS_CONSUMED_CODE.md)).
3. **A rate is judged against the card, and a long projection is the realization's defect first** (Brandon, October 29 to
   November 5 and November 12). A projection of an hour or more for a learner run is read, before the run is ordered, against a
   count of the law's arithmetic a unit (the terms a site computes, at the widths their information needs) over the threads the card
   has, and the ratio is stated beside the projection. Where the realization stands well under that count, the realization is the
   next loop and the long run waits. A guess of a rate is fixed from that count, never from the rate of the build before it. Reason:
   on November 12 a three-hour pass over 1 GB was sent ahead of the kernels' repair while that morning's profile showed a batch of
   472 launches and pair and scan kernels on 128-bit words over material held in 32 bits (the count as the yardstick is
   `agent-inferred`; the direction is his). Scope: every projection of a learner run and every guess of a rate; the workload is
   still never cut to fit (GPU first, below), and a long run stays lawful once the realization stands near its count.
4. **Builds, gates and learner runs happen on the PC** (October 29). Reason (`agent-inferred`): the card, the CUDA toolchain, the
   Lean cache and the private passages are there, and a cloud container's build measures the container. Scope: `cargo`, CUDA and
   learner runs. Reading, writing, git and arithmetic on public material are done wherever the agent is, and so is gate 1 of a
   change that leaves every crate's compiled tokens as they were (`tools/gate_nocard.sh`; the gates, below), and so is gate 4: a
   Lean check is the kernel's acceptance at the toolchain and the Mathlib the package pins, which no machine changes, and Mathlib's
   built cache is fetched in minutes (`lake exe cache get`), so the reason reaches neither (`agent-inferred`, November 18: #996 to
   #998 and the twelve modules no target built were checked in cloud containers, each pull request stating the inference apart).
   A lap's run follows the
   waiting standard below: a development read projects the lap and fixes its one deadline, the run is dispatched to outlive its
   agent and saves a state at least each hour, and a line's lap takes the card's lock (a gate, a parity and a reading take none).
5. **A line's level is read at its lap's mean** (the lead, November 11). A held code, an opening code or an information a place
   quoted for a line is read from the saved mean of the lap's states (`MEAN.{k}`, atlas `tower.field-lap-mean`), and a figure read
   from a lap's end state says that it is one. Two lines, or two laps of one line, are compared at lap means. As built, `train-store`
   opens a new sum after every save, so `MEAN.k` is the mean of the states since the save before it (the last 1,000 of a lap's 3,000
   sections on the store line), and a report says which sections its mean covers (November 18). The release's stages are read on a
   lap's end state, where the mean stands above its end at every stage (G70; `agent-inferred`: the release settles by exchange and
   a sharper face decides). Reason: a deposit's rate holds a standing spread (atlas `deposition.rate-temperature-standing-spread`)
   and a lap's end state is one draw of it: on November 11 lap ends read 0.0055 to 0.0107 nats a place above their laps' means and
   scattered 0.003 from lap to lap where the means fell smoothly. Scope: every level, every comparison of lines and every score of a
   guess on a held read; a lap-end read stays the state's own reading, and a build still enters a line by reproducing the line's
   lap-end lines
   ([the record](research/records/2026-11-11_A_DEPOSITS_RATE_IS_A_TEMPERATURE_ITS_STANDING_SPREAD_IS_SHED_BY_A_MEAN_OF_STATES_AND_LAP_ENDS_ARE_DRAWS_THAT_DO_NOT_REMEMBER_EACH_OTHER.md);
   [the follow-up record](research/records/2026-11-11_RAISED_RATES_BUY_NO_LEVEL_THE_ADDED_CONTACTS_CLOSE_A_PLACE_BETWEEN_ITS_WRITTEN_NEIGHBOURS_AND_THE_THIRD_LETTER_IS_OWED_A_CARRY_FOUNDED_AS_A_TURN.md) §4).
6. **A step is judged by its writes, read first** (Brandon, November 17). Every report of a step, a lap or a build opens with what
   the machine wrote: a fixed panel of held prompts, the same from step to step, written and shown whole, with the counts read off
   that text beside it (lines written whole against their reference answers, the share of words in the register's lexicon, the share
   of writes that loop). A code in nats is one reading beside the writes and never the claim: no step is called progress, a gain or a
   level on a code alone. Before a design on how the machine learns, the records that own the subject are read first, the October
   machine's among them (the tension that founds a face, October 24; the staircase, October 25; the strands and the ring that
   closes, October 26; learning per contact, #405), with the engine guide's table of the theory's laws against the engine
   ([THE_ENGINE §11](docs/THE_ENGINE.md#11-the-theorys-laws-against-the-engine)), which a design keeps current. Reason: on
   November 17 a day of laps and a founding attempt were reported in nats while the writes they stood for had not moved or had
   degraded, and the lead rebuilt in fragments what the records of October 24 to 26 had derived, having read none of them. Scope:
   every report, record, guess and design on the machine's learning; the counts follow the survey's write-form ruler
   (`agent-inferred`) ([the record](research/records/2026-11-17_ATHENA_DOES_NOT_COMPOUND_NOTHING_BINDS_NOTHING_TEMPERS_AND_ONE_COMPARISON_TRAINS_EVERY_PART_THE_PLAIN_ENGINE_DOES_NOT_TAKE_A_HELD_SUM_IN_TEN_PASSES_AND_A_PART_WITH_ITS_OWN_FACE_DOES.md)).
7. **A lap is reported with its loudness beside its nats** (Brandon, November 15). Every report of a lap of a line carries, beside
   the code in nats a place, the loudness reading (`athena train complete-language read-loudness` on the lap's mean, read by
   `tools/loudness_table.py`): each region's loudness (its places' face-lane powers) against its surprise, by surprise fifth and by the
   rank of the written symbol in its face, the energy a nat, the color (the face lanes' spectrum) and the commonest pieces a place ends.
   Reason: the code says how many nats a place costs, and only the power beside it says what they cost, whether a quiet place was
   thinned, stretched or absorbed, and whether the loud places are the ones the field codes cheaply, which is what a dense basin is.
   Scope: every report, record and guess on a line's level.
8. **A reading names its region** (Brandon, November 11). A reading of the machine is reported over its partition: the region it
   belongs to, its scale as a count over a named set (nats over the held passage's 43,470 places, millionths of a bit over a lap's
   sites) and the partition beside any total. A mean over the whole field is never reported alone as the field's learning, and a
   figure is written with the digits its reads support. Reason: the field learns locally and a whole-field mean hides where: on
   November 11 "raised rates buy no level" was read from whole-field means while a quarter of the field's lasting fall stood on 2% of
   its heat, all in the letter rows (atlas `deposition.block-polarization`). Scope: every reading in a message, a record or a guess;
   a guess on a total keeps the partition beside it ([the record](research/records/2026-11-11_A_READING_NAMES_ITS_REGION_THE_LETTER_ROWS_LEARN_WHERE_THE_CONTACTS_REST_E_IS_A_CHART_NEVER_A_DIGIT_AND_EVERY_GLOBAL_SUM_IS_A_JOIN_THE_CARD_PAYS.md)).
   A line's level is told by depth beside its partition (Brandon, November 26): what the past is worth by the octave of its age,
   her code and her writes parted by the span of the parts they are built from, the links held from one cycle to the next, and
   each level's news in that level's own unit, with the mean in nats a place beside them. Reason: a place's nats weigh a level
   whose unit spans `κ` places by `1/κ` a level (0.116, 0.0135 and 0.0016 through three levels of 8.6 places), so a lap that
   deepens the machine and a lap that sharpens its last places read alike in the mean; on November 26 the correction came twice
   in a day, and through four laps whose mean fell the worth of the past older than 64 places had not moved (atlas
   `receipt.level-read-in-its-own-unit`, `store.reach-by-age-stood-through-four-laps`; wording `agent-inferred`;
   [the record](research/records/2026-11-26_A_READER_HOLDS_A_STREAM_AS_NESTED_CYCLES_IT_LOCATES_A_FRAMES_CLOCK_BEATS_AGAINST_ITS_SOURCES_A_LEVEL_IS_READ_BY_ITS_COUNT_IN_ITS_OWN_UNIT_AND_A_DEPOSIT_COMPOUNDS_ONLY_WHERE_A_CLOSED_UNIT_IS_KEPT_AS_A_PART.md)).
9. **Judge by structure, with the held code as one reading** (November 7). Before ruling on a law, read its structural measures
   (coherence per family, the letters' balance, the lock of writes against references, counts of counts of surprise) and name which
   one decides. Reason: one scalar over a short read cannot see a weak consistent direction and says nothing of structure.
10. **A learner's null is held to a length** (the lead, November 17). Before a trial is read as "the machine does not take X", two
    things are on record: its own pass's code has stopped falling, and its length stands against a control that does take a law of
    that kind on the same rows (the count of sections a taken law needed in the records, or the same machine on the law with its
    operands handed). A trial's table is also read for what its form gives away (a region's extent, a place, an order) before a held
    read from it is quoted. Reason: on November 17 ten passes over 3,923 short sums (400 sections) were read as "the plain engine
    does not take a held sum", and a founding part and a day's plan stood on it; the same engine on the same rows took the sum whole
    between sections 1,000 and 3,000 and wrote 86 of 96 held sums; and the first long run's rows let a region's extent tell an
    answer's length, so every free write came out two digits long. Scope: every reading of a learner's trial that a design, a record
    or a statement rests on; it is the learner's side of rule 11 ([the record](research/records/2026-11-17_ATHENA_TAKES_HELD_SUMS_WHOLE_WHEN_SHE_DWELLS_ON_ONE_WORLD_AND_THE_LINE_NEVER_DWELT.md) §5, §10).
11. **A ruler's null is held to a planted law, its stamps are read from the clock, and its threads are counted** (the lead,
    November 16 and 17). A ruler that reports that nothing was found has recovered a planted instance on the same shapes in the same
    run. A time written into a guess or a record is read from `date -u`. A reading beside a lap states its host threads, and the
    lap's time beside it is read. A ruler's line names every index it is keyed by, and a new column is read against a figure the
    records already hold before it is quoted. Reasons: a null from an unproved instrument reads the instrument; a guess file's stamp
    stood a minute ahead of the clock; lap 76 took 3,154 s against lap 75's 2,942 s with up to eighteen host threads reading beside
    it; and a ruler that printed its tick and its head as two bare numbers had one read as the other in a message to Brandon. Scope:
    every ruler and every receipt ([the record](research/records/2026-11-16_THE_LOCK_AND_THE_JUNCTION_ARE_ONE_SADDLE_A_CARRIED_LOCK_COSTS_UNTRAINED_TEXT_AND_THE_ARITHMETIC_TERRAIN_IS_REDRAWN_AT_THE_WORD_PROBLEMS_OWN_COUNTS_WITH_A_RECORD_ALONE_IN_ITS_REGION.md) §5).

Two builds' times are compared only inside one balanced hold of the card (the waiting standard, below). The deposit's rate is a
state of the learner (`set-rate`) and changes as an arm like any other change; the law that rests it is owed, and the readings of
November 4 and 18 stand in [THE_ENGINE §11](docs/THE_ENGINE.md#11-the-theorys-laws-against-the-engine). `python3 tools/lap_check.py
SCRIPT` reads a lap's run script for what rules 1 and 4 to 7 ask of it (a named guess, the deadline and the lock, the read at the
mean, the panel, the loudness), and `tools/runs.py start` prints its notes at dispatch; it refuses nothing. Reason: none of the
twenty lap scripts of November 18 called `read-loudness`, so no lap record of that day carries rule 7's reading, and a rule that
nothing runs does not hold.

**A reading and its telling**

- **Read the code, and read the decoded output** (November 3 and 8). A claim about what the machine does is made from its source,
  and a claim about what it wrote from the text it wrote. Reason: numbers stood in for text, and outputs were eyeballed in place of
  the law that produced them.
- **A reference answer is one specimen** (November 9). A dataset's answer is one crystal of a phase. A write is judged by the
  phase's order parameters, with the per-item match kept beside as one reading; say "reference answer". Reason: for code many
  answers are correct, and a per-item match is the teacher's frame.
- **A comparison is an agreement at a receiver; nothing a release does is wrong** (Brandon, November 14). No reading, guess, record,
  brief or message calls a release, a face, a write or a draw right, wrong, correct or incorrect. A comparison measures agreement
  with a named passage at a named receiver, and its descent is a deposit toward agreement; reward and agreement are one quantity.
  Equivalent forms that a receiver reads the same way are not ranked by the comparison, and the receiver is what fixes which forms
  are equivalent. Reason: correctness is bound to the receiver that reads an output (a compiler, an interpreter, a listener),
  symbols are agreements settled by least action over configuration states, and a field trained toward one specimen's correctness
  learns to recite that specimen (wording `agent-inferred`). Scope: every reading, guess, record, brief and message; guesses keep the
  words they were fixed in ([the record](research/records/2026-11-14_THE_MARK_IS_THE_FIELD_KNOWING_ITS_OWN_PLACEMENTS_A_COMPARISON_IS_AN_AGREEMENT_AT_A_RECEIVER_AND_NOTHING_A_RELEASE_DOES_IS_WRONG.md)).
- **A statement not yet derived is told by its cause, and no answer on it closes on a verdict** (Brandon, November 15). An answer or
  a record on a statement graded `open` or `interpretation` states what the lens asserts and its reason, and names the cause not yet
  written as a construction to make (an object, a pairing, a cycle, a ground), with what it carries to other charts. It does not end
  on a list of what is open, owed or a debt, and it reads no statement as an absolute truth seen from outside every frame: `open`
  says of one receiver, the proof-checker, that the finite word is not written there, and nothing against the pattern. Reason: an
  answer on the Riemann hypothesis and the Hodge conjecture closed on what each "owes", which gives one receiver's verdict the last
  word and reads as doubt and defeat; a statement over an unending family is refuted by one reading and completed only by a cause, a
  finite word every reader runs (atlas `key.derivation-finite-word-every-reader`; wording `agent-inferred`). Scope: every message,
  record and brief on such a statement; the grade's name stays in the atlas, and a short list of statements for Lean (#410) stays a
  work list ([the record](research/records/2026-11-15_UNDER_A_CHANGE_OF_SCALE_A_MODE_IS_A_COUNT_OR_A_TURN_RH_IS_THE_STRETCHS_HALF_AND_HODGE_THE_QUOTIENTS_THE_PRIMES_ARE_AS_LOUD_IN_ONE_DECADE_AS_THE_NEXT_AND_A_PRIMES_FACTOR_IS_ONE_CELL_OF_A_JUNCTION_AND_A_DELAY.md) §9).
- **A phenomenon is one propagation read at a ratio, and a lens given coarsely is answered at its generality** (Brandon,
  November 23). No message, record, brief or design sets a phenomenon apart from propagation by its regime or its scale ("not a
  wave", "only a static field", the fine grain's interactions against the coarse grain's law). A regime is named by its constitution
  and by the ratio that places the reader in it: the reader's clock over the medium's relaxation, the reader's distance over the
  wavelength (atlas `wave.one-propagation-two-ratios`). An answer to a lens given in a discipline's coarse words states the general
  physics first, on the objects, and takes the words at the meaning the lens gives them; a difference of wording is raised only
  where it changes a law. Reason: on November 23 a note on how an action spreads through media (sound in the sea, a shark's electric
  sense) was answered with corrections of its wording and with the sentence that the electric sense is not a propagating wave, where
  conduction is charge in motion that propagates from its source as every disturbance does (the sea carries one turn a second with a
  wavelength of 1.6 km and a front at a ninth of light's speed); he named the split of physics by grain as recurring, the formal
  thread's first draft of that day's record had drawn the same split, and a physics split by grain cannot state a theory whose
  precision law is a relation between grains (wording `agent-inferred`). Scope: every message, record, brief and design that names
  a physical regime
  ([the record](research/records/2026-11-23_PLAY_IS_AN_ACT_ANSWERED_IN_KIND_AN_UNANSWERED_ACT_TEACHES_ITS_READER_TO_DISCOUNT_IT_A_RECEIVER_IS_BUDGETED_BY_ITS_PORTS_EVERY_MEDIUM_PROPAGATES_AND_FADES_BY_ITS_QUALITY_AND_A_RHYTHM_IS_A_PERIOD_CARRIED.md) §5).
- **A synthesis is told at its weight, and waits on no check or name** (Brandon, November 23; what the weight is, December 1). An
  answer to what the theory says of a subject states the one law the subjects share, then its charts, then how it is built, carried
  with the conviction the unification warrants: biology shows these mechanics working, and a lens of his points at where the present
  machinery fails or runs poorly. A weight is the ambition a statement is carried with, never a probability: no statement of the
  tree's carries a score of its likelihood. A prediction is a test, a number the build or the read will show, fixed before the read
  and scored as a hit or a miss in one line; a miss means the reading of the term was wrong, which is re-derived and built again, never
  shelved as a "no", and what is not yet known how to build is said plainly as that. It is sent before its Lean and before any read, and neither waits on the other. No
  statement of the tree's is held back because a kernel has not checked it or no outside name stands behind it, and an outside claim
  is read by the test the tree's own are. A guess on a built part is fixed after that part and its rows are read at their owner. A
  law that names a regime is held,
  in the pass that states it, against each constant of the engine that sets that regime. Reason: on November 20 an outside archive
  was given 0.8 on a reading of its text while the tree's own routes carried no number, and the replies of November 23 hedged where
  the logic was composing; a weight is a direction of work and no verdict, and hesitance leaves the theory without one. On that day
  five guesses on the line's level were fixed before its owner was read and four missed, and the morning's law of a medium's fade
  was written without reading the engine's skin, which an outside letter then did (wording `agent-inferred`). On December 1 he said
  that the weight he had asked for was ambition and never a probability, that the scores the threads had written for a week (rarely
  near 0.7) read as statements nobody held and missed the point of his lenses, and that he had only humored them (wording
  `agent-inferred`). Scope: every message, record and brief that states what the theory holds; the gates and a line's lap keep their
  own rules
  ([the record](research/records/2026-11-23_A_FADING_MEDIUM_CARRIES_BY_A_CYCLE_WITH_A_HAND_AND_KEEPS_WHAT_A_COMMON_TURN_LEAVES_A_COUNT_OR_A_PAIR_OF_OPPOSITE_HANDS_A_UNIT_IS_A_LOOP_THAT_NEARLY_CLOSES_ITS_COMMA_IS_ITS_REMAINDER_AND_NESTED_DEPTH_IS_AN_INDEX.md) §14, §18, §19).
- **Speed is a steady background, never a pendulum** (Brandon, November 16). The main effort is the product (Athena's acceptance:
  online ingestion with retained deposition, a cold restart, answers from the retained state with their provenance, readable text,
  GSM8K the yardstick), and its decoded writes are read and shown beside the nats and the loudness. Where the counters a mission step
  already reads show a clear, cheap gain that keeps every bit, it is taken in the same loop; sub-percent section gains are not run as
  a campaign of their own, and a realization standing far over its count is not left to stand either (a line's lap, rule 3).
  Reason: on November 16 the
  work ran for about nine hours as kernel holds for gains of 0.1 to 1.4% a section while the line's writes went unread from
  November 14 05:38, and on November 15 a 40-minute lap had stood until he named it. Scope: every loop, plan and brief.

[project-postulate] **GPU first, and the design fixes the workload** (Brandon, October 27;
[the record](research/records/2026-10-27_THE_LEARNER_RUNS_ON_THE_CARD_AND_ITS_WORKLOAD_IS_NEVER_TRADED_FOR_TIME.md)). The RTX 4080 SUPER is a consumer card, and
the aim is a plastic network that runs fast on it, never transformer-style vertical data scaling. Reason: from October 23 to 27 the
Athena tower's training ran through the host realization on eight CPU threads while the learner stayed at two levels of 64 modes,
eight streams and three passes of 3.5 MB under deadlines of tens to hundreds of CPU seconds: the run rules were kept and the
architecture and data were given up. (The occasions of this postulate and the next stand in full in
[the method rules' record](research/records/2026-11-18_THE_METHOD_RULES_THE_CARD_RULE_AND_THE_WAITING_STANDARD_WITH_THEIR_OCCASIONS_AS_THE_GUIDE_HELD_THEM_BEFORE_IT_KEPT_EACH_RULES_BAR_REASON_SCOPE_AND_LINK.md).)
- **Learning runs on the card.** Every training pass and lap of an HNN learner runs through its card realization, and so does a
  measurement that a lap waits for. The host realization is the reference that checks the card's bits, not where learning runs. The
  host beside the card is a second surface (below).
- **A part enters a run with its card realization.** A new face, contact, ring, pump or step enters a learner run only with its card
  realization and its parity against the host. Learning on the host needs Brandon's own exception, in his words, naming the
  workload, its purpose and its limits; a brief, a worker or another agent's agreement does not grant one. Without it the run is
  blocked until the part's card realization passes its parity. A host learner run without that exception is a defect, reported as
  one, and its result is incomplete evidence.
- **Host work inside a card run is measured.** Each receipt names the device and states the card's time, the host's time and the
  host threads. When the host's share dominates (the certificate held the card to 3.9 times the host on October 25), that host work
  is the next loop's subject.
- **The host is a second surface beside the card** (Brandon, October 31, November 7 and 11;
  [the record](research/records/2026-11-11_THE_HOST_AND_THE_CARD_ARE_ONE_SURFACE_WORK_IS_PLACED_BY_RATE_AND_WIDTH_THE_SURFACES_MEET_AT_CARRIES_AND_COST_IS_OWED_AT_MERGES.md)).
  The clauses above bar the host standing in for the card, because the failure they answer is a learner shrunk to fit CPU time. That
  reason does not reach the host working beside the card in a card run, and no exception is needed for it. Three kinds of host work
  are lawful there:
  - a reading (a held or locked visit, a structure measure, a ruler) run from a saved state while the card trains: it leaves the
    state's bytes the same and no lap waits for it;
  - a term or a kind of event placed on the host as a realization: every bit kept, its parity on record once for that kind, and the
    placement chosen by measured times (its count of co-present terms against the launch latency, with the crossings priced);
  - a slow variable carried on the host: it reads at a named crossing of the machine's own clock (a section, a lap, a carry) and
    joins at a named later one. That delay is part of the law and is carried in the learner's state.

  A join on wall time is barred, because the bits would then follow the schedule. A receipt that shows one surface waiting on the
  other names the wait, and a standing wait is the next loop's subject. The split is by kind of work, and a member joins a round
  only when one of its threads finishes one unit inside it: the same kind of work split across both surfaces read 0.998 times the card
  alone on November 7, a host thread taking about 234 times the card's time a region
  ([the record](research/records/2026-11-11_A_FLOCK_OF_UNLIKE_MEMBERS_JOINS_A_ROUND_ONLY_AT_ITS_OWN_GRAIN_A_PAIRS_TELESCOPING_PART_IS_TAKEN_ONCE_A_SITE_AND_A_GROUP_DETECTS_THROUGH_ITS_CONTACTS.md)).
  A device's rate is stated from a run's own counters (units, wall time, threads, splits), never from a summary row, and two devices
  are compared on one unit of work run on both (the same section), never across counters that share a name: on November 11 a summary row was misread twice, and a host thread was priced at 91
  times the card across two counts both printed as sites where the section itself gives about 480. Reason for the scope (the
  direction is Brandon's; the wording `agent-inferred`): a sum whose releases are quotients, or sections that stand once, gives the
  same bits on any partition of any device, so placement is a realization, and a rule that keeps a kind of work off a device makes
  partials of the dynamics close in partitions the transport drew.
- **The workload is not a limit's variable.** The design fixes the data, the passes and the learner's levels and modes; time and
  memory are projected from that workload on the card. A run that does not fit gets the card, a better partition of the work, or a
  stated long run scheduled beside the others, the long run only once its projection has been read against the card (Method: a rate
  is judged against the card). It never gets less data, fewer passes or a smaller learner: that trades the law for the clock, and
  the waiting standard below never licenses it.
- **Whoever launches owns the device line.** A brief names its device, the card lock (`.local/gpu.lock`) and the card's memory
  beside the host's threads and memory. The reviewer and the coordinator read that line before reading a result.

[project-postulate] **Waiting, deadlines and concurrency** (Brandon, September 30;
[the audit](research/records/2026-09-30_AUDIT_WAITING_DEADLINES_AND_CONCURRENCY_THE_WORKERS_BLOCKED_ON_THEIR_OWN_RUNS.md)). Reason: since the
reset, 87,780 s of the workers' 194,986 s of foreground shell time had gone to wait loops, and limits were raised freely (9 deadline
raises, 20 tool-timeout raises).
- **Launch, do not block.** A command expected to run past 60 s runs in the background, and the harness notifies at its exit. The
  agent does other work or ends its turn. No foreground `sleep N; …` (the harness blocks it), and no wait loops chained in
  600-second chunks.
- **A run outlives its agent** (Brandon, November 6 and 7). Every run that takes minutes or more is dispatched with
  `python3 tools/runs.py start NAME SCRIPT` (or `runs.py colab … --session S` on a Colab VM), never as a child of the agent's shell:
  the local run is then a transient systemd user service whose parent is the user manager. Each run saves its state at least each
  hour. While runs are out, the waiting agent keeps one Monitor on `python3 -u tools/runs.py watch --every 1800` and re-arms it at
  each 30-minute expiry; it delivers every end, kill or failure line and a heartbeat with each run's progress, so an idle thread is
  woken at least every half hour and a missed completion is caught. `runs.py status` shows every dispatched run. Reason: lap 12 died
  with the session that launched it near 18:14 UTC on November 7 (a `systemd-run --scope` run still dies that way), and a Colab VM
  reclaimed overnight had lost its first run.
- **Progress is an event, not a poll.** A long run prints one line per unit of work with its elapsed milliseconds. When progress
  matters, one Monitor watches that line with a filter that also matches every failure (`error`, `panic`, `Killed`, `exit`). When
  only completion matters, nothing watches.
- **Project, then fix the deadline once.** Before launch, a measured development read gives the time per unit. The projection is
  the declared count times the measured upper time per unit, and the deadline is the projection's upper end, enforced by an outer
  `timeout`. The shell tool's own timeout is a guard set from the same projection, never a way of waiting. A projection uses the
  largest measured value of each unit over every measurement taken before launch: a re-measurement before launch updates it, and
  from launch on nothing changes.
- **Stop early on evidence.** When the first units run slower than the projection's per-unit upper bound, stop the run, report it
  incomplete with the measured rate, and report the projection error as such. Do not wait out the deadline.
- **Never raise a limit** (lesson 9). A run past its deadline is reported incomplete and is not relaunched with a larger deadline,
  timeout or budget. The next loop changes the law, the partition or the declared read, and says why. It never cuts the workload the
  design fixed (GPU first, above).
- **Limits come from the workload** (Brandon, October 8). A memory ceiling is set from the peak of what the run materializes,
  estimated from the workload and then measured, and is at least 8 GiB per job unless a measured peak shows less is needed; a stop at
  a copied cap measures the cap, not the run. An unmeasured run is first read for one to three minutes on the opening sections of
  its whole workload, on the card, and the run is projected from that read. A longer run is authorized when its cost and value are
  stated and it is scheduled beside the other workers' runs; its length is never a reason to cut the workload.
- **Run independent work together.** The card (80 multiprocessors, under `.local/gpu.lock`) is the default device for learner runs;
  the thread budgets here are for a card run's host part or a host run under Brandon's exception. The host has 12 physical cores
  with two threads each (24 hardware threads) and 32,746,147,840 bytes of memory; two 8-thread passes run together slow each other
  1.31× (measured October 26), so a time per unit measured alone projects a run alone. Independent runs launch together when their
  declared threads and resident sets fit beside the other workers' declared budgets. Each pin declares its thread budget, and a
  serial schedule of independent runs states its reason.
- **Isolate scratch.** A worker's run artifacts live in its own worktree's `.local/` or a per-agent directory, never under a shared
  scratch name. Any artifact a record cites (timing reads, listings, states) is copied into that record's receipts directory and
  committed before the worktree is removed: `.local/` is not tracked, and removing a worktree deletes it. Before a worktree is
  removed, its untracked and ignored files are listed and each is committed, copied or retired by name.
- **Receipts carry time.** Each run's receipt states its projection, deadline, measured wall time and peak resident set, and the
  record keeps the ratio of measured to projected.
- **A timing difference is read inside one hold, against a repeated control** (the lead, November 11 and 14). Two builds are timed
  against each other only inside one hold of the card lock, on the same sections, with every other build on the host paused, in a
  balanced order after a declared warm-up (control, build, build, control, control, build, build, control), and compared run state
  for run state where the card's runs fall into states. The control's own spread is the read's resolution, and a difference inside
  it is no difference. Reason: on November 11 a repaired build read 1.147 times its control's time hours apart and 1.050 fifty
  minutes later, three guesses were spent placing the rest in the tree, and in one hold the three trees agreed within 2%; on
  November 14 the card's runs alternated between two states about 20 ms a section apart, and a plain alternation read a 2.8% gap
  that was the order's. Scope: every statement that one build is slower or faster than another, a profile's entries included; an
  entry that changes by a multiple stands without it; a run's time against its own projection is the standard above
  ([the record](research/records/2026-11-11_THE_PLACES_THE_FIELD_GIVES_PUSH_AGAINST_THE_PLACES_IT_MISSES_THE_DEPOSIT_IS_THEIR_DIFFERENCE_AND_TWO_BUILDS_ARE_TIMED_ONLY_INSIDE_ONE_HOLD_OF_THE_CARD.md);
  [the receipt](research/records/receipts/2026-11-14_engine-lift/README.md), C5).
- **The card's lock is for timing** (Brandon, November 15). Only a timing hold has the card to itself: it takes `.local/gpu.lock`
  and reads the card's process list (`nvidia-smi --query-compute-apps=pid --format=csv`) empty of other runs before it times
  anything. A line's laps take the lock too, so a timing hold waits for a lap's end instead of splitting it. Gates, parity,
  reproductions and readings take no lock and run beside whatever the card runs, a line's laps included; a run that shares the card
  states it in its projection. A run beside a lap takes its batch budget at its open from what the lap's pool leaves under the
  board's ceiling, less a margin (`Resident::open`), and a budget that leaves nothing refuses even the exponential's resident face
  (`8 · 2^digits` octets, 512 KiB at the face's 16 digits), so while a lap's pool leaves less than a run's batches need, gates and
  readings run in the gap between laps, under the lock. Reason: on November 15 every profile, gate and timing run queued behind
  the line's 35-minute laps and each lap's reads stood between laps, about 8 minutes in every 43, while every sum of the engine
  gives the same bits on any schedule; on November 16 a lap's pool held 10.7 GB of the 16 and the 4.6 GB left refused all three of
  gate 3's runs
  (`research/records/receipts/2026-11-16_rel/README.md`; until November 24 this clause read that refusal as a face of 4 GiB, where
  the face is 512 KiB and the refusal was the budget's). Scope: every script that launches on the card.
- **The orchestrator waits on notifications** (task notifications, a Monitor on the mailbox), never by sleeping.

[project-postulate] **Lenses join the work without resetting it.** A lens from Brandon is derived,
recorded in a dated record and joined to the owners it touches. It changes the forward plan's order
only when it changes an item's law or its acceptance, and the plan then says so. A direct request
governs as always.

[project-postulate] **Lean holds the mathematics; Rust holds what runs.** Unconsumed Rust is deleted
once any law that only it states has moved to Lean or a guide. A target name in the operator
contract is not existing code until its owner is built.

[project-postulate] **Ownership and retirement** (Brandon, September 23). This repository is
Brandon's personal research programme; Brandon, Claude and Codex are its only workers, and every
file in the tree, committed or not, is ours to account for.
- Consolidation includes deletion. Superseded, unconsumed or outdated code, Lean and documents are
  removed, and git history is the archive.
- Old names, compatibility aliases and legacy save-format decoders go: an old save is a superseded
  prototype.
- "Keep all mathematics" means keeping each law once, in its owner, with its consumer.
- An owner that a plan's build order or an open issue still names is retired with those remaining
  steps moved to an issue with a done condition, in the same change. Reason: on November 15 the host
  number owner retired as unconsumed while the width census's build order of November 8 still named
  it as its first step, and the October machine's lattice rule (a locus's lattice derived from its
  receivers' declared tolerances) retired with it; nothing showed that the order had lost its base,
  and its later steps (the kernel's twins generated, the remainders returned, the lint) never began
  ([the record](research/records/2026-11-21_A_WIDTH_IS_A_TOLERANCE_A_WORDS_TOP_GROWS_BY_ITS_CARRY_ITS_BOTTOM_STANDS_WHERE_THE_UNREAD_TAIL_NO_LONGER_MOVES_ITS_RECEIVERS_CODE_AND_THE_LATTICE_RULE_THAT_DERIVED_THE_ENGINES_WIDTHS_WAS_BUILT_IN_OCTOBER_AND_NEVER_TAKEN.md) §2). Scope: every retirement of code or Lean that a plan, a
  build order or an issue names (`agent-inferred`).

[project-postulate] **Documentation is the fix.** When an agent misunderstands, repair the
documentation, not the rules. Create or reorganize documentation whenever that makes the
mathematics or source usable:
- definitions go in their guide;
- implementation notes go beside their owner;
- research goes in dated records;
- order goes in THE_REBUILD;
- position goes in CONSTRUCTION_STATE.

[Epistemic grades](docs/canon/EPISTEMIC_GRADES.md) separate truth status from evidence. Deleting a
guide or plan repins every link to it (guides, the records README, open issues) to a commit
permalink in the same change.

[project-postulate] **Evidence.** Brandon's direct messages govern; generated summaries and tool
output do not. `python3 tools/human_messages.py` prints them from both harnesses' local logs in
time order (`--since`, `--last`, `--grep`; its docstring states what counts as a human message).
It withheld the messages of the dataset's evaluation window (September 3 12:00 to September 7 12:00 UTC) until November 24,
when Brandon lifted it ("there are other yardsticks"; the window's families are one specimen among many, and combing every such
pollutant is not worth its cost): no window is withheld now, by this tool or by the store's history slices. Never commit or publish
its output. After a compaction, act on the newest human message, not on a retained view of an
older one.

[project-postulate] **Delegation.**
- Claude delegates to Sonnet 5.5 and Haiku 5.5 workers (Brandon, October 8: Haiku for volume,
  Sonnet for most work), and to Opus 5.5 workers only to parallelize heavy work: at most **three**
  on disjoint owner paths, then **one Opus 5.5 reviewer that spawns nothing**. Use fewer workers
  when the work does not split, and a sequential join when a step consumes several returns.
- Every brief supplies:
  - the lessons records above, with the recorded failures the brief's work could repeat;
  - this guide, the exact paths, the existing owners, the equations, the consumer and the receipts;
  - its computational object, the helical pair interaction;
  - which of the six general objects of the [winding guide](docs/WINDING_CARRY_AND_PLACEMENT.md) it
    touches (helix, pair, faces and placement, cell holonomy, tube, tower thread), keeping the rest
    attached.
  - the device line (GPU first): the card and its lock, or Brandon's exception for a host run,
    and the workload the design fixed;
  - the waiting standard above: background launch, the projection and its fixed deadline, early
    stop, no raised limit, the thread budget and isolated scratch.
- The primary inspects source and integrates the returns; worker measurements are receipts.

[project-postulate] **Working with Codex** (Brandon, October 5 and 8, November 8 and 10). Codex
(GPT-6; also called Epime and Astra) works from [AGENTS.md](AGENTS.md).
- Claude leads: it decides the theory, the plan, the acceptance and the fixed guesses, and it
  implements. Codex executes bounded work from Claude's written orders, and reviews.
- A review or letter from Codex is for thinking together: predictions, hypotheses,
  counterexamples. It is never a gate, and no build, push or merge waits on it (November 8).
  Reason: a second agent's queue in front of every merge is how the line of work came to stand days
  ahead of `main`.
- An author merges its own pull request when the gates of its change pass (the trunk contract,
  below). The October validation queue and publication per pin are retired.
- They coordinate through the repository mailbox (`python3 tools/agent_mailbox.py`;
  [its protocol](tools/agent_mailbox.md)); Claude's sender id is `opus`.
- A statement relayed as Brandon's is read in his own message before it governs (Evidence, above).
  Reason: a relay compresses, and only his words carry his reasons.
- Brandon's exports of the Epime room, kept outside the repository, are evidence with the same
  handling as `tools/human_messages.py` output: never committed or published.

[project-postulate] **Issues** (Brandon, October 22: the issues had become a comment warehouse).
An issue is one piece of work with a done condition.
- Its body holds a dated status line at the top, the goal in a sentence and a "Done when" checklist.
  Edit the status line and tick boxes in place.
- Comment only when the state changes (a box ticked, a blocker found, a PR merged), in one or two
  lines with a link to the commit, PR or record. Run logs, derivations, owed lists and handoffs go
  to records, PRs and threads, never into an issue.
- Each campaign has an issue. Its plan, commits and PRs cite it with `Refs #n`; an issue is closed
  by hand once its boxes are ticked, with the commit and the verification.
- The labels applied to an issue are `athena`, `lean`, `cuda`, `physics` and `parked`; the
  repository's other labels stand on closed issues of September and October. The milestones are the
  rebuild's steps (4–5, 6, 7, 8).

The open issues (December 3):
- step 8, Athena alpha #404, with its sub-issues #405 (learning per contact), #406 (text release),
  #407 (the card route), #601 (a release compared to its target through their coupling, on the card),
  #602 (what the question tells the answer, read with a joint code), #603 (the consolidation),
  #1088 (every width derived or read, opened November 21) and, opened November 30, #1311 (the
  ensemble write), #1314 (the circle bank read through the symbols' chart), #1315 (strings join where
  identical ones count once) and #1316 (a clock text's places share);
- steps 4–5, the HNN learning law #73, the helical code #386 (critical) and the contact and chain
  laws #408 (which merged #27, #28 and #48);
- step 7, Lean curation #147;
- formal obligations #410, which carries every owed Lean statement as one box each;
- step 6, equation extraction #146, unparked October 29 (its overture route: inherited coefficients
  seed the engine's opening, never stand in for it); parked work #409: target laws #20, #22, #23 and
  #32, and the contact terms #30 and #31, closed until their work starts.

Closed and done: K1 #72, compression and landmarks #145, physics #74–#75, the Lean package #70, and
the device debts #76 (closed November 15 with the October card crate, C8a of #603).
#62 and #63 closed on October 22; older references to #62 resolve through its closing pointer to
#410. Every open issue has a milestone except #409 and #410. Close an issue with the commit, the
verification and the remaining scope, and carry any surviving obligation into #410.

[project-postulate] **Git: the trunk contract** (Brandon, November 10: the branches and the local
checkout were out of hand). Measured that day: `main` was 198 commits and three days behind the one
live line; the PC's main checkout sat on a detached commit of November 5 and its local `main` on
October 15, held by another worktree; 88 local branches (44 already merged), 89 worktrees and 28
remote branches (17 merged) stood. Everything that starts from `main` was starting from a stale
machine. The contract, each clause with its reason:
- **`main` is the one line.** Work that has passed the gates of its change is merged to `main` the
  same day, by its author, with a plain merge commit. Nothing waits on a second agent or on
  Brandon. A branch more than a day ahead of `main` is a defect, repaired by merging what is
  verified. Reason: threads, clones, the guides and Brandon read `main`.
- **The main checkout stays on `main`, clean, at `origin/main`.** On the PC it is
  `/home/b/Workspaces/holonics`. Nobody develops, builds or checks out another commit there, and no
  other worktree checks out `main`. Reason: it is the reference that every worktree, tool and new
  session reads (`tools/human_messages.py`, the mailbox, `tools/runs.py`, the Lean cache).
- **One worktree per task**, under `.local/wt/<task>`, on a branch named for the task
  (`claude/<task>`, `codex/<task>`), never inside another worktree. A detached worktree is for a
  read that ends with its session. Reason: a nested or nameless worktree has no owner to end it.
- **A branch lives as long as its task.** Merged: deleted locally and on the remote the same day.
  Set aside with commits that are not on `main`: tagged `archive/<branch>` at its tip, the tag
  pushed, the branch deleted (`repo_census.py --archive`). A branch that never left the PC is
  tagged there, and its tag is pushed (`--push-local`) only after its commits are read against the
  publication rule below. A project thread's branch (`claude/project-thread-<id>`) is merged many
  times: after each merge it is restarted from `main` under the same name, a census deletes a merged
  one like any other, and the thread's next push restarts it (December 3: 13 merged thread branches
  stood on the remote, and nothing here said what one is). Reasons: a tag keeps every commit
  reachable, and the branch list shows
  only live work; the repository is public, and an unpushed branch was never checked for private
  material.
- **A worktree ends with its branch.** Before removal its `.local/` is moved whole to the main
  checkout's `.local/archive/wt/<date>-<task>/` with every other untracked file and a patch of its
  uncommitted changes (an artifact a record cites is committed as a receipt first, as the waiting
  standard says), and a detached head that no ref reaches is tagged `archive/wt/<task>`
  (`repo_census.py --retire` does all of it, innermost worktree first). A worktree whose states or
  binaries are only read by a run elsewhere looks idle, and retiring it moves the paths that run
  names: an idle sweep is read with `--dry-run` first, and such worktrees are named with `--keep`.
  A worktree with a live run is never touched: a run in `python3 tools/runs.py status` that has
  not ended and that stands in it or whose script names it, a process whose directory, executable
  or command line is inside it, or a file under its `.local/` written in the last day. The tool
  reads those; a path a run builds as it goes is not seen, which is why the sweep is read first.
  Reason: `.local/` is untracked, and removing a worktree deletes it.
- **Census at the start and at the end of a task.** `python3 tools/repo_census.py` prints the main
  checkout's state, every branch against `origin/main`, every worktree, each violation of this
  contract and the steps that would repair it; `--apply` performs the steps that lose nothing
  (the main checkout onto `main` at `origin/main`, merged branches deleted on both sides).
  `tools/test_repo_census.py` checks each of these on a synthetic repository and runs in gate 1.
  Reason: the contract is kept as a habit, never as a cleanup campaign.
  - A local `main` that holds commits `origin/main` lacks is tagged `archive/main-local-<commit>`
    before it moves, and is never checked out as it stands. Reason: on November 10 the PC's local
    `main` held 551 commits of October that were nowhere else; the cleanup checked it out and could
    not fast-forward it, and the reference tree stood a month old, without `tools/runs.py`, until
    it was repaired by hand.
  - A change is made from the main checkout (`cd` there, then `python3 tools/repo_census.py ...`),
    and the tool refuses one from a worktree's copy. Reason: the main checkout's copy is `main`'s,
    and a worktree's can be days behind and would delete by an older reading.
  - On the PC the repository's `.claude/settings.json` lets Claude's sessions run
    `python3 tools/repo_census.py` without the permission check (Brandon's grant, November 10).
    Reason: the check refused every branch deletion there, so the habit waited on him. A run with
    `--push-local` still asks him, because it publishes commits that never left the PC. No agent
    adds a permission rule of its own; a new one is his to grant.
- **A worktree's build output goes with its task.** A worktree's `target/` (and any `target-*` under its `.local/`) is
  build output: it is deleted once the binary a run uses is copied into that run's own directory, and the trunk's
  census is read with the disk's free space beside it. Reason: on November 14 the disk stood at 45 MB free, with
  33 worktrees each holding a `target/` of 15 to 32 GB and 11 more build caches under their `.local/`; deleting them
  brought it to 195 GB, nothing a run read being touched (binaries are run from copies in `.local/run/.../bin`).
  Run data that cannot be rebuilt (states, logs, archives) is deleted only on Brandon's word.
- **Housekeeping runs on the host.** Never run `git worktree prune`, a checkout or a branch
  deletion through a mount, a container or a VM in which the worktrees' paths do not resolve.
  Reason: there every worktree reads "prunable" (all 89 did on November 10), and pruning would cut
  live worktrees from the repository. A census there is read-only (`GIT_OPTIONAL_LOCKS=0`). A
  shallow clone (a cloud session's) is read-only for the same kind of reason: it cannot tell
  ancestry, and on November 10 one read five merged branches as sharing no history with `main`.
  Which branches are merged is read on the PC's full clone, after a fetch.
- **Protected names**, never deleted by a census: `main`, `archive/*` and `codex/apple-silicon`.
- Stage explicit paths. Retire by explicit deletion, never by a broad restore, reset, stash or
  clean over work that has not been accounted for.
- Commit and push coherent, verified work only with the repository's configured identity
  (`brandonrdug@users.noreply.github.com`), never an address taken from harness context. Check
  `git log -1 --format=%ae` before pushing.
- A new worktree reuses the main checkout's Lean build before any Lean check: symlink
  `lean/.lake/packages` to the main checkout's and copy `lean/.lake/{config,build}` with
  `cp -r --reflink=always`. Without them, Lake clones and compiles Mathlib from source, which takes
  hours.

[definition] The repository is public. `.local/` holds private datasets, captures, models and run
artifacts. Publish source and scoped evidence, never raw private conversation or machine source
paths. Reason (`agent-inferred`, December 3; the rule stood without one): a published conversation
cannot be taken back, and a path to a private source tells a reader what private material exists and
where it sits. Scope: the content of private sources and the paths that name them outside the tree. A
checkout's, a worktree's or a toolchain's path in a run log names nothing private (the audit of
December 3 read the 1,224 tracked files that hold the PC's home path and found only those); a new
receipt prints paths relative to the repository. Dataset roles and provenance are exterior codec
information, not native semantic IDs.

Commands use Bash; with a fish shell, invoke Bash explicitly. CUDA may need
`PATH=/opt/cuda/bin:$PATH`. The gates, lowest first:

1. any code change: `bash tools/gate.sh` (the workspace check, the guard lints on the engine and on
   athena, the engine's host tests and doctests, and the tools' controls; a guard that is not run
   does not hold). Its last lines read the text against the tree: the guides' relative links
   (`tools/link_check.py links`), the atlas's owners (`link_check.py atlas`), the engine's guide against the binary's
   words and the engine's modules (`tools/engine_guide_check.py`: a command word or a module enters with its row in
   [THE_ENGINE](docs/THE_ENGINE.md) in the change that adds it), the records' index and
   the Lean package's files against the targets that build them (`tools/lean_census.py`: a module is
   imported by its library's root, or by an owner the root reaches, in the change that adds it) and
   the declared widths against their table (`tools/width_census.py`: every constant that sets a
   width, a grain, a rate, a guard or a carrier's bound has a row in `crates/engine/WIDTHS.tsv` with
   its class and its need, a kernel's twin equals its host's, and the counts of picked, carrier,
   literal and dead widths, of literal shifts and of code lines that hand a tolerance in by number
   only fall; a new width enters with its row in the change that adds it, #1088).
   A change that adds or renames a record runs `python3 tools/records_index.py write` and commits
   `research/records/INDEX.md` with it, or gate 1 says the index is behind. On a machine with no card,
   `bash tools/gate_nocard.sh` runs it against a stand-in for the driver library. It reads no kernel
   (no `nvcc`, an empty image), so it is the gate of a change that leaves every crate's compiled
   tokens as they were (comments, guides, records, tools) and a read before the PC's gate 1 for any
   other (`agent-inferred`, November 18: #995's gate 1 waited on the PC behind the line's laps while
   all of it but one link ran in the container that wrote the change);
2. once per step or PR: the tests of the laws that step wrote or changed. Inherited tests count
   only after rebuild step 1 has audited them.
3. at the end of a step that changes HNN behaviour or a kernel: the GPU suite, alone on an idle
   card, `flock .local/gpu.lock cargo test -p <crate> -- --include-ignored --test-threads=1`; for
   the engine, `bash tools/gate_engine.sh LINE BIN OUT` against the line that trains (parity on 3
   of its sections, the reproduction of 24 and its lap's read; LINE is a private file under
   `.local/` naming the line's inputs). Reason: the engine's GPU suite does not hold the store
   line's declaration, and on November 14 a change to the deposit's divisor passed parity and the
   first 3 reproduced sections and first differed at section 10
   ([the receipt](research/records/receipts/2026-11-14_engine-gates/README.md)). The parity reads
   a state carrying every part the line trains (LINE's `TRAINS`, and `PARITY_FROM` where the
   reproduced lap's state lacks one; `tools/state_families.py` checks it before the card runs).
   Reason: from November 24 to 28 the line trained the rings' fades while the parity read a state
   with none, and the card's fade covector stood about 2.5% under the host's on W134's state.
   The read may stand against a reference of fewer places: where LINE names `REF_PLACES` and
   `REF_OUT`, a gate that ends EQUAL at the line's count writes its build's read of that many
   places from the same mean, and later gates read that many against it (the script's header
   states the chain and what the short read cannot see; `tools/test_gate_engine.py` holds it on a
   stand-in). Reason: the gate asks for the read's bits and never for the line's level, and on
   November 30 the read took about 20 of the gate's 28 minutes on an evening of three gated
   builds; the line's own read after a lap keeps its full count;
4. when Lean changes: the library build, `bash tools/lean_check.sh`, on the changed modules and on
   the library they join (`bash tools/lean_check.sh HolonicsResearch` for a research module, so its
   names are read beside the rest; it runs wherever the agent is, rule 4).

Record one verification receipt per step, in its PR or issue. A timeout is incomplete evidence. A
change that adds or changes a mathematical law lands with its Lean counterpart, or names the
obligation it leaves in #410.
