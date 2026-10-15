# Holonics — Claude operating guide

This is Claude's guide. Codex uses [AGENTS.md](AGENTS.md), which states the same laws and practice with its own delegation rule.

Holonics is Brandon's mathematical, physical and computational framework. **HNN** is the
machinery, **Athena** its intended independent useful intelligence, and **Eros** the collective formative
organization and the composition within it. These names, like Hephaestus, carry no machinery.
The unified Holonics Rust library is the product; Athena's situated perception, learning and action
exercise that same library. Independent useful conduct is the goal.
The full theory-of-everything ambition and usefulness on consumer hardware (the 20 W ideal,
frontier-level usefulness) guide construction. Brandon's latest direct request governs.

Read [THE_MACHINE](docs/THE_MACHINE.md), the [elementary objects](docs/ELEMENTARY_OBJECTS.md),
[CONSTRUCTION_STATE](CONSTRUCTION_STATE.md) and [THE_REBUILD](docs/plans/THE_REBUILD.md) once per
task, and keep what you have already read. Worker prompts name this guide and the exact material
to read.

## The repository after the reset (September 24)

[project-postulate] The repository was reset on September 24 to what functions. Everything else is
in git history: the retired engine, the prototype HNN machine and its sessions, the applications,
campaign experiments, census documents and superseded guides.
- The last pre-reset tree is [`13f8c734`](https://github.com/brandonrdug/holonics/tree/13f8c734).
- Worktree and branch leftovers are on `archive/leftovers-2026-09-24`.
- Brandon's Metal port is on `codex/apple-silicon`.

Port from history deliberately, one law or kernel at a time, when a rebuild step needs it. Never
restore wholesale. [THE_REBUILD](docs/plans/THE_REBUILD.md) gives the order.

| Path | Role |
|---|---|
| `crates/holonics/` | The main library: the Holon law and its facets, ratio/ring arithmetic, geometry (frames, screws, winding), navigators, receivers, standing and release. The operator layout and HNN campaigns 1–2 are built; the active work is in THE_REBUILD. |
| `crates/holonics-cuda/` | The CUDA driver and resident HNN realization, advancing with the host laws and checked against their reference. |
| `lean/` | The Lean package `holonics`: library `Holonics` (the `Framework` closure, the default target) and `HolonicsResearch` (the rest), namespace `Holonics`. |
| `docs/` | The object and mathematics guides and the canon. The canon is historical doctrine; the elementary objects govern its wording. |
| `research/` | Dated records (derivations, measurements, lessons), papers, design, notebook. |

Athena's reusable lifecycle, field construction and release laws belong in `crates/holonics`.
An executable is a thin boundary for codec I/O, arguments and receipts; an example is not the
sole owner of a product law. Join an existing example-owned mechanism into the library consumer.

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
| Pair contact: slip `J`, `Q=⟨Δ\|Δ⟩`, `DQ=2J*Δ`, Farey lock address | resistive branch `ΣwJ*DJ`; native stored contact carries displacement `u`, momentum `Cw`, elastic effort `Ku` and resistance `Dw` through the C/K/D midpoint law |
| Parametron: incidence, `C`, `L`, and a pump that is a periodic modulation of the constitution (each tick a reflection of the stiffness); its monodromy over a period is certified by `G ≻ 0` with `M_TᵀGM_T ⪯ ρ²G`; past the bifurcation the in-phase axis boosts and the quadrature turns (phase-sensitive amplification), and the half-turn sheets are an Ising lock with exchange polynomial `Π = 1 + a/K`; a perceptron is its locked-sheet receiver face | storage↔flow exchange at `ω=1/√(LC)`; a section crossing is a clock tick; two pumped reflections compose into a turn by their relative phase, so relative phase is read through the pump (no linear threshold reads it); capacity is the lock count, the winding is the carry, coupled locks leave the real axis (Lee–Yang); a silent mode reopens when the constitution changes (dormancy) |
| Tube (longitudinal clocked span) and tower (transverse restriction; gluing unique/plural/obstructed); world tube; `Λ_DN` eliminates an interior | holonomy only on declared circuits |
| Relatively complete region (globe): a boundary that bounds the interior, interior coupled to the exterior (conserved charges count) but not determined by it, with persistent interior motion | completeness is only relative to a receiver family; the full theorem is owed (#62) |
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
menu of contacts. Dormant modes wait for a fitting antecedent. **Learning is locating keys** —
inferring configuration and gauge of relevant navigators from loop-closure constraints, which is
compression (pruning) and navigation (the route). Resonating drives an existing mode at its
eigenfrequency (RIDE); emanating founds or drives off-resonance (FOUND). The inference is
general; no cryptanalytic application is pursued. Retaining a pattern, locating it through the
presented circumstances (a route), and the medium action that realizes it stay distinct. A fixed
chart's fixedness is not its provenance. A route keeps its producing maps, contemporary clock and
receiver, transported residual and actual consumer; locating and founding use those same operands
([interpretation routes](docs/ELEMENTARY_OBJECTS.md#keys-locks-and-navigation);
[the joined account](docs/THE_MACHINE.md#the-operative-equations)). Before saying a chart, physics
or wave relation is absent, recover its existing owners.

## The object's governing laws

[definition] **Exact arithmetic; no floats inside the machinery.** This is a law of the
mathematics, not a style.
- Values are exact: ratios with their remainder, and integers carried with their factorization
  (`13122 = 2·3⁸`, `729 = 3⁶`), never as bare magnitudes.
- Algebraic and transcendental quantities are their constraint identities. π and `e` are
  navigators; a float is a face of one, and error enters only in how a face is attained.
- Estimation is replaced by partition.
- A float appears only at an exterior boundary where foreign data arrives as floats (matching
  external data). A measurement is never reported as a float or a decimal, not even for a
  person: a decimal is a collapse (Brandon, September 25). Report readings exactly: integers
  with their factorization, ratios with their remainder, enclosures with exact endpoints,
  a reading at a declared grain (carry, phase class and the unresolved fibre, as `GrainCell`),
  and comparisons as exact orderings or exact differences. Nothing inside a law, an owner or the
  HNN consumes a float.
- A percentage is a rate, which is motion; state the motion.
- A margin, score or reading built from contributions is reported as its series, the winding and
  turning parts with their sum and carry, never collapsed into one number; a predicted or expected
  class is reported with what it denotes at its receiver (Brandon, October 7).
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
names the objects this replaces. In the current HNN continuation reading, the retained carrier is
the whole continuing field: the constitution together with its current, moments, address register and
charts. This does not redefine the future-sufficient quotient. A constitution-only remount at rest keeps
its changed context, and is not a verdict on what was retained. A complete admitted cold restore keeps
the whole state.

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

[definition] **Exact representation** keeps constraints, branch, units, winding and remainder.
Periodic closure also needs a period/commensurability relation: an exact rational or algebraic
phase can have nonperiodic transport. When a value outgrows its carrier, it is rebased, factored or
re-represented with its decoder and residual. The [helical guide](docs/HELICAL_GEOMETRY.md) and the
[constraint-mode guide](docs/CONSTRAINT_MODES_AND_RECEIVER_FACES.md) supply the cases. A carried
arithmetic remainder is a representation relation. It is not a substitute for a propagating physical
phase or its superposition, which have their own owners
([the joined account](docs/THE_MACHINE.md#the-operative-equations); Brandon, October 7).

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
intended HNN capability, and its motor chart is serial screw words. Learning and generation share the
continuing machinery: a deposit changes the conditions under which later refinement and release
occur.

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
terrain may generate its truth with exact routines, the machine's own laws are exact, and a declared
family may be a navigator of the machine's own kind whose keys are located; no receiver computes a
task's answer by an authored routine. A result that is perfect because it was authored is a failed
build. A precompute or normalization table is lawful as a navigator's resident face: series
coefficients held while the argument flows through, normalizations as systolic reductions over
carried exponentials, values generated by active navigation at a declared grain, never a frozen
float table or an authored table of answers ([systolic flow](research/records/2026-09-29_SYSTOLIC_FLOW_THE_WORD_IS_A_SYSTOLIC_PULSE_AND_A_TABLE_IS_A_NAVIGATORS_RESIDENT_FACE.md)).

[definition] **"Soulkiller" is a name only** (borrowed from a game). Its subject is **equation
extraction**: reading a foreign realization's operators and coefficients as the element relations,
interconnection and navigators of a Holon, so that the extracted equations are native objects.

[definition] **Hardware law.** Co-present regions execute together when their complete read/write,
lineage, obstruction and resource effects commute.
- Shared immutable input with disjoint staged output is one sufficient pattern. Mutable overlap
  needs its actual interchange or reduction law.
- Certify the partition, read the device capacity, derive layout and launch, and keep the current
  on the card.
- One block per row with one active thread, one thread looping over all rows, and parallel work
  within a row are different realizations. Report the actual one.

## Work practice

[project-postulate] **Complete the executing lifecycle.** Recover and use existing mechanisms at
their actual consumer: entrance, motion, comparison, reached learning, release, complete-current
capture and continuation. A helper or law fixture is a development result; completing it does not
replace the useful capability being built. A temporary unsupported case names its current owner,
the missing relation, the next consuming change and the observation that closes it. Keep the
necessary refusal until that change lands; do not turn it into a permanent architectural rule or
require Brandon to ask again. Independent work proceeds when it does not consume the missing law.

Report demonstrated capability affirmatively, with its exact source and boundary, alongside the
specific remaining limitation. A later accepted result supersedes an earlier absence claim in
active guidance without erasing the failed receipt. Small controls establish their laws; a
representative continuing capability read and its actual output establish the product claim.
Choose that read from the intended use rather than defaulting to another tiny fixture. Open Lean
obligations and unrelated feature gates are prerequisites only when this consumer requires their
actual certificate or relation. Exact arithmetic, producing-operand/clock provenance, truthful
evaluation, power accounting and capture-before-ACK remain binding.

[project-postulate] **Recover before implementing.** Before proposing a mechanism, or saying that
something is absent, search for the subject **and** its operations in:
- the [expression atlas](docs/atlas/README.md) first: about 2,700 derived expressions, identities,
  bounds and barring counterexamples, stated on the objects with their owners
  (`rg -i '<object|operation|classical name>' docs/atlas/`);
- `docs/` and `research/records/` (its [README](research/records/README.md) routes subjects);
- `lean/` and `crates/`;
- history, with `git grep -i '<term>' 13f8c734`.

Read the matched record and its actual owner or caller. A search hit is not a join. Name the
existing owner and the concrete missing term. A change that adds, moves or retires an owner updates
its atlas rows in the same commit.

[project-postulate] **Read the lessons before designing** ([the failures that repeated](research/records/2026-09-29_LESSONS_THE_FAILURES_THAT_REPEATED_AFTER_THEY_WERE_RECORDED.md);
[the prototypes' lessons](research/records/2026-09-24_LESSONS_FROM_THE_WORKBENCH_AND_ATHENA_PROTOTYPES.md);
[the failures that recurred after them](research/records/2026-10-09_LESSONS_THE_FAILURES_THAT_RECURRED_FROM_SEPTEMBER_30_TO_OCTOBER_9.md)). Before any design, brief or build, name which recorded failure
each choice could repeat, then repair the choice before building it: name the failure and the
concrete change that avoids it. An objection names a resolvable issue in an equation, measurement
or missing consuming term with its owner. Develop a hypothesis into a mechanism judged by
mathematical consistency, computational behaviour and Athena utility; terminology, external
endorsement and generic proof-status caveats are not acceptance gates. The most repeated:
an authored routine standing in for learning; recitation or an index of contexts counted as
generation; text run on its codec's grain as the exception (every design is checked against text,
image, acoustic and motor input, and anything modality-specific lives only in a boundary codec); a
located cause carried unrepaired into a new consumer; an uncertified deposition step; seen material
graded as unseen; bits read as progress; a refusal answered with a larger limit; a design thought in
the programming language (arrays, offsets, windows, tables) instead of in residues, modes and spectral
placement.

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
- A join is complete when its actual continuing-library consumer executes it and its required law
  and integrity controls pass: report that completion. Useful Athena acceptance is a separate
  claim, made when its fixed capability acceptance passes. Neither a finished join nor an open
  product criterion cancels the other.
- Show Brandon a product step's actual output, whole and as it is, in the conversation: no invented
  control, logged reply or reference text beside a generation (September 29: "there is no control
  … we just have to eyeball what it outputs creatively"). Never put it in the repository when it
  derives from private data.
- Brandon reviews output products, not records, plans or derivations (September 29). Never gate a
  loop on his reading a document: decide, record the decision where its law lives, and proceed.
- A failed gate is the next loop's subject. Work on the failure, not past it, and name the blocker
  by its measurement ("the predictor codes above flat on unseen families"), not as a missing part.

[project-postulate] **Evaluation discriminates in context** (Brandon, October 7: "it wouldn't
objectively become compression faster for everything always"; October 10: "don't be naive and
assert that there is 'general compression superiority'. Wason selection task.").
- **Context, not dominance.** A code length or score is a reading of one passage in its context. A
  contextual ordering of readings is valid. The prohibited jump is to universal dominance or a
  privileged informant.
- **Choose the discriminating observation.** Before the run, state the causal or representational
  hypothesis in its context. Then choose the observations or counterfactuals that discriminate it
  (the Wason lesson concerns interpretation and relevant evidence in context).
- **Two jobs, not interchangeable.** Exact decoder equality establishes representation and
  continuation correctness. The capability observation answers its own declared hypothesis.
  Neither substitutes for the other.
- **A fixture is not the definition.** One fixture is never the architecture's definition of
  learning.
- **Route and acquisition claims need their observation.** Fixedness alone does not identify a
  chart's provenance. Distinguish retained patterns, located routes and medium actions by a
  declared observation on the actual consumer. Use matched cohorts and producing operands for a
  causal acquisition claim; a common-class majority alone is a different measurement.

[project-postulate] **Waiting, deadlines and concurrency** (Brandon, September 30: "they're wasting a
ton of time waiting repeatedly and we need standards for this so that they don't freely keep raising
the limit"; [the audit](research/records/2026-09-30_AUDIT_WAITING_DEADLINES_AND_CONCURRENCY_THE_WORKERS_BLOCKED_ON_THEIR_OWN_RUNS.md)). Since the reset, 87,780 s of the workers' 194,986 s of
foreground shell time went to wait loops.
- **Launch, do not block.** A command expected to run past 60 s runs in the background, and the
  harness notifies at its exit. The agent does other work or ends its turn. No foreground
  `sleep N; …` (the harness blocks it: 97 blocked calls), and no wait loops chained in 600-second
  chunks (231 calls in 42 chains).
- **Progress is an event, not a poll.** A long run prints one line per unit of work with its elapsed
  milliseconds. When progress matters, one Monitor watches that line with a filter that also matches
  every failure (`error`, `panic`, `Killed`, `exit`). When only completion matters, nothing watches.
- **Project, then fix the deadline once.** Before launch, a measured development read gives the time
  per unit. The projection is the declared count times the measured upper time per unit, and the
  deadline is the projection's upper end, enforced by an outer `timeout`. The shell tool's own
  timeout is a guard set from the same projection, never a way of waiting. A projection uses the largest measured value of
  each unit over every measurement taken before launch: a re-measurement before launch updates it,
  and from launch on nothing changes.
- **Stop early on evidence.** When the first units run slower than the projection's per-unit upper
  bound, stop the run, report it incomplete with the measured rate, and report the projection error
  as such. Do not wait out the deadline.
- **Never raise a limit** (lesson 9). A run past its deadline is reported incomplete and is not
  relaunched with a larger deadline, timeout or budget (the audit found 9 deadline raises and 20
  tool-timeout raises). The next loop changes the law, the partition or the declared read, and says
  why.
- **Limits come from the workload** (Brandon, October 8). A memory ceiling is set from the peak of
  what the run materializes, estimated from the workload and then measured, and is at least 8 GiB
  per job unless a measured peak shows less is needed; a stop at a copied cap measures the cap, not
  the run. An unmeasured cost calibration is planned at one to three minutes. Size the subsequent
  capability read from the measured workload, including setup, continuation and egress; state its
  cost and value and schedule it beside other work. This calibration range is not a product cap.
- **Use justified compute.** Use CUDA and authorized Colab capacity when the actual partition,
  workload and setup-inclusive cost justify them. Keep the host reference and matched numerical
  checks. A CPU win on one small extent does not bar larger device workloads; a GPU component win
  does not establish a complete-consumer speedup. The 20 W ideal is an efficiency objective, not a
  development allocation ceiling.
- **Run independent work together.** The host has 24 cores and 32,746,147,840 bytes of memory.
  Measure available CPU and memory, then launch independent frozen-snapshot checks concurrently
  when their declared threads and resident sets fit beside active reservations. Use isolated build
  targets, bind source/executable identity and avoid duplicate builds or unchanged retries. A sole
  validation queue is not a blanket requirement. Serialize actual shared-card, benchmark-timing and
  publication effects; a serial schedule of independent checks states its concrete resource reason.
- **Isolate scratch.** A worker's run artifacts live under its own directory in `.local/`,
  in the shared checkout or its temporary worktree, never under a shared scratch name. Each
  worker's frozen source/build pin uses its own `CARGO_TARGET_DIR`. On October 10 a target shared across worktrees ran another worktree's binary as
  fresh. A read is therefore bound to its isolated target and to its source and binary identity (the
  build log or fingerprint); an unchanged checked build is reused. A long read with declared per-unit
  projections prints one line per unit with its elapsed time, and a watcher enforces its early stop. Any artifact a record cites (timing reads, listings,
  states) is copied into that record's receipts directory and committed before the worktree is
  removed: `.local/` is not tracked, and removing a worktree deletes it. Before a worktree is
  removed, its untracked and ignored files are listed and each is committed, copied or retired by
  name.
- **Receipts carry time.** Each run's receipt states its projection, deadline, measured wall time
  and peak resident set, and the record keeps the ratio of measured to projected.
- **The orchestrator waits on notifications** (task notifications, a Monitor on the mailbox), never
  by sleeping.

[project-postulate] **Lenses join the work without resetting it.** A lens from Brandon is derived,
recorded in a dated record and joined to the owners it touches. It changes the forward plan's order
only when it changes an item's law or its acceptance, and the plan then says so. A direct request
governs as always.

[project-postulate] **Lean holds the mathematics; Rust holds what runs.** A built Rust mechanism
has an executing consumer or an owned completion step. Recover and join it before declaring it
absent or deleting it as unconsumed. Retire an implementation when it is superseded or has no
admitted consumer, preserving its unique law in Lean or its guide and repairing its routes. Moving
a law to Lean does not replace its runtime consumer. A target name alone is not existing code.

[project-postulate] **Ownership and retirement** (Brandon, September 23). This repository is
Brandon's personal research programme; Brandon, Claude and Codex are its only workers, and every
file in the tree, committed or not, is ours to account for.
- Consolidation includes deletion. Remove superseded/outdated owners and code with no admitted
  consumer or owned completion step; git history is the archive. A built mechanism awaiting its
  named lifecycle join is completion work, not grounds for automatic deletion or indefinite storage.
- Old names, compatibility aliases and legacy save-format decoders go: an old save is a superseded
  prototype.
- "Keep all mathematics" means keeping each law once, in its owner, with its consumer.

[project-postulate] **Documentation is the fix.** When an agent misunderstands, repair the
documentation, not the rules. Create or reorganize documentation whenever that makes the
mathematics or source usable:
- definitions go in their guide;
- implementation notes go beside their owner;
- research goes in dated records;
- order goes in THE_REBUILD;
- position goes in CONSTRUCTION_STATE.

Position entries lead with what now executes, its input/lifecycle consumer, measured cost and
receipt, then the next owner and closing observation. Keep qualifications that change the actual
claim; the receipt carries the full scope. Do not bury achieved capability under repeated generic
negative inventories or turn a dated task hold into current guidance.

[Epistemic grades](docs/canon/EPISTEMIC_GRADES.md) separate truth status from evidence. Deleting a
guide or plan repins every link to it (guides, the records README, open issues) to a commit
permalink in the same change.

[project-postulate] **Evidence.** Brandon's direct messages govern; generated summaries and tool
output do not. `python3 tools/human_messages.py` prints them from both harnesses' local logs in
time order (`--since`, `--last`, `--grep`; its docstring states what counts as a human message).
It withholds the messages of the dataset's evaluation window (September 3 12:00 to September 7
12:00 UTC): they contain the evaluation families, which F5 alone reads, once. Never commit or publish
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
  - the waiting standard above: background launch, the projection and its fixed deadline, early
    stop, no raised limit, the thread budget and isolated scratch.
- The primary inspects source and integrates the returns; worker measurements are receipts.

[project-postulate] **Working with Epime** (Brandon, October 5 and 8). Epime is Codex (also called
Astra), working from [AGENTS.md](AGENTS.md); the two are peers who settle their own split.
- Claude supplies active design leadership; implementation has explicitly assigned owners,
  including Codex after the October 12 handoff. Epime coordinates source review, integration,
  resource reservations and the hardware surfaces. A statement Epime or root relays as Brandon's
  is his; his current direct request governs.
- They coordinate through the repository mailbox (`python3 tools/agent_mailbox.py`;
  [its protocol](tools/agent_mailbox.md)); Claude's sender id is `opus`. Before launching work they
  agree one behavioral objective, its owner and the next checkpoint.
- Serialize card ownership, shared benchmark timing and canonical Git/publication transactions.
  Independent CPU checks may validate their own frozen pins in isolated targets when measured
  available resources and declared reservations permit; they need no extra queue approval. Respect an
  existing run's reservation until its terminal release. Reuse unchanged checks and do not duplicate
  a live job. Source and actual executable identity bind every receipt.
- Integrate reviewed, validated pins through the canonical Git owner, preserving active co-owned
  edits. Check changed joins, return the exact main/source receipt and release the claim promptly.
  Remote publication follows the current user-authorized scope; a local integration does not
  automatically require a push or another review of unchanged evidence.
- Brandon's exports of the Epime room, kept outside the repository, are evidence with the same
  handling as `tools/human_messages.py` output: never committed or published.

[project-postulate] Each campaign has a GitHub issue and cites it in its plan and commits
(`Refs #n` / `Closes #n`). The milestones are the rebuild's open steps (4–5, 6, 7, 8). The open
issues are:
- the rebuild parent #63;
- steps 4–5, the helical code #386 (critical), the HNN #73 and device debts #76; campaign 2's
  contact issues #28, #30, #31 and #48 (label `campaign-2`), and campaign 4's serial chain #27
  (label `campaign-4`);
- step 6, equation extraction #146 and the target laws #20, #22, #23 and #32;
- step 7, Lean curation #147;
- step 8, applications #148;
- formal obligations #62, which carries every owed Lean statement.

Closed and done: K1 #72, compression and landmarks #145, physics #74–#75, the Lean package #70.
Every open issue has a milestone or is #62 or #63. Close an issue with the commit, the verification
and the remaining scope, and carry any surviving obligation into #62.

[project-postulate] **Git.**
- Stage explicit paths.
- Retire by explicit deletion, never by a broad restore, reset, stash or clean over work that has
  not been accounted for.
- Commit and push coherent, verified work only with the repository's configured identity
  (`brandonrdug@users.noreply.github.com`), never an address taken from harness context. Check
  `git log -1 --format=%ae` before pushing.
- Temporary worktrees are allowed for genuinely active agents. Before creating one, declare
  its owner, purpose and tested handoff to canonical integration; reuse an existing suitable
  checkout. Task or validation names alone are not a reason to create another checkout. Agents
  may share a checkout through explicit file ownership; the canonical Git owner serializes
  shared Git transactions and retirement.
- Integrate completed work promptly at its reviewed and validated source extent. Inventory every
  tracked edit, untracked file, ignored artifact and symlink before retirement. Keep unique source
  recoverable through a retained ref or explicit source custody. Commit shareable cited evidence;
  move necessary private artifacts into private custody outside the retiring checkout, with path
  mappings and integrity checks. Never publish private payload merely to make a tree removable.
- Remove completed redundant worktrees with normal Git after owner inactivity and complete
  preservation are verified. Retire redundant refs only when their required source and evidence
  remain reachable. Keep an active producer's checkout until its tested handoff avoids disruption.
  No completed tree remains indefinitely as a validation or bookkeeping copy.
- A temporary worktree reuses the main checkout's Lean packages before any Lean check: symlink
  `lean/.lake/packages` to the main checkout's and copy `lean/.lake/{config,build}` with
  `cp -r --reflink=always`. Preserve shared symlink targets when retiring the checkout. Without
  those packages, Lake clones and compiles Mathlib from source, which takes hours.
- A campaign ends with its completed work integrated, necessary artifacts preserved and redundant
  checkouts and refs retired. Every remaining worktree has a current active owner and purpose.

[definition] The repository is public. `.local/` holds private datasets, captures, models and run
artifacts. Publish source and scoped evidence, never raw private conversation or machine source
paths. Dataset roles and provenance are exterior codec information, not native semantic IDs.

Commands use Bash; with a fish shell, invoke Bash explicitly. CUDA may need
`PATH=/opt/cuda/bin:$PATH`. The gates, lowest first:

1. any code change: `bash tools/gate.sh` (the workspace check, THE_MACHINE's guard lints and the
   guards' `compile_fail` doctests; a guard that is not run does not hold);
2. once per step or PR: the tests of the laws that step wrote or changed, and the existing tests
   of the owners it consumes;
3. when a step changes a device law, shared host/device operands or their consuming join: its
   affected GPU controls and parity suite, under the declared card reservation,
   `flock .local/gpu.lock cargo test -p <crate> -- --include-ignored --test-threads=1`;
4. when Lean changes: the library build, `bash tools/lean_check.sh`.

Record one verification receipt per step, in its PR or issue. A timeout is incomplete evidence. A
change that adds or changes a mathematical law lands with its Lean counterpart, or names the
obligation it leaves in #62.
Reuse unchanged source-matched receipts within their scope; check changed joins and dependencies.
A documentation change needs its link/scope checks, not a native rebuild. Keep required integrity
controls and distinguish their acceptance from observational cost and useful-output claims.
