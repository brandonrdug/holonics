# The library endgame: one category of Holons, one motion, and nothing frozen

Refs #63 #73 #386 #62. Claude's independent synthesis, October 11, written for Brandon's library-first
instruction (relayed by Epime, 16:17 UTC: "finish the machinery and architecture abstractions for the library
before haphazardly implementing the machine for speech … the thing in question is then always the library
itself and its integration, not the experiment") and his 16:00 message to Claude ("outline the ambitious
end-goal and proper architecture … we actively want the models to learn from failure and **never** be
frozen").

Grades follow [the epistemic grades](../../docs/canon/EPISTEMIC_GRADES.md). Source citations are at
`62f38ff73`. Three read-only source maps (the HNN core; the physical and medium layer; compression,
receivers, aeon and Lean) supplied the caller and refusal inventory, and the primary checked each cited line.

## 0. What Brandon has asked for, read from his messages

[project-postulate] These are his directions, in his order. None of them is new on October 11.

- **September 24 and 28.** Holonic Compression couples resonating modes with terrain. What is built
  "would probably encapsulate Navier-Stokes, not merely utilize NS … but justify it and show where it comes
  from".
- **September 27.** "Aeons and Holarchies are at the top." Parameters are pins: "there, fold or pivot
  around that". "The input data needs to be like structured fluid input that's ready to channel as flux."
- **October 1.** "Pay attention to our abstraction and encapsulation … we've been reviewing individual
  calculations more consistently than enforcing the library abstractions that should be composing."
- **October 5.** "A more rewarding high-level theoretical framework … to accommodate the full networks
  we're engineering seamlessly." Also: "why are library conventions not preventing mistakes like this?"
- **October 7.** "We are not doing well with using Holons as literal data structures and mathematical
  objects."
- **October 9, 03:57.** Build "the whole model … not little-by-little". Use "a category theory or graph
  theory abstract mathematical diagram that is like the blueprint/model … implemented in Rust". It is "a
  morphodynamic circuit". Do not use "port and join types forming a closed vocabulary".
- **October 10.** The ballad notation:
  `[prelude & overture → ballad(s) → coda] == song/story (recursive) == [Holon_{x,y,z}…] × [Epoch_{r,s,t}…]⁻¹ == Holarchy_{[Aeon…]}`.
- **October 11.**
  - Helical encoding and winding motions are pivotal.
  - There is no privileged coda, and no privileged impression of "repair", "error" or "prediction".
  - The models learn from failure and are never frozen.
  - Library first.

## 1. The end goal

[project-postulate; agent-inferred where marked] **The Holonics library is one physical simulator, emulator
and learner.**

- **Medium.** Every medium is a Holon: a law with power ports `H = (K, ∂_A; Π; 𝒟; 𝓔; G; π)`. Every assembly
  is a Holarchy, the joined whole with its constituents retained.
- **Motion.** There is one law of motion, the Dirac-form advance, realized by declared schemes. Each scheme
  keeps its own conserved form and defect.
  - The reference is the exact implicit midpoint (`holon::law::ReferenceHolon`). The HNN's ring element and
    contact transit realize it stage by stage (`hnn::propagation`, equated in `tests/propagation.rs`). The
    whole tick is a different declared scheme: a wave-digital network of the Holons' own midpoint words,
    which conserves wave power rather than the Holarchy's energy (L5b, below).
  - `physics::wave` keeps its staggered telegrapher scheme, its one-neighbour cone and its staggered energy.
  - [counterexample; Epime's review, from the source equations] A midpoint solve would change propagation
    support. On a three-node open chain with unit `C`, `L`, `V = e₀`, `I = 0` and `s = h²/4`, the midpoint's
    far node reads `2s²/[(1+s)(1+3s)]`, which is `2/(17·19)` at `h = 1/2`. The staggered tick's far node
    reads `0`.
  - "One law" is one trait with declared schemes, not one integrator.
- **Learning.** There is one learning law: deposition into the element relations that a comparison's
  covector actually reached, through the adjoint of the operands that produced the forward motion.
- **Time.** Time is aeons, epochs and cycles. An aeon is a 1-chain on the parametric complex. Elapsed time
  is the pairing `⟨ω_R | γ⟩ = windings + phase`, which belongs to the receiver.
- **Encoding.** There is one encoding, the helical code. Strands run on navigator helices with face
  `m = Σ_k Ĝ(τ(k))⁻¹ E(u_k)`, and they are paired by a fixed-point-free involution `σ` through pair contacts.
- **Nothing frozen.** Every structural object has a lawful path to change: material, frames, charts,
  decoders, pairing, the shape of the Holarchy, and its resource budget.

[agent-inferred] **Simulation, emulation and learning are one composition.**

- **Simulation** runs a declared Holarchy forward.
- **Emulation** runs a Holarchy whose keys and constitution were located so that its receipts reproduce
  another realization's. That is equation extraction ("Soulkiller"): foreign operators read as element
  relations, interconnection and navigators.
- **Learning** is that location carried on while the Holarchy keeps running.

[agent-inferred] **Athena is this library running on the world's media.** Its first application shows the
whole stack, because speech is literally a fluid:
- the air is a compressible fluid medium, and the pressure wave is its acoustic mode;
- the vocal tract is a tube, whose `Λ_DN` is its impedance and whose cross-section charts are its area
  function;
- the glottis is a parametron pump, a periodic modulation of the constitution;
- the ear is a bank of rings;
- the transcript is a second strand paired with the acoustic one. That is the intended application, not
  something L2 guarantees: it needs the actual free pairing, the injection transport and independently
  admitted observations. `PairedCarrier`'s derived complementary reverse is not an independent transcript
  (Epime's review).

Learning speech is locating the tube's and pump's keys and depositing into the rings and contacts.
Generation runs the learned Holarchy forward from a prelude and releases the pressure at the radiation
boundary. No routine is authored: each family is a declared navigator of the machine's own kind whose keys
are located (CLAUDE.md, "No catered machinery"). This is the application, built after the library joins in
§6.

## 2. The blueprint as a category

[definition; proved-derived where a Lean owner is named; agent-inferred for the categorical reading] This
diagram is the blueprint Brandon asked for on October 9. It uses no closed vocabulary of port and join types:
any law that passes Holon conformance is an object, and composition is gluing.

| Categorical part | Holonic object | Owner today |
|---|---|---|
| Object | a port signature: power ports with flow and effort units, a frame | `holon::port`, `holon::PortCounts` |
| Morphism | a Holon as a decorated cospan: the ports are the legs; the decoration is the Dirac structure, the element relations and the navigators | `holon::Holon`, `holon::dirac::DiracStructure` |
| Composition | `interconnect`, gluing at shared ports. The composite of Dirac structures is Dirac, and energy and dissipation add | `Holon::interconnect` (`holarchy/mod.rs`), Lean `Holarchy/Join.joinHolon`, `Holon/Law.storageEnergy_blocks` |
| The retained term | the Holarchy: the composite with its factorization kept, an operad term of wiring. This is the "design file": the diagram itself, serializable and changing by commits | `holarchy::Holarchy`; the HNN's chart of it, `hnn::Field` (`Field::holarchy`) |
| Restriction | pushforward along a port map, Kron reduction, `Λ_DN`; the tube and the tower | `holon::restriction`, Lean `Holon/Restriction.pushforwardD_isDirac` |
| The motion functor `Run` | the law on the whole, with no second stepping rule: `Run(H₁ ∘ H₂)` is the joint advance | `holon::law::HolonLaw::{advance, interconnect}`, Lean `Holon/Law.advance_law` |
| The return | the transpose of the executed motion through its producing operands: `Σ g·Δx = λ₀·Δx₀ + Σ λ·z − Σ d·Δx` | `hnn::port` (element and transit ticks), `Reference::compose_return` |
| The material fibre `Θ_H` over each Holon | deposition moves the constitution within its fibre by the certified normal step | `holon::deposition::CertifiedStep`, `hnn::constitution`, Lean `Holon/Deposition` |
| A change of base | founding, release, merge, split and re-chart change the diagram. Each carries a transport square, so the retained moments survive: `E′π = PE`, `Ĝ′P = PĜ`, `A′π = A` give `m′(π∘u) = P m(u)` | the merge square (the [founding record](2026-10-09_A_PROVISIONAL_FOUNDING_IS_A_REVISABLE_FIRST_KEY_AND_ITS_CONSTITUENTS_MERGE_BY_A_SQUARE_AND_SPLIT_ONLY_WHERE_THE_FINER_FACE_WAS_KEPT.md) §5, witnessed over ℚ); population birth, death, merge and split (`receiver::population`) |
| A chart | a natural transformation between an exterior dynamics and the field: `E T = U E`, `D E = ρ`, with the fibre as kernel | `hnn::encoding` (`Encoded::check_step`) |
| A comparison | a ratio of two Holons at a common receiver: `R = Ĝ_(T←H)`, `ℓ = log R` with its winding, covector `R⁻¹dR`. Both sides participate: `I_C(\|H_S⟩, \|H_R⟩) = (\|H′_S⟩, \|H′_R⟩, f_R)` | `ratio`, `receiver::reception::{JointLaw, ReceiverFace}` |
| Time | an aeon is a 1-chain on the parametric complex. A clock is a closed 1-form, an epoch a cut at a section, a cycle a closed aeon | `aeon::{Aeon, Clock, Epochs, Cycle, ClockLift, rate}` |

[agent-inferred] **Plasticity has two directions.** Moving within a fibre is ordinary learning. Moving the
base, with its transport square, is structural learning: new frames, merged or split classes, a founded or
released Holon, a moved chart. The current library implements the first and almost none of the second.
That is the precise content of "never frozen" (§4).

## 3. The ballad notation, read on the objects

[interpretation; agent-inferred] Brandon's October 10 notation, read on owned objects:

| Notation | Object | Owner |
|---|---|---|
| prelude | the navigators' initial configuration: the key, the opening lift point and the opening moment | `hnn::Current`, `SourceMoment::open`, `Reference::mount` |
| overture ("hidden interior + surface wrapping around it") | the relatively complete region: a boundary that bounds an interior coupled to, but not determined by, its exterior | the globe of the elementary objects (theorem owed, #62); `fluid.boundary-memory` and `fluid.boundary-reduction` in the atlas |
| ballad (dances, motions, swings, spins) | a strand's passage through the field: each move factors as turn · boost · shear (`SL(2)`), and a dance is a paired strand | `Geometry/Motion`, `hnn::moment` ingest, `hnn::paired` |
| coda (tail, code length literal, pinch, squeeze) | the aeon boundary at a receiver's section, carrying the actual interior and its remainder across it. A collapse onto a retention quotient (squeeze), an elimination of the interior (pinch: `Λ_DN` needs a balanced interior and an invertible interior block, atlas `tube.dn-elimination`; a persistent interior needs its state realization `z(t) = e^{tD}z₀ + ∫e^{(t−s)D}[Cx(s) + g(s)]ds`) and a literal code length are each separately certified readings at that boundary, never implied by the section arrival alone (Epime's review) | `Reference::close_aeon`, `hnn::retention`, `aeon::EnclosedLedger`'s `LiteralComparison` where a coded reading is declared |
| song or story, recursive | a coda's released boundary is the next prelude, and aeons concatenate | `Aeon::concat` |
| `[Holon_{x,y,z}…] × [Epoch_{r,s,t}…]⁻¹` | spatial groups read per temporal groups: a rate, a Holon's motion read against a receiver's clock | `aeon::rate`, `rate_through` |
| `θ, φ, α` (spin) | the screw frame's turn, precession and twist: a navigator's frame transport | `geometry::screw`, `navigator` |

[project-postulate; Brandon, October 11] **There is no privileged coda.** Every receiver has its own sections,
so codas are plural and receiver-relative. Today's code closes one aeon at the joint clock's carry-out
(`ExecutionPort::close_aeon`); that is one receiver's coda among many. Likewise "repair", "error" and
"prediction" are not privileged:
- a comparison is a ratio of two participating Holons;
- the "target" of `ExecutionPort::compare` is the other participant;
- a held release, a refusal or a failed comparison is a reading with its fibre, which the library returns
  and deposits from rather than discards.

[proved-derived; Lean `Foundation/RelationLadder.theSongIsTheFamilyNotOneEnactment`, atlas
`holon.song-is-a-family`] **The song is already a receiver-relative object in Lean.** Two different
enactments have equal potential for the musical receiver (`songSituation`), and an absolute receiver
separates them. A song is the family its receiver cannot tell apart, not one enactment. No Rust owner
consumes it (`ELEMENTARY_OBJECTS.md:167`, "No musical consumer is certified"). The linking number of the
duplex passage has a Lean owner (`Transport/HelicalCode.duplex_passage_linking`) and no Rust one, and the
carry word (`Aeon/Clock/CarryWord`) has no Rust `carry_word`.

[proved-derived for each owner; agent-inferred for their identification, which no consumer yet joins]
**The helical code and the fluid read one kind of invariant.** Fluid helicity is `H(Γ) = Σ_{i,j} lk(i, j) Γ_i Γ_j`, and Kelvin's circulation is the
pairing `Γ(γ) = ⟨u♭ | γ⟩` of the velocity coholon with a material cycle. The helical code's aeon charge on
closed strands is their linking number, and elapsed time is the pairing `⟨ω_R | γ⟩`. These are the same
coholon–cycle pairing read on two media. [agent-inferred] Winding is therefore the shared coordinate of
encoding, time and flow, not a decoration of the encoding.

## 3b. The circuit, the valve and the globe (Brandon, October 11, 16:56)

[project-postulate] Brandon, verbatim:

> morphodynamic circuit, variable voltage sources and modulating "valve" like networking, it is not a naive
> valve where you are simply reducing the voltage by "tightening" either, the tube projects unto a globe with
> contuining planar potentials about the globes, the actual globe as a field reflects perturbing waves and
> information transport, those perturbing waves are of particular spectral modes like atomic spectra, that is
> the information that is perceived.

[interpretation; agent-inferred; each owner named] Read on owned objects:

| Lens | Object | Owner |
|---|---|---|
| morphodynamic circuit | the Holarchy as a port circuit whose wiring itself changes: base changes (founding, release, merge, split) with their transport squares, beside the material moving in its fibre (§2) | `holarchy::Holarchy`, `Holon::interconnect`; the merge square |
| variable voltage sources | effort sources at ports driven by strands, and pumped parametrons whose stored energy is modulated per tick | `hnn::moment` (`open_storage`), `hnn::ring::PumpDeclaration` |
| a valve that is not a tightening | the junction is a scattering involution about its participation anchor, `o = 2v − a`, `S² = I`, energy kept (`(2, 1) ↦ (1/2, 3/2)`, energy `7 = 7`). Its weights `G_a/(Y_r + ΣG)` are opened by phase alignment through `κ_a = 2^(−β_a Q_a/2)`. It routes and reflects rather than dissipating; dissipation is the separate `D` term (`wave.scattering-rotation`). The pump is phase-sensitive: the in-phase axis boosts and the quadrature turns. | `hnn::propagation` (`scattering_about`, `participation`); atlas `wave.two-port-involution`, `wave.scattering-rotation`; Lean `Objects/Parametron` |
| the tube projects onto a globe with continuing planar potentials | the tube's end section meets a relatively complete region's boundary. The boundary data are its planar potentials, carried continuously, and the globe answers through its boundary row after interior elimination (`Λ_DN`, a Schur complement) | atlas `coupling.reflection-schur`, `tube.dn-elimination`; Lean `Objects/RelativeCompleteness` |
| the globe reflects perturbing waves of particular spectral modes, which is what is perceived | perception is the spectral content of the globe's reflection. The reflected wave resonates at the interior's modes (its lines, as in atomic spectra), and a receiver reads which modes an arrival excited. This is "hearing the shape" (`fractal.minkowski-spectral-asymptotic`, `rh.inverse-spectral-fractal-string`) | `hnn::wave::ModalReader`; `hnn::ring::ReceivingBank`; atlas `rh.modular-scattering-residual` (the scattering phase as one instance) |

[proved-standard: Fettweis's wave digital filters; agent-inferred: the identification, read from `hnn::propagation`]
**The morphodynamic circuit is a wave digital filter** (the rebuild's construction record of September 28
already names the junction "the wave-digital parallel adaptor"). The HNN tick is a wave digital circuit:
- **Junction.** The ring junction `v_r = (Y_r s_r + Σ_a G_a a_(r←a))/(Y_r + Σ_a G_a)`, `o = 2v − a`, is Fettweis's
  parallel adaptor: a lossless scattering junction whose port conductances are the storage's `Y_r` and each
  contact's `G_a`. This is the valve that is not a tightening.
- **Ring element.** `(I − ½K)s′ = (I + ½K)b + W_c c` is the reactive element's bilinear (trapezoidal, Cayley)
  step.
- **Contact.** Each contact carries a one-tick delay between a junction's output and the next arrival.

[proved-derived by L5b, which refuted the identification above] What holds exactly, and what does not
(`hnn::tests::wave_digital`; [record](2026-10-11_THE_TICK_IS_A_WAVE_DIGITAL_NETWORK_OF_HOLON_WORDS_AND_NOT_THE_MIDPOINT_OF_ITS_HOLARCHY.md)):
- **What holds.**
  - The junction is the scattering chart of the Kirchhoff node (`DiracStructure::kirchhoff` of a column of
    ones).
  - Each ring's next anchor is its node law's midpoint word at the step's averaged arrivals.
  - The tick is the ordered composition of the Holons' own midpoint words with unit-delay links.
  - A bare contact is a unit element, and the tick has order four (`T⁴ = I` at `Y = G`).
- **What does not hold: the tick is not the midpoint advance of `Field::holarchy`.**
  - Its spectrum carries the eigenvalue `−1`, which no Cayley transform has.
  - It conserves the wave power `P`, not the Holarchy's `E` (`E` moves from `1/8` to `109/392` in one
    tick).
  - On a three-ring chain it leaves the far ring at rest where the midpoint reaches `1/48`.
  - Its oscillating pair is strictly slower at every admittance.
- **What follows.** The tick needs its own declared wave-digital scheme as a `HolonLaw`. Claude's identification
  is withdrawn.

[agent-inferred] **What it changes.** It changes L7's law, and it gives G4 (the receiving tree is not a Holon at
ports) its native form. A receiver is a globe, a Holon with an interior behind a boundary port, and its reading
is the modal decomposition of what it reflects.
- **Exact form.** Spectral receiving is the source–mode–receiver response, not one spectrum or a total energy.
  It is the causal chord `H(s) = C(sI − A)⁻¹B`, with its residues and its source and read supports. Its exact
  poles live in `ratio::polynomial` and Lean `Foundation/CausalChord`. An arrival's perceived content is its
  residues on the excited modes at the receiver's grain.
- [counterexample; Epime's review] A gain is not a response. The passive skew laws `A₁ = [[0, −1], [1, 0]]`
  and `A₂ = [[0, −2], [2, 0]]`, with `B = e₀`, `C = e₀ᵀ`, give `H₁ = s/(s² + 1)` and `H₂ = s/(s² + 4)`. Their
  ratio is `2/5` at `s = 1` and `5/8` at `s = 2`, so no constant gain maps one response to the other.
- **What the lens does not license** (Epime's review):
  - The projection onto the globe is a restriction of fields and ports (`holon::restriction::PortMap`: flow
    pushed by `P`, effort pulled by `Pᵀ`, power kept), never an effort multiplier.
    - `LinearRestriction` keeps the residual `r = x − σ(πx)`.
    - Moving geometry needs `ẏ = π̇x + πẋ` and the square `π̇ + πA = A′π`, or the field's full residual.
  - The junction is already a full reflected-wave operator (`scattering_about`: `2v − a`, `2v − s`). Replacing
    it by `output = g·input` would lose the returning paths and their interference.
  - The ring gains `C = g_C²C₀`, `K = g_K²K₀`, `D = g_D²D₀`, `p = g_P²p₀` are constitutive coordinates that move
    frequency, damping, phase and pump, not output attenuation. A PCM render gain is an exterior face only.
  - The globe keeps a continuing boundary potential and interior. `physics::fluid::body`'s lifted planar
    potentials prove only a necessary zero-net-emission condition, not relative completeness.
  - A modulating interaction books its pump work `½⟨u, (K_t − K_prev)u⟩`, its reflection and its chart motion
    (`ReceiverFace`, `FaceMotion`).
- **Where it lives.** The ring bank is one such globe already: each ring a mode, and the bank's reading which
  rings an arrival excited. The landmark tree stays a family in the receiving population until its modal globe
  form is built.
- **Not claimed here.** The full globe theorem (#62) and an atomic-spectrum identification.

## 3c. Cones, necks and colour (Brandon, October 11, 17:02)

[project-postulate] Brandon, verbatim:

> relativity comes in with the tubes, the direction you're going in is converging as a cone where you are
> effectively the coda of the emanating perturbation, you appear as a tail to something you move toward because you
> are propagating light but you are also experiencing their emanation converge toward you, there are chaining
> holographic cones like hourglasses/necks where the varying spectral perturbations wind around the cones with
> characteristic geometries in their frequencies and crossing patterns, I think our color theorems kick-in there and
> that's where the spectral gaps are actually perceived and measured; whatever the object I'm going for with the
> friction and toroidal/helical intersecting geometries and waves is here mathematically is the same thing you'd
> ultimately come to in order to describe consciousness and qualia about intersecting rays/waves of action
> transport.

[interpretation; agent-inferred; each owner named] Read on owned objects:

| Lens | Object | Owner |
|---|---|---|
| relativity comes in with the tubes | the tube's causal cone: every run's change stays within one hop per tick (`supp(run_n x − run_n y) ⊆ [lo − n, hi + n]`). A boost is the Doppler chart `(u, v) ↦ (ku, k⁻¹v)`, and speeds stay below the ladder speed `1/√(L′C′)` | atlas `wave.lattice-cone`, `lorentz.doppler-ratio-chart`, `lorentz.velocity-cone`, `em.light-speed-constitution` |
| you are the coda of the emanating perturbation | a receiver is the apex of its past cone, where the emanations it receives converge, and the base of its future cone. Reception changes both participants (`I_C(\|H_S⟩, \|H_R⟩)`), so every receiver is at once a coda (the tail of what reaches it) and a prelude (its own emanation) | `receiver::reception`; §3's plural codas |
| chaining holographic cones like hourglasses and necks | a neck of inner width `r` bounds every transfer through it, `rank(C X B) ≤ r`; a pinhole is rank one. A point focus has transverse extent `0` and angular extent `> 0`, with phase area unchanged: at the waist position turns into angle, and what passes is carried as angular (spectral) content | atlas `tube.neck-rank-bound`, `tube.full-rank-ports-read-neck`, `tube.point-focus-angular-spread`, `tube.closed-neck-silent` |
| spectral perturbations wind around the cones with crossing patterns | strands on helices crossing at contacts. Crossing changes move the linking number by `±2`, and a duplex passage carries its linking | Lean `Transport/HelicalCode.{sum_crossingChange_eq_pm_two, duplex_passage_linking}` |
| our colour theorems | two owners: (1) colour as a receiver's projection of a spectrum, where `(1, i)` and `(i, 1)` have equal colour and different timbre (metamers are the receiver's kernel on spectra); (2) quandle colourings of crossing diagrams, where the pivot fixes itself and self-distributivity interchanges crossings | atlas `wave.metamer-unison`, `coupling.holonic-unknotting`; Lean `Geometry/HolonicUnknotting` |
| where spectral gaps are perceived and measured | at the neck: the neck's rank bound and the receiver's metamer quotient decide which spectral distinctions cross. A gap is perceived where the modes on its two sides map to different colours through the neck | the two rows above; §3b's causal chord |
| consciousness and qualia | Brandon's intended reading of the same object: intersecting rays and waves of action transport. It is recorded as his ontology, not as a claim of this record | none; no owner is asserted |

[definition; Epime's review] The cone in this reading is the propagation's support cone (`wave.lattice-cone`),
which is a causal relation. Lean's `LightCone` is a coordinate carrier for any displacement: `Boost.lean:332–345`
admits every ordered event pair, so the type certifies no causal admission. Any physical arrival keeps its
propagation relation and future orientation.

[agent-inferred] **What it changes.** It adds two terms to L7's globe receiver.
- **The neck.** A receiver behind a neck of inner width `r` reports at most `r` independent modal readings
  (`tube.neck-rank-bound`).
- **The colour.** Its perceived classes are the metamer classes of the spectra it receives: the receiver's
  kernel on spectra, reported explicitly, never hidden in a scalar.
- **Acceptance.** L7's acceptance gains a third observation: two different spectra of equal colour at the receiver
  are reported as one perceived class, with their difference in the kernel, and a spectral gap through a pinhole
  is read as rank one.

## 3d. Sparse binding and the foil, as ontology (Brandon, October 11, 17:20)

[project-postulate] Brandon: "it's ultimately just sparse binding + counter-factuals (foil)". He continues: the
more powerful techniques "would come from propagating the minor differences that are more important and compound
into more concentrated information … while simultaneously 'filtering' the irrelevant shit away"; and "the signals
literally propagate through a network of tubes and diffuse such that they only overlap and superpose with further
complex propagation when it is literally relevant and physically possible". The two phrases are not to become
labelled mechanisms. They name what the machine already does ontologically.

[interpretation; agent-inferred; each owner named] They are already laws of the library:

| His words | The law | Owner |
|---|---|---|
| signals overlap and superpose only where relevant and physically possible (sparse binding) | a change moves one hop per tick inside its cone, and there is no global solve. A contact's conductance opens only where its rings' phases align, `κ_a = 2^(−β_a Q_a/2)`. A return reaches only the loci in the receiver's reached diamond (the L2 strand's port lay outside it at depth 2), and deposition changes only the loci a covector actually reached | atlas `wave.lattice-cone`; `hnn::propagation` (`path_attenuation`, the junction); the reached `Diamond`; the deposition law |
| propagating the minor differences (the foil, the counterfactual) | only the change propagates: `run_n x − x = run_n(src − s̄)0`, so a receiver reads nothing until the first change arrives. Learning lives on the news `κ = S ⊖ E`, the arrival against the participant's own free continuation (what would have happened with nothing arriving), and what is already predicted cancels | atlas `wave.radiation-is-the-change`; `hnn::Reference::endpoint_free` and the news face (atlas `hnn.endpoint-news-face`); CLAUDE.md, "The classical loss is the perceived difference" |
| filtering the irrelevant away | differences no admitted receiver distinguishes are quotiented (the kernel); a neck caps a transfer's rank; a receiver's metamers are its kernel on spectra | the retention contract; atlas `tube.neck-rank-bound`, `wave.metamer-unison` |

[agent-inferred] **What it changes.** It confirms the plan's direction and sharpens one law.
- **The comparison's law.** The counterfactual is each participant's own free continuation, not an authored
  baseline. The free read (`endpoint_free`) exists today for a driven endpoint only. L7's globe receiver and
  L4's ordered publication read arrivals as news against the participant's free continuation, wherever that
  continuation has an executable owner.
- **Owners keep the sparsity.** No owner may introduce a dense all-to-all binding: every new coupling is a
  contact with its phase-opened conductance, inside a cone.
- [definition; Epime's recovery] **The cone limits support, not yet work (G11).** `Word::tick` visits every
  declared ring and contact in indexed passes. The causal cone and `Diamond` therefore bound what changes, not
  what is computed, so the execution is not yet proportional to the active frontier.
  - The join owed: a tick whose visited set is the active frontier, the rings and contacts within one hop of a
    nonzero change, with the work receipt showing the visited count.
  - This is the sparse-binding law made executable, and the 20 W ideal's first term.
  - Conditions (Epime's review):
    - **Exact quiescence first.** A first form skips only rings and contacts whose inputs, states and
      remainders are exactly zero, so it omits no term and the values are unchanged.
    - **Frontier maintained, not scanned.** The frontier is carried from tick to tick: one hop past the last
      nonzero change, plus every pumped, driven or recorded ring. The gate work is then proportional to the
      frontier, not to the field.
    - **An omitted small term carries its residual** through the admitted receiver bound. A finite gain
      certificate is neither an accuracy certificate nor an infinite-future one.
    - **Separate work counts.** Report gate work, message work, chart costs and bit and storage work apart.
      The old `SparseParallelBind`'s `n(n−1)/2` gate work is the caution against reporting skipped messages as
      routing.
    - **The transpose follows.** The returned transpose visits the same frontier, stored waves, clocks, pumps
      and receiver changes included.
- **Transport is covariant, not a score.**
  - Differences compound through the actual transport product and the constitutive return, not through a large
    association score (`HNN/Propagation.word_variation_exact`).
  - The source innovation and a received comparison covector are distinct types until a metric or calibration
    square joins them (Lean `SourceReceiverReturn`).
  - What is not observed is not contradicted (`WorldModel::predict` constrains no undeclared face).
  - L1's confidence forgetting must never silently erase a presently unobserved distinction while calling
    itself compression.
- **Recovered precedents.**
  - The laboratory's `COMPUTATIONAL_BRAIN_HYPOTHESIS.md` (`f53bc65a`, sections 1 and 3) describes distinct
    entrances, thin propagating supports and local superposition where routes intersect. It is graded a
    hypothesis there.
  - Its `sparse_bind.py` skipped the expensive messages at unfired positions but still enumerated every pair
    quadratically. That is experience, not a realization, and none of its float or controller machinery
    enters.
- **The foil's existing consumers.** `physical::action::WorldModel` filters affine fibres from actual waves.
  `coupled_prospect` runs the prepared Word against each candidate's response. `word/action_return.rs` returns
  the phase and magnitude comparison through the native and World transposes. A separate "foil" module would
  add no law.

[project-postulate] Brandon, 17:25: "I'm describing the 'free energy principle'". [interpretation; agent-inferred]
Its terms are owned objects here:
- **The Markov blanket** is the globe's boundary: a relatively complete region whose interior is coupled to its
  exterior but not determined by it (Lean `Objects/RelativeCompleteness`).
- **The prediction** is the participant's own free continuation. There is no separate generative model: the
  field's dynamics are the model.
- **The prediction error and surprise** are the news `κ = S ⊖ E`, `−log₂ p̂` at the receiver's section.
- **The variational free energy** is the physical reading `F(p) − F(q) = k_B T · D(p‖q)` (CLAUDE.md,
  "Cross-entropy is physical").
- **Perception** is deposition from the news.
- **Active inference** is situated navigator inference and the committed action with its returned arrival
  (R6).

Brandon's ontology departs from the usual statement in three ways, and the library follows his:
- the comparison is a ratio of two participating Holons, and both change;
- free energy is a receiver-relative reading, never one global objective;
- the model is never frozen.

## 3e. Blankets, strokes and lengths (Brandon, October 11, 17:30)

[project-postulate] Brandon: a Markov blanket is "a markov chain that defines surface area", like intertwining
knots and fabric; "there are many blankets and there are unicursal needles/strokes being woven together between
them, they are all potential fields, the unicursal strokes are like lightning strikes by lightning leaders". This
is what he has meant by "manifold", by integrating gyroparallelograms, and by curvy or coarse surface areas. It
bears on light cones, on coarse graining in spacetime, and on "what 'lengths' are in general".

[interpretation; agent-inferred; each owner named] Read on owned objects:

| His words | Object | Owner |
|---|---|---|
| a blanket: a Markov chain that defines a surface | a codimension-one surface of the field's complex, a receiver's section: a cut whose crossings are the epochs, counted as flux through it. Its Markov property is exact screening. For a Gaussian field, two sides are conditionally independent given the blanket exactly when the precision's cross block vanishes, and eliminating one side gives the blanket's own law: the Schur complement, the boundary row after interior elimination (`Λ_DN`). A blanket of coupling rank `r` passes at most rank `r` | `aeon::Epochs` (`signed_count_is_flux`, `ring_count_is_flux`); atlas `coupling.reflection-schur`, `tube.neck-rank-bound`; Lean `Objects/RelativeCompleteness` |
| many blankets, all potential fields | a family of sections: each the support of a cochain (a potential), nested across grains as a tower | `aeon::EpochTower`; `holon::restriction::tower`; Lean `Aeon/Clock/Epoch.coarsen_tower` |
| unicursal strokes woven between them, like lightning leaders | strands: 1-chains drawn in one stroke on navigator helices, crossing the blankets. Each crossing is a section crossing, and the weave is their linking. A leader is a path founded by drift and breakdown, so a stroke is founded where the medium's threshold is passed | atlas `em.streamer-drift`, `heat.leader-breakdown`; the helical code; Lean `Transport/HelicalCode.duplex_passage_linking` |
| integrating gyroparallelograms; curvy or coarse surface areas | a surface's area is its 2-chain paired with an area form, summed face by face. A face's holonomy is the gyroparallelogram's defect, and the area is read at a declared grain | atlas `frame.gyroparallelogram`, `holonomy.cell-face`; Stokes `⟨dȞ, H⟩ = ⟨Ȟ, ∂H⟩` (Lean `Objects/Pairing.coordinate_stokes`) |
| what lengths are; coarse graining in spacetime | a length is a pairing of a path with a 1-form at a grain: elapsed time is `⟨ω_R \| γ⟩` with the receiver's clock. A fractal string's length depends on the grain through its Minkowski content | `aeon::reading`; atlas `fractal.minkowski-spectral-asymptotic` |

[agent-inferred] **What it changes.** It names the globe's boundary and the receiver's section as one object:
the blanket. L7's globe receiver reads its arrival through its blanket, so the neck rank, the metamer kernel and
the Schur elimination are three readings of that one blanket. No new owner is implied.

## 3f. Charts that breathe; tubes, globes and blankets as roles (Brandon, October 11, 17:35)

[project-postulate] Brandon asks whether chart transitions "are meant to breathe": cycles of charts as domains and
ranges, "when is this folded or unfolded". Folded and compressed is cheaper to transport; unfolded is more expensive,
"if you can transport it in that form at all without it disrupting the network or being denatured itself". Media
fold and unfold too. "When are things tubes and when are they globes, when are they fabrics/blankets/manifolds in
which we are arcing lightning between". Smith charts and the centre of the tube. The relativity of the small.

[interpretation; agent-inferred; each owner named] Read on owned objects:
- **Charts breathe: a cycle in the base.** A fold is a merge: the moment carries through `π` with
  `m′(π∘u) = P m(u)`, quotienting what no admitted future distinguishes (L3). An unfold is a split: a forward
  founding from later arrivals, with the fibre `P⁻¹(m)` held meanwhile. A fold quotients a whole rotation orbit:
  L3's folded chart kept rank `6` of `12`, so it carries fewer coordinates and is cheaper. The cycle runs at aeon
  boundaries, folding where the kernel admits it and unfolding where a receiver needs the distinction. It is a
  cycle of the base (§2), beside the material's motion in its fibre.
- **"Denatured" is the neck's rank bound.** An unfolded representation of rank above a neck's inner width `r`
  cannot cross it without loss: `rank(C X B) ≤ r` (`tube.neck-rank-bound`). What does not fit goes into the
  residual. Folding is therefore necessary to pass a narrow neck, but not sufficient (Epime's review).
  - Intact passage needs the actual factorization, a square commuting with the admitted source and with every
    future and variation consumer, with the mismatch residual propagated. A neck can still kill one of the
    retained coordinates.
  - The residual kept for reopening (`LinearRestriction`'s `r = x − σπx`) can cost more storage than the fold
    saves in transport, and is accounted locally.
  - Three things are distinct and do not share a rank-only certificate: an invertible re-expression, an
    information-preserving fold carrying its reopening fibre, and an actual change of constitution, incidence
    or routes.
- **Tube, globe and blanket are roles of one Holon, set by its declared ports and sections.** It is a tube when
  read longitudinally, as transfer between cross-sections. It is a globe when its boundary bounds an interior
  that is coupled but not determined (relative completeness). It is a blanket when read as the separating
  section whose crossings are epochs (§3e). One medium can be each, to different receivers.
- **The Smith chart and the tube's centre.** The two-port reflection coefficient `(y₁ − y₂)/(y₁ + y₂)` is Smith's
  `Γ`, a Möbius image of the impedance plane in the unit disk, and the element's Cayley step is the same kind of
  map (`wave.two-port-involution`; `ratio::disk`, `ratio::Disk`). The centre of the chart is the matched port,
  `y₁ = y₂`, where nothing reflects and everything transmits at the line's own speed `1/√(L′C′)`
  (`em.light-speed-constitution`).
- **The relativity of the small.** Inside a medium, the constitution is the metric: the ladder speed varies with
  `L′` and `C′`, rays bend where it varies, and a lattice has a spectral dimension read from its heat trace
  (`heat.spectral-dimension`). An observer of the small reads gravity as the medium's varying constitution. It is
  recorded as his ontology; no gravitational identification is claimed.

[agent-inferred; each driver at its owner] **What drives the breathing.** A re-expression only represents a
transition. The transitions are driven by physical events:

| Transition | What drives it | What survives | Who sets tolerance | Where its cost returns |
|---|---|---|---|---|
| **fold** (merge, retention collapse, dormancy) | a coda: a receiver's section crossing closes an aeon, and the collapse quotients what no admitted receiver distinguishes (`retention::collapse`, over the union of admitted receivers). Carrier pressure, when the constitution outgrows `B_Θ`, triggers re-representation (L1). A merge is admitted only where the clock is kept and a whole rotation orbit is quotiented (L3) | the address and key with its continued phase (`receiver::population::dormancy`), the fibre `P⁻¹(m)`, species seeds, the restriction residual `r = x − σπx` | the receiver whose section closed, at its declared tolerance and grain, joined over the admitted family | released remainders and the cokernel are reported; the first law's ledger books deposition and release (`aeon::EnclosedLedger`) |
| **unfold** (split, founding, reopening) | (1) an arrival whose news lands in a folded fibre: the comparison's residual on `P⁻¹(m)`, read as the excess code at the receiver; a population birth from a reached residual (`receiver::population::birth`, Lean `Compression/Landmark/Context/Birth.founding_intertwines`); (2) a constitutive change that reopens a silent mode (`Objects/Parametron.dormant_mode_reopens`): a pump, a source or a deposit | the held fibre becomes the founded chart's initial span; nothing discarded is recovered, and the founding learns from new arrivals | the receiver that distinguished the arrival | the founded chart's description charge (`Field::describe`), and the founding's deposition work |
| **medium shape**: tube ↔ globe ↔ blanket | contacts opening and closing. These are drivers. `BreakReceipt` books a declared parting's energy, work and surface cost, and `heat.leader-breakdown` is a guide-level standard model; neither is yet a native selector or founder of new incidence. Conductance opens with phase alignment (`κ = 2^(−βQ/2)`), locks and breaks fire at their declared bounds (`hnn::contact::{ContactLock, BreakReceipt}`), and flux founds paths where the constitution passes threshold (`heat.leader-breakdown`: `Θ ← Θ + Γ(j)`, growth on frontier cells). A tube becomes a globe when a closing contact bounds an interior; a globe opens into a tube through a new neck | the medium's own state and constitution, continuing; the role is the receiver's reading of the new incidence | the receiver whose declared ports read the new role | the change of stored energy at each commit (`commit_balance`), the pump work `½⟨u, (K_t − K_prev)u⟩`, and the break's parting work |

[definition; Epime's review] **The controller is the open term.** A changing shape is no type obstruction: Lean
`DependentMachineLearningCarrier` already lets conduct pass between carriers of different shapes (`nextShape`,
totalized as a Sigma type). What is not located is the controller law. Nothing yet selects the shape and routes
from the current constitution, the receivers' needs and the attained residual, with the physical, time, work and
overlap obligations that selection carries. The table above names the drivers, not that law; its thermodynamic
candidate (selection by free energy over admitted configurations) is in §3i. A forward founding does not
reconstruct a discarded distinction.

[agent-inferred; corrected by Epime's review] **What is decided, and what is only today's admission rule.**
- **Today's admission rules, not mathematical necessities.** "A retention change happens only at a coda" and "a
  chart changes only between words" are the current publication and admission rules. Lean
  `ChangingReceiver/Defect.moving_receiver_rate` consumes `q̇`, and `changing_history_exact` admits different
  carrier types at each step. A chart that moves inside a word owes its extra rate, tangent and work terms; it
  is not banned.
- **A fold is reversible only while its reopening data evolves.** `Physics/ReflectedBoundaryMemory` gives
  `z = Kx + r` with `ṙ = (D − KB)r + (C + DK − KA − KBK − K̇)x + g − Kf`. Agreement `r = 0` at one cut is not
  enough: the passive witness has `ṙ = 1`. This is the consumer equation for breathing without a tape.
- **A proposed implementation policy, until its consuming law establishes it:** an unfold is priced by the
  population's existing merge and split prices (receiver::population, `Price`; the
  [landmark-merge record](2026-09-25_THE_COMPRESSION_IS_OF_LANDMARKS_A_TREE_COCYCLE_AND_MERGES_PRICED_BY_THEIR_CODE_LENGTH_PAIR.md)).
  An unfold stays only while it pays for its own description.
- "Cheaper to be wrong" is served by founding provisionally and folding back what does not pay.

**Withdrawn: "declared and dormant, or growing incidence".** I put this to Brandon as a choice. He answered
that it is not one ("The answer is most likely both"), and that it rests on a philosophical snag. §3g states the
snag.

[agent-inferred] **What it changes.** L3 gains a consumer for the fold. A passage that cannot cross a neck of
width `r` unfolded crosses folded where the factorization square holds, with the residual of the unfolded
crossing reported. That joins L3's merge to L7's neck. The controller law that selects shape and routes is a
named open join.

## 3g. Lengths are faces (Brandon, October 11, 17:44)

[project-postulate] Brandon, verbatim:

> What does it mean for a volume, area, or length to expand or contract if the lengths themselves are not real but
> rather the reflections of diffusing energy? That's why I mentioned the color theorems and spectral gaps … I call
> them "faces", I say things like "conservation of faces" as it pertains to energy, because I do not think that
> the lengths or geometric reflections are real otherwise, I think they are only perceivable faces but I do not
> think that they can ever be privileged truths.

[proved-derived; formal-checked; already in the guide] The library states this already, in `ELEMENTARY_OBJECTS.md`
§3, "Conservation of faces":
- Carrying material to another phase conjugates it, `M ↦ S⁻ᵈMSᵈ`.
- What survives is every class function of the material: its determinant, its trace sequence `tr(Mᵏ)` and its
  transfer determinant `det(1 − T·M)` (`Transport/NavigatorTraceFaces`).
- Energy conservation is one such face (`Objects/Parametron.modeEnergy_conserved`).

The conserved faces are spectral data. Coordinates, lengths, positions and wiring are charts of them. A length is a
pairing `⟨ω | γ⟩` of a path with some receiver's form at its grain (`Objects/Pairing`, Stokes). No metric is
privileged.

[agent-inferred] **What this dissolves.** "Dormant declared contacts" and "newly founded incidence" are not two
ontologies to choose between. They are two charts of one flux event, read at two grains.
- At a fine grain, a path that a leader opens is a contact whose conductance leaves zero.
- At a coarse grain, the same event is new wiring.
- Both charts must reproduce the same faces: the transfer determinant and trace sequence of the material along the
  route, and the energy balance. A dormant contact at zero conductance and an absent contact have the same faces,
  and a new spectral line is the event every chart must show. The answer is both, because wiring is a face.

[agent-inferred] **What it changes in the library.** Geometry inside the machine has to be a face, never a
declared truth.
- **F8, a frozen point found by this lens.** A ring's placements are declared positions
  (`RingDeclaration::placements`), and the pair quadrance `Q` that sets a contact's conductance,
  `κ = 2^(−βQ/2)`, is read from them. Those positions are privileged lengths.
- **C8, a new completeness criterion: invariance under face-preserving re-charting.** Two declarations that differ
  only in a chart preserving the faces (the material's class functions along every admitted route, and the energy
  balance) produce identical receipts. The precedent is the sample relabelling that moves no reading
  (`relabelling_the_sample_alphabet_moves_no_reading`; Lean `Compression/Relabelling.codeLength_relabel`). It
  extends from labels to placements and incidence.
- **The perceived quantities are spectral.**
  - A length the machine uses is read from the energy distribution, for example as the effective resistance or
    the diffusion distance of the field's Laplacian at a receiver's time scale.
  - Its spectral gap is what a receiver perceives (§3b, §3c).
  - The colour classes are the metamer classes of those spectra.

## 3h. Never the same occurrence (Brandon, October 11, 17:48, relayed by Epime)

[project-postulate] Brandon, verbatim: "Never the same, ever. Emanating things are always different, you cannot
rebuild or reconstruct a literal embodiment of something that existed in a past experience, it will always be a
physically literally different construction of a physically different ecology, you can never claim your interior
reconstruction as a literally exact reconstruction of another thing's interior; you can at most say that the
perturbing effects of the reconstruction or original structure are equivalent in the way that you can measure
common lengths and energy diffusion effects. You can burn multiple logs, you will see the same kind of fire each
time, none of the fires will be the same fire."

[definition] **What every receipt in this record means, under his law.**
- Each reopening, remount, re-chart, unfold or reconstruction produces a new occurrence.
- "Identical warm and cold receipts", "exact reconstruction", "the merged moment is the moment of `π∘x`" and the
  commuting squares are equalities of represented values and of measured effects, at declared receivers, clocks
  and tolerances. They are exact within that mathematical scope. None of them is the recovery of an original
  embodied interior, or an identity of occurrences.
- Equivalence is of faces: the same kind of fire, measured by common lengths and energy-diffusion effects through
  declared receivers. It is never the same fire.
- This corrects Claude's message to Epime (17:47), which called a reconstruction "the same entity" at receivers
  that cannot separate it. The receiver-relative statement stands only as equivalence of measured effects. The Lean
  owner `theSongIsTheFamilyNotOneEnactment` says the same: the two enactments are distinct (`firstEnactment ≠
  secondEnactment`), with equal potential for the musical receiver.
- The library's three cases stay distinct receipts:
  - an exact codec of represented values;
  - an admitted-future equivalence of effects at declared receivers;
  - a declared new founding.

  Each produces a new occurrence, with its provenance kept apart from equality of value.
- No stochastic noise is implied: the difference between occurrences is physical construction, not randomness.

## 3i. The circuit is thermodynamic: Boltzmann counting, faces as macrostates, erasure as heat (Brandon, October 11, 17:52)

[project-postulate] Brandon: "make sure ur tying in general thermodynamics with my morphodynamic circuit and
propagating light points, there's a lot of Boltzmann and combinatorial configuration entropy shit that is extremely
relevant".

[proved-standard where a standard law is named; proved-derived where an owner is named; agent-inferred for the
identifications] The library already owns the thermodynamics. It is not yet joined to the moving parts.

| Thermodynamics | The circuit's object | Owner |
|---|---|---|
| **light points as quanta in modes; Bose–Einstein counting** | the source moment counts `n` arrivals in `d_g·\|A\|` phase × class cells. Its capacity factor `C(n + d_g\|A\| − 1, d_g\|A\| − 1)` is exactly the Bose–Einstein number of ways `n` indistinguishable quanta occupy `d_g\|A\|` modes, so `log₂ N(n)` counts the source's macrostate configurations. It is a physical Bose or Boltzmann entropy only at a consumer that supplies the admitted microstates, their statistical weights and indistinguishability, units, temperature and reservoir (Epime); without them it stays an exact configuration count | atlas `hnn.moment-capacity` (`N(n)`); `heat.bose-mellin` |
| **a face is a macrostate, its fibre the microcanonical set** | the passages sharing one moment form its Preimage Fibre, of multinomial size `n!/∏ n_c!`, and `log` of it is their configuration entropy. By the method of types `\|T(P)\|` lies between `(n+1)^(−k) 2^(nH(P))` and `2^(nH(P))`, so Shannon's code length and Boltzmann's count are one reading. A perceived colour's metamer class is a macrostate, and its entropy is the log of its interior count | the Preimage Fibre (`Encoded::fibre`); atlas `wave.metamer-unison`; the method of types (proved-standard) |
| **first law** | conservation of faces: energy is one class function conserved along the winding, and the tick's power balance closes with dissipation booked | `ELEMENTARY_OBJECTS.md` §3; atlas `hnn.tick-power-balance`; `aeon::EnclosedLedger` |
| **second law, entropy production** | along a passage `σ = D(P_γ ‖ P_(Rγ)) ≥ 0`. At a junction (the valve) `σ = Σ (J₊ − J₋) log(J₊/J₋) ≥ 0`, positive exactly where the currents are imbalanced. Dissipation `D ⪰ 0` is heat to the thermal port | atlas `aeon.parametric-time-cross-entropy`, `heat.schnakenberg-neck`; `physics::thermal` |
| **free energy** | `F = ⟨H⟩ − TS`, and `F_T(p) − F_T(q) = T·D(p ‖ q)`: the circuit's stored power is `⟨H⟩`, and its configuration entropy is `S` | atlas `heat.gibbs-free-energy`, `xent.free-energy-kl` |
| **Landauer: erasure costs heat** | erasing a fibre costs at least `k_B T ln 2` per bit of its conditional entropy under the admitted measure (`receiver::release::ProbePartition`'s whole-fibre law). `⌈log₂ m⌉` per merged block (`standing.erasure-is-merge`) is a naming capacity, not that entropy: a uniform three-member fibre names in 2 bits but carries `log₂ 3` (Epime). L1's forgetting and L3's fold are erasures | atlas `standing.erasure-is-merge`, `floor.landauer-erasure`; `ProbePartition` |
| **the 20 W ideal's floor** | operations per unit time are bounded by `2E/(πℏ)` (Margolus–Levitin), and erasure by `k_B T ln 2` per bit (Landauer). A never-frozen learner that forgets at rate `b` bits per tick pays at least `b·k_B T ln 2` per tick | atlas `floor.margolus-levitin`, `floor.landauer-erasure` |

[definition; Epime's source audit] **The scope of these identifications.**
- **A count is not heat without a bath.** The ring bank has no thermal bath, and code length is not stored energy
  (the October 2 code-length and storage record). A configuration count is an entropy of a declared measure. It
  becomes thermodynamic heat only through an actual constitutive port with a declared bath:
  `physics::thermal::port`, and `physics::information::apply` (canonical weights, partition, quench, relax,
  work, heat and production), which today has no caller outside its module tests (G12).
- **Configuration entropy needs the whole fibre's mass under an admitted measure.** Lean
  `NavigatorInference` proves the coarse Gibbs mass is the full fibre's log-sum. Collapse and reopening preserve
  sums and seeds (`receiver::population::{species, composition}`).
- **No fixed descent survives a separating reconfiguration** (Lean
  `DependentMachineLearningCarrier`).
- **The finite pair-collision identity is not kinetics** (`HolonicFieldTheoryPassage`). It is a finite balance,
  not a Boltzmann collision operator or an H-theorem. The kinetic composition (a phase-space distribution whose
  moments the fluid reads) is owed.
- **A balance is not a second-law certificate (G13).** `physics::information::apply`'s `balances()` passes a
  protocol whose total entropy falls. The fixture is `information/tests.rs:153–171`: bath `C = 2`, `U = 6`, `T = 3`,
  reference `q` uniform on four states, population `p = (1/2, 1/4, 1/8, 1/8)`. The ensemble's entropy rises by
  `H₂(q) − H₂(p) = 1/4` bit while the finite bath's falls by `2 ln(8/7)`, so the total `1/4 + 2 ln(7/8) < 0`.
  The bath's temperature moves to `21/8`, while relaxation and restoration use the initial `T`. Either the bath
  is a declared ideal reservoir with its external support return, or its temperature motion joins the
  protocol. C9's acceptance includes this fixture refused by the closed second-law check.
- **Thermodynamics alone supplies no P-versus-NP conclusion.** Constructive navigation is measured on its own,
  charging family formation, constraint visits, arithmetic width, resources and receiver resolution
  (`PVersusNPCausalLengthBridge`).

[agent-inferred] **What it changes.**
- **L1 and L3 owe their heat where a bath is declared.** Each forgetting (L1) and each fold (L3) reports its
  erased bits. Where an actual thermal port with a declared bath is joined, it books the Landauer floor
  `k_B T ln 2` per bit into the ledger's release term, with `T` the bath's temperature and `ln 2` carried as an
  exact enclosure, never a float. Without a bath port the erased count is information only. L1 reports its
  released parts today but books no heat; the bath port and that booking are the join owed.
- **C9, thermodynamic closure.** Every commit's ledger closes the first law (the energy balance, with its residual
  reported) and the second (entropy production `≥ 0`, erasure heat included), both exactly.
- **The controller law's candidate is thermodynamic (§3f's open join).** A reconfiguration (fold, unfold, route,
  shape) is selected among the admitted configurations by its free energy, `F = E − T·S`. Here `E` is the stored
  and the work cost of reaching the configuration, and `S = log W` its configuration count (the fibre size, the
  Bose–Einstein count). This is a canonical weighting `∝ W·e^(−E/T)` over configuration families (atlas
  `heat.gibbs-free-energy`, `info.port-work`), not a scalar reward.
  - The population's price is its information-side reading: a code length is `−log` of a weight, and
    minimizing expected description length is minimizing free energy relative to the canonical state
    (`xent.free-energy-kl`).
  - Entropy production and dissipation are booked on every selection, so the selector is constrained by the
    first and second laws, not by power balance alone.
  - This is the broad sense of navigation Brandon distinguishes from the official P-versus-NP problem: a
    search over a configuration space by local relaxation, with each step's weight and production exact.
  - It is a candidate, recorded with its owners. Its consuming law is open.
  - [definition; Epime's relay of Brandon's requirement] A scalar price or free-energy selection is not a substitute
    for the actual physical dynamics. Where the candidate is used, its weights must be those of the actual dynamics:
    its declared reservoir, its entropy production and its erasure relations, read at the active owners. They are
    never an external score.
- **Interfaces enforce composition (G14).** Brandon requires, as non-negotiable, that public interfaces enforce
  proper usage. No boundary or membrane path may silently bypass a required function. A scoped model states its
  guarantees and never presents a partial composition as the full operation. The first four gaps are being
  repaired at their owners:
  - handles scoped to their resident;
  - deposits bound to their producer;
  - returns issued by their producing comparison;
  - `with_ports` restricted to founding.

  The interface reviewer's further gaps (advance, restriction, release, rechart, remount, acceptance) join the
  same work.
- **Perception is coarse graining.** A face is a macrostate, and the growth of its fibre under diffusion is the
  second law read by a receiver. The spectral gap a receiver perceives (§3b, §3c) is the face, and its entropy
  is the log of the interiors that share it.

## 3j. The evolving medium and receiver-relative faces (October 12 source join)

[source-inspected at `3346a467784b217ce4160b633a661c8e1c85273b`; agent-inferred for the
open composition] The continuing Holon owns its interior motion, constitution and participating
receivers. Configuration-dependent motion, a receiver's face and reached deposition join the
existing objects below. This qualifies §3i's thermodynamic identifications at their actual
consumers; it adds no implementation or new native/formal acceptance.

| Existing owner | Source-checked scope and consuming limit |
|---|---|
| [`aeon::MarkovChain`](../../crates/holonics/src/aeon/production.rs), [`PositiveLaw`](../../crates/holonics/src/aeon/first_law.rs) | Transition rows are nonnegative and sum to one; admitted edges have positive transition probability. `check_law` admits zero population entries and checks shape/nonnegativity, **not total mass one**. `PositiveLaw` checks total one but requires every mass strictly positive. Neither admission supplies the required normalized population with zero support. |
| [`thermal::OrientedChain`](../../crates/holonics/src/physics/thermal/axes.rs) | Nearest-neighbour incidence supplies actual `J₊=p_i P_ij`, `J₋=p_j P_ji` and their entropy-production reading; `current` requires stationarity. Sparse topology still uses a dense Markov matrix. Identifying occurrence-rate ratios with physical heat is the local detailed-balance obligation named in [`thermal.rs`](../../crates/holonics/src/physics/thermal.rs), not a consequence of those readings. |
| [`Holon/Reaction`](../../lean/Holonics/Holon/Reaction.lean), [`hnn::propagation::element_material`](../../crates/holonics/src/hnn/propagation.rs) | `J(c)=Σ_k(Re c_k A_k+Im c_k B_k)` is power-neutral when the slices are skew-Hermitian. Arbitrary complex-bilinear workless reactions are ruled out. HNN propagation selects skew slices through its actual sheet reading at the producing cut; this is no coupled population/motion advance. |
| [`Holon/Conformance`](../../lean/Holonics/Holon/Conformance.lean), [`JointLaw`](../../crates/holonics/src/receiver/reception.rs) | The collocated `BᵀGx` is a power-port output; a general `Cx` is a reading and needs its own port relation before power can be attributed to it. Dirac joining and `JointLaw::interact` provide reciprocal interaction within their declared storage/port scope. |
| [`PortHolon.energy_balance`](../../lean/Holonics/Holon/Element.lean), [`element::deposition_work`](../../crates/holonics/src/holon/element.rs) | The balance keeps dissipation, external/active power and changing-storage work `½xᵀQ̇x`; the native finite material change charges `½xᵀ(Q′−Q)x`. Population-dependent storage changes must carry that work at the coupled consumer. |
| [`ReceiverAtlas`](../../lean/Holonics/Foundation/ReceiverAtlas.lean), [`CausalChord`](../../crates/holonics/src/receiver/globe.rs), [`Objects/Ratio`](../../lean/Holonics/Objects/Ratio.lean) | Atlas distinguishability belongs to the declared charts that read both occurrences. The chord reads source–mode–receiver response and its arrival kernel for a supplied rational linear interior, keeping silent modes reported. `fisher_sqrt_pullback` is on strictly positive finite faces; it does not certify the zero-support boundary. |

[`receiver::Population`](../../crates/holonics/src/receiver/population.rs) compares navigator-family
candidates. `with_masses` admits positive member masses of total at most one and normalizes their
conditional priors. Identifying that candidate mixture with physical configuration occupation
requires a supplied constitutive realization.

[`FluidMedium::tick`](../../crates/holonics/src/physics/fluid/medium.rs) already executes a
state-dependent advector/vorticity law at each declared cut. `tick_with_port` supplies actual
reciprocal bank motion on its admitted shear phase. Its pressure/velocity cochains do not supply
the normalized configuration population or its coupled material change.

[open; joins at these owners, #62/#73] The missing coupled contract has four concrete parts:

1. A nonnegative **normalized** population carrier, including zero masses, with declared support
   and entropy/ratio conventions at zero. The Markov slice and strictly positive carrier above
   cannot substitute for that admission.
2. A constitutive transition law connecting local potentials to actual rates, with kinetic
   prefactors, units, participating reservoir and local detailed balance. Potential differences
   alone do not determine the rate magnitudes or physical heat exchange.
3. One actual coupled population/motion/material advance that owns mass conservation, positivity,
   configuration-selected skew/dissipation/storage, reciprocal port power and changing-storage
   work. Separate balances do not certify that composite by numerical agreement.
4. Configuration modulating the current operator is motion. A reached comparison changing
   retained element relations is deposition. A claim that one is slower needs a declared clock
   relation and rate conversion, keeping each participant's clock.

Continuation also has existing constraints. [`ReflectedBoundaryMemory`](../../lean/Holonics/Physics/ReflectedBoundaryMemory.lean)
keeps initial interior motion, boundary return and the changing-chart term `−K̇x`; an algebraic
elimination alone is not dynamic closure. [`ModeQuotient`](../../lean/Holonics/HNN/ModeQuotient.lean)
requires transition and receiving squares, and admitted parameter variations, to descend. A
population-dependent constitutive change belongs to that admitted future; present silence cannot
justify release. §3's coda already carries interior and remainder to the next receiver-relative
prelude. Equal faces alone do not recover an original occurrence (§3h).

The [recorded-medium join](2026-10-12_RECORDED_LATTICE_CONTACT_RESPONSE_PRESERVES_THE_COMMON_MEDIUM.md)
now has its bounded executed-contact response and unscored native source ingress receipts.
Those scoped consumers do not close this general coupled contract, active-J cold restoration,
complete-packet corpus learning or useful output. The open joins remain attached to the owners
above, with their own consuming equations and acceptance.

## 3k. Physical memory and the admitted material derivative (October 12 source join)

[source-inspected at `3750e84e75e8f74a6112e22ece445c13c85f984b`; agent-inferred for the
necessity distinction] Full historical conditional `J` belongs to the current **delayed
contact-credit contract**, not to every Holonic learning mechanism. Physical carry and the
derivative of its earlier production are separate claims. A participating Holon can retain
motion, recording state, source moments, clocks and contemporary material while returning a
comparison through only its current Word or local relation.

The actual continuing contact owner, [`word::variation`](../../crates/holonics/src/hnn/word/variation.rs),
retains contemporary first-variation columns with
`J_next = T_t J + b_t` and returns
`g_total = g_Word + J_open* mu_open`. It credits every admitted raw contact-factor direction,
including motion produced before the observed Word. Fixed material and realized factor
translations have parameter action `P = I`; [`variation::rebase`](../../crates/holonics/src/hnn/word/variation/rebase.rs)
binds the actual canonical material crossing and subsequent opening. On lattice Words the
linearization uses executed solved coefficients and junction weights, with transient splits
read as identity. It differentiates neither rounding, observation selection nor learner policy,
and certifies no finite decrease of the historical comparison.

The historical contribution is a real capability. The existing
[`native_region_sparse_tail_returns_the_independent_two_word_transpose`](../../crates/holonics/src/hnn/word/variation/region.rs)
test independently reverses two producing Words, checks a **nonzero** earlier-pressure return,
and checks `current + carried = total` at the later sparse comparison. Dropping `J_open` changes
that contract whenever its pairing with `mu_open` is nonzero. If every state dual and raw
parameter direction is admitted, their pairings determine the whole linear map `J`; equivalent
information must remain, without requiring a dense matrix or a particular codec.

The proposal consumes more than that pairing. `ReachedContactMetric` and the factor-step
construction in [`variation.rs`](../../crates/holonics/src/hnn/word/variation.rs) add the declared
opening-column squared norms to current feature energy and the opening-dual bound to the
covector ceiling. Preserving only `J_open* mu_open` can therefore change the selected step.
These are first-variation metric readings, not a reconstructed historical Gauss–Newton Hessian.

| Existing local consumer | Retained motion and declared derivative scope |
|---|---|
| [`PhysicalLearning::Receiving`](../../crates/holonics/src/hnn/physical.rs) and [`PhysicalPrediction::observe`](../../crates/holonics/src/hnn/prediction.rs) | Physical carry continues; the reached station feature and covector supply the receiving-map return `g_j f_j^T`. No derivative through the feature's earlier production is asserted. |
| [`observe_source_ports`, `observe_pair_outputs`](../../crates/holonics/src/hnn/prediction.rs) | The current Word and source moments supply the declared affine source/output ray through its actual operands, with the other relations fixed. Their exact-linear admissions and refusal scopes remain in force. |
| [`variation::ring::RingRun`](../../crates/holonics/src/hnn/word/variation/ring.rs) and the ordinary Word material return | Incoming opening is the comparison input. The current Word's producing states and forcing receive the paired return; delayed ring sensitivity through earlier Words is not carried. |
| [`constitution::NormalLaw`](../../crates/holonics/src/hnn/constitution.rs), [`HNN/Normal`](../../lean/Holonics/HNN/Normal.lean) | Current map, carried Gram, remainders and solved chart continue into the next reached sample. Fixed arrived samples have sufficient statistics `(H,B,C_data)` in the proof; internal Rust carries `H` and the prox iterate, not accumulated `B` or an old sample sequence. Neither scope reevaluates earlier features after their upstream producer changes. |

Those local contracts remain learning contracts. They do not acquire delayed material credit
merely because physical memory survives. Beginning prospective columns at zero is lawful when
the derivative claim starts at that boundary; clearing an admitted historical response to meet
a budget while keeping the delayed-credit claim is not. Publication through
[`reference::arrived`](../../crates/holonics/src/hnn/reference/arrived.rs) binds the producer,
comparison, phases and candidate and re-reads the contemporary comparison; it does not enlarge
the derivative claim. [`HNN/FiniteDecrease`](../../lean/Holonics/HNN/FiniteDecrease.lean) certifies
its declared candidate on the Word's own opening, with its separate exclusions and #62 obligations.

An exact receiver-restricted response `VJ` requires every admitted tick and reading to factor:
`V T_t = Tbar_t V`, `rho_t = rhobar_t V`, hence
`(VJ)_next = Tbar_t (VJ) + V b_t`. Actual source ingress, the complete affine material crossing,
parameter rechart, admitted material changes and deposition must also descend. The current
proposal's consumed column-norm metric must be preserved; replacing it with another certified
bound changes the declared proposal. [`ModeQuotient.descended_costate`, `descended_gain`,
`learning_chart_le_kernel`](../../lean/Holonics/HNN/ModeQuotient.lean) state the existing descent
conditions and explicitly admit deposition as a receiver. Present `R`'s kernel alone is
insufficient: later phases or deposited material can reopen it. The owner's
`standing_pump_threshold_reads_release` counterexample separates a presently silent displacement
by stiffness and pump learning.

Directional `JH`, for a declared parameter-family map `H`, restricts delayed credit to that
family; it is not the unrestricted raw-factor return. Packed positive-denominator `N/D` instead
preserves the full exact response and its existing claim, as the
[integral-contact receipts](receipts/2026-10-13-exact-integral-contact-columns/README.md) show.
The centre/radius consumer is still under implementation: its station, ingress, full affine
rebase and actual joint-publication uncertainty joins are not accepted by this source pin.
No certified smaller adaptive quotient has been found, and no theorem here makes the measured
large exact representation a universal learning prerequisite.

## 3l. Current consumers and proposed issue reconciliation (October 12 maintenance join)

[source-inspected at `07f1a655c8d9ff9da2394efb4d0ab968a0237c4e`; no new run] The older
inventory in §4 is dated source evidence. Its broadcast-only source, absent fluid advance,
single-implementation Holon law and tests-only physical receiver diagnoses are superseded
below at their actual owners. The changed diagnosis is not broader mathematical or product
acceptance. HNN wave-digital stages and the staggered wave scheme remain different schemes.

[`FluidState` and `FluidMaterial`](../../crates/holonics/src/physics/fluid/medium.rs) carry
pressure/velocity/clock and bulk modulus/density/viscosity. They contain no internal `Q`
field or shared `A_Q` in momentum and material rates, its adjoint stress or Q-relaxation heat.
[`CrossMediumPassage`](../../crates/holonics/src/physics/fluid/medium/passage.rs) is a real acoustic
fluid/bank passage; its contract excludes nonlinear `B(u,s)`, moving charts and delayed material
credit. The [fluid guide's implementation consequence](../../docs/HOLONIC_FLUID_CONSTRUCTION.md#the-implementation-consequence)
names the remaining coupled operation. The additive-source scalar theorem does not implement it.

[`ReceptionCarry`](../../crates/holonics/src/hnn/word.rs) preserves the physical
interior between Words. The old retirement prose in `hnn/mod.rs` saying ring state leaves at
every Word end is consequently stale; it cannot justify release. The future-equivalent native
mode-release consumer remains absent, as does the actual erased-fibre/bath return of confidence
forgetting. Those are separate from explicit narrowing of an admitted response future (§3k).
The [CUDA execution port](../../crates/holonics-cuda/src/hnn/port.rs) retains no held-contact
response columns or current error enclosure; sharing publication owners gives no device
acceptance for the new host recorded-contact response and ingress. [`SourceReceiverReturn`](../../lean/Holonics/HNN/SourceReceiverReturn.lean)
still marks its own kernel check pending and distinguishes source innovation from a declared
comparison covector; its presence is not an accepted native deposition shortcut.

[proposed issue wording; **not posted**] Reconcile dated issue bodies to these source/receipt
scopes rather than replacing their failures or assigning a new implementation campaign:

| Issue route | Concise proposed reconciliation |
|---|---|
| #386, #62 | The [paired source/deposit publication](receipts/2026-10-09-paired-deposit/PUBLICATION.md) records 44 requested native fixtures and the later conditional `PairedDeposit.projection_quadratic` owner/import check. The [native paired owner](../../crates/holonics/src/hnn/paired.rs) is present. This closes those scoped carrier/normal-law statements, not a participating-world partner consumer. Partner faces retain unit tick/transport, one source, no offsets and their plain-clock hypotheses; damped/leaky, located/reframed and multi-source extensions remain outside that claim. |
| #73, #63, #148 | Preserve the earlier landing failures, then route the [second-publication receipt](receipts/2026-10-09-second-publication/PUBLICATION.md): one repeated-observation fixture supplies four of four readings, eight changed response coordinates, energy closure and cold restoration. It excludes historical-opening credit, World, card and generation. The later recorded-contact and integral-response receipts have their separate conditional derivative and finite-cost scopes (§3k); no useful output or general learning follows. |
| #73, #386 | The [World publication](receipts/2026-10-09-world-model/PUBLICATION.md) owns its entered/returned comparison and bounded C2 scope. It does not turn the paired normal-law fixture or the repeated-observation fixture into a general participating-world learning claim. |
| #32, #62, #146 | The [additive-source owner](2026-10-09_THE_ADDITIVE_SOURCE_BUDGET_ENTERS_THE_EXISTING_FLUID_RECEIVER.md) passes twelve focused selectors at its exact source. It consumes `theta <= M + A(t) - A(a)` and the strict-event budget under the supplied scalar inequality. No importing-consumer/full-library build, fluid Q consumer or NS regularity follows. |
| #30, #31, #62, #146 | Keep the shared `A_Q` momentum/material-rate, adjoint stress and thermal return open at the fluid guide and the actual medium. The existing acoustic passage and scalar source bound are distinct consumers. |
| #76, #146 | The new host held-contact response/ingress needs its own card consumer and receipts. The requested bra/ket/loop-diagram equation-extraction consumer remains unowned; notation and source-return laws do not supply that application. |

The remote audit read main `337f351e9fb675c5e2498ca6750180542147db29`; the local source
review above is a later, unpushed integration. October 6 issue references to main `3c67beee`
and PR #385 being open/draft are historical: that PR is closed, unmerged, with superseded
integration history. Earlier task assignments likewise do not govern current ownership.
Closed #74/#75/#145 transfer their remaining obligations to #62. Recheck #147 before repeating
historical duplicate counts. No remote issue edit or publication accompanies this proposal.

## 4. Where the source contradicts the ontology

[definition; original inventory source-inspected at `62f38ff73`] Each original item was a concrete
line. The explicitly updated rows below use the October 12 source join in §3l; unchanged rows
retain their historical inspection pin and are not new findings of that join.

**What is frozen.**

| # | Frozen point | Source |
|---|---|---|
| F1 | **The budget stops learning permanently.** "No further deposit is admitted after it." Remount then refuses "a resident whose deposits have stopped". | `hnn/reference.rs:796–803` (`BudgetStop`), `:3323–3341`; `hnn/reference/passage.rs:34` |
| F2 | **The Gram only accumulates.** A normal law keeps `W` and `H = H₀ + Σ w f f*`, and steps by `D = Σ w g (H′⁻¹ f)*`, so its step shrinks like the inverse of its population. Every learned locus therefore freezes asymptotically, even below the budget. | `hnn/constitution.rs:2123–2145` (`NormalLaw { map, gram, … }`) |
| F3 | **Frames do not move.** Class count, helix periods, the pairing `σ`, clocks and the founded quotient: "nothing live changes them". | [founding record](2026-10-09_A_PROVISIONAL_FOUNDING_IS_A_REVISABLE_FIRST_KEY_AND_ITS_CONSTITUENTS_MERGE_BY_A_SQUARE_AND_SPLIT_ONLY_WHERE_THE_FINER_FACE_WAS_KEPT.md) §3 |
| F4 | **A chart is born once.** `EncodedChart` keeps one decoder, fibre, founded encoding and producer for life, and `Encoded::check_step` consumes static squares. | `hnn/encoding.rs:1069–1080` |
| F5 | **Withdrawn as a frozen point** (Epime's review). The driven entrance is a non-learning boundary chart by design, and its labels are primitive exterior coordinates. Plasticity there belongs to the learned source `NormalLaw` and to a revisable native quotient (L3), not to the boundary's label map. | `hnn/encoding.rs:77–81` |
| F6 | **The recorded world freezes its loci.** Resonator gains are refused on a recorded Word, R is held while contacts publish, and the cycle requires a fixed readout. | the M2 brief §2; `hnn/physical/action/cycle.rs:219–225` |
| F7 | **Only channels rebase.** Ring loci are refused (`RebaseLocus`). | `hnn/constitution.rs:5540–5548` |

**What does not compose.**

| # | Composition gap | Source |
|---|---|---|
| G1 | **Broadcast-only diagnosis superseded.** A driven entrance carries its one source-ring incidence; `SourceMoment::open_with_on` counts that ring, `synchronize_clock` accounts for sibling clocks, and `joined` combines addressed strands on one Current. General revisable source/clock transport retains its own admission and quotient obligations. | [`hnn::encoding::DrivenEntrance`](../../crates/holonics/src/hnn/encoding.rs), [`hnn::moment`](../../crates/holonics/src/hnn/moment.rs); §3l |
| G2 | **The loaded parametron does not interconnect.** "Joining loaded quartic elements" is refused, so the Holarchy certificate covers the linear ring, not the executing nonlinear one. | `holarchy/mod.rs:153–157` |
| G3 | **No-advance/no-passage diagnosis superseded.** `FluidMedium::tick`/`tick_with_port` and acoustic `CrossMediumPassage` execute actual continuation. The remaining fluid join is internal Q with shared A_Q, stress and relaxation heat; nonlinear cross-medium transport, moving charts and delayed credit remain outside the passage's scope. | [`fluid::medium`](../../crates/holonics/src/physics/fluid/medium.rs), [`medium::passage`](../../crates/holonics/src/physics/fluid/medium/passage.rs), fluid guide §7 and implementation consequence; §3l |
| G4 | **The receiving tree is not a Holon at ports.** | THE_MACHINE, "The top", the open item |
| G5 | **Comparison is one-sided in the HNN path.** The producer's loci deposit; the general mutual reception exists but is not the HNN's comparison. | `ExecutionPort::compare`; `receiver::reception` |

**What is duplicated or left without a consumer.**

| # | Duplicate or unconsumed owner | Source |
|---|---|---|
| G8 | **The physics layer is an island.** Nothing outside `physics/` imports `crate::physics`. The fluid's `ControlVolume` feeds only `physics::thermal` and `physics::spacetime`, and the complex advection has no caller outside tests. | grep of `crate::physics`; `physics/fluid/complex.rs` |
| G9 | **One-implementation diagnosis superseded.** `RingElementLaw`, `ContactTransitLaw` and `JunctionLaw` implement `HolonLaw` at the HNN's local executing stages, beside `ReferenceHolon` and `WaveChain`. They reuse the executed kernels. The ordered wave-digital HNN tick is not the midpoint advance of the joined Holarchy; the wave chain's staggered scheme stays distinct. | [`hnn::propagation::law`](../../crates/holonics/src/hnn/propagation/law.rs), [`physics::wave::chain`](../../crates/holonics/src/physics/wave/chain.rs); §3l |
| G10 | **Tests-only diagnosis superseded for the physical receiver.** `examples/athena_corpus.rs` consumes `PhysicalReceiver` and the recorded-region path outside tests. This gives no useful corpus output or a non-test participating-world partner-face consumer. Each other named owner's reached consumer and scope must be checked separately. | [`athena_corpus`](../../crates/holonics/examples/athena_corpus.rs), [`hnn::physical`](../../crates/holonics/src/hnn/physical.rs); §3l |
| G6 | **Parallel implementations of one object.** | see the list below |
| G7 | **Owners the executing HNN never consumes.** | see the list below |

G6, the parallel implementations:
- the Bayes population `receiver::population::Population` against the HNN's `PortPopulation` (`hnn/receiving.rs:1355`);
- the duplex `Pairing`, `Duplex` and `Decoder` against `hnn::paired`;
- `geometry::winding::Odometer` against `CarryHelix::step_digits`, and `ceil_log2` three times;
- the parametron's constitutive pump and Floquet certification in `holon::parametron` and in `hnn::ring` (`hnn::section_lock::Lock` is an observed near-return word, a different object, and stays);
- the pump three times: `holon::element::Pump`, `hnn::ring::PumpSchedule`, `holon::parametron::pump_storage`;
- the contact four times: `holon::contact::PairContact`, `hnn::field::Contact`, `physics::thermal::Contact`, the `ContactCut` family;
- the port six times, the receiver five times and the deposition five times (`holon::deposition`, `hnn::port::Deposit`, `DepositReading`, `PairedCarrier::deposit`, `hnn::executed::pair_deposit`);
- `hnn::physical::action::BoundJointWorld` beside `receiver::reception::continuation::{JointProducer, BoundJointState}`, which the HNN never calls;
- one name for distinct types: `RegionReceiver`, `AdmittedFuture`, `Family`, `Closure`, `Clock`, `Junction`, `Carrier`;
- the dependency cycle `compression::keys` ↔ `hnn::encoding` (`duplex.rs:212`, `repair.rs:64`).

G7, the owners the executing HNN never consumes:
- the population's `merge`, `species`, `dormancy`, `evolution` and `composition` (no caller outside their own tests), the very owners of merge, split and dormancy;
- the duplex `Decoder`;
- the codec cost types;
- `aeon::{hodge_split, MarkovChain, join_axes, learning_balance}`;
- `holarchy::view::RegionReceiver`;
- Lean `RelativeCompleteness` (cited only by `physics/fluid/body.rs`).

[agent-inferred] **What G6 to G10 say together.** Brandon's October 7 question ("I can't tell if it is
drift or if you are reflecting a rejection of the defined data types because they are insufficient") has a
source answer: both. The Holon types were insufficient for the executed tick in two specific ways:
- a word charts its solves once at the cut and applies them every tick;
- a contact may have a singular `C_a`, which `ReferenceHolon`'s unit-mass step does not state
  (`hnn/propagation.rs:71–77`).

So the HNN wrote its own stepping and kept the Holon as a certificate. Every later layer (physical,
recording, paired) was then built beside it as a test-reachable consumer. The repair is not a new layer. It
is to make the Holon law say what the executed tick needs (a descriptor mass and a charted solve), so that
the tick, the wave chain, the thermal exchange and the fluid all implement one trait (L5).

[definition] These mismatches are not missing mathematics. The merge square, the leaky moment law, the joint
Dirac advance, the atlas's complete fluid derivation (the Lamb form, pressure elimination, the swing split,
the paired Cayley step) and mutual reception exist. What is missing is their consumer at the owner.

## 5. Contracts and completeness criteria

[definition; agent-inferred] The library is complete for an admitted family when these hold at its consuming
owners. Each criterion is an equation or an executable comparison, never a score.

- **C1 Composition.** `Run(interconnect(H₁, H₂))` equals the joint advance of the parts on executed states
  and energy balances, exactly, for every medium admitted, the loaded parametron included (G2).
- **C2 Return.** Every return uses the producing operands, and the finite identity
  `Σ g·Δx = λ₀·Δx₀ + Σ λ·z − Σ d·Δx` closes per passage.
- **C3 Charts.** `D E = ρ` and `E T = U E` are checked at every consuming step, and across every change of
  chart by its transport square. A split asked of a merged face without a seed is refused with its fibre
  `P⁻¹(m)`.
- **C4 Never frozen.** Every modeled plastic constituent owned by the library (loci, native frames, native
  charts and decoders, pairing, diagram constituents) has a change path, or a retirement path, that some
  admitted encounter reaches. The test enumerates them.
  - Admitted type laws, format contracts and boundary coordinates keep their contracts; an exterior constant
    is not required to mutate (Epime's review).
  - The falsifier is the founding record's §7.5: "a founded constituent that no admitted encounter moves
    was a frozen inventory".
  - A finite resource never stops learning. It forgets confidence, or it releases what no admitted
    receiver distinguishes, and it reports the released part exactly.
- **C5 Remount.** The continuing state of any composite restores, and continues with identical future
  receipts, deposits, releases and balances: multi-strand, re-charted and forgetting composites included.
  There is no replay.
- **C6 Power.** Every medium's balance closes per tick with its residual reported, and every coupling's work
  is booked: viscous heat to the thermal port, stress to the spacetime source.
- **C7 Receiver relativity.** Every reading is per receiver, clock and grain. Codas are plural, and no
  global scalar is the objective.
- **C9 Thermodynamic closure (§3i).** Every commit's ledger closes the first law (energy, with its residual)
  and the second (entropy production `≥ 0`, with erasure heat `≥ k_B T ln 2` per erased bit), exactly.
- **C8 Faces, not lengths (§3g).** Every geometric quantity a law consumes is a face: a pairing or a class
  function read at a receiver's grain. Two declarations related by a face-preserving re-charting produce
  identical receipts.

## 6. The joins, in order, at their owners

[definition; agent-inferred] Each join lands with its consumer and its equation, and is gated by
`tools/gate.sh` and its own tests. The order is by dependency and by how much frozen surface each removes.

1. **L1, never-frozen deposition (F1, F2, F7).**
   - **Owner:** `hnn::constitution` (`NormalLaw`), with the deposit branch of `hnn::reference` and
     `reference/passage.rs`.
   - **Law:** forgetting is a declared, state-changing action, authorized by Brandon ("learning can be lost").
     It is not a retention quotient.
     - The Gram decays toward the prior `H₀` at its locus's clock, by the leak law the moments already use
       (`SourceMoment`'s `Leaky`), or by a certified halving.
     - Keeping `W` keeps the present readings.
     - [counterexample; Epime's review] Forgetting does change the admitted future, because the next deposit
       reads the Gram. In the exact scalar law with prior `1`, `W = 0` and `H = 3` against `H = 2` step one
       identical arrival by `γ/4` against `γ/3` (Lean `Foundation/Standing.one_present_face_two_standings_separated_later`).
       Each forgetting therefore reports its future alteration.
     - [counterexample; Epime's review] An entrywise floor of the halved excess can break positivity:
       `H₀ = I` with excess `ffᵀ`, `f = (1, −1)`, floors to a singular `H′`. The reduction must carry its own
       certificate, either exact halving or halving with a Gershgorin-bounded rounding `E`, with
       `n·2^(−L−1) < λ_min(H₀)`.
   - **Brandon's lens, October 11 (relayed by Epime):** "continuing holonic field, compression and
     navigation; the thing can be rebuilt on the fly, that is how predictions work in general, the
     compressions are dormant in relevant modes and navigation is also a matter of between compression
     configurations. this is like tolerance again."
     - [agent-inferred] So the budget's answer is a re-representation of the locus in its exact mode chart,
       not a plain rescale. Modes below the receivers' tolerance go dormant, keeping their address. Each
       dormant mode's precision is rebuilt by ordinary deposits when a passage excites it again (Lean
       `Objects/Parametron.dormant_mode_reopens`).
     - Each chart change carries its transport square, and every admitted reading moves by at most the
       declared tolerance, reported exactly.
   - **Built** (`35783db02`, merged at `2a5983db2`; its [record](2026-10-11_A_BUDGET_NEVER_STOPS_DEPOSITION_IT_FORGETS_PRECISION_AND_CONFIDENCE_AT_RETAINED_ADDRESSES.md)).
     - The stop is retired. `BudgetStop`, `DepositsStopped` and the remount refusal are deleted.
     - The budget forgets precision (`Carry::released_below`) and then confidence at retained addresses
       (`NormalLaw::confidence_forgotten`: a principal block of the Gram beside the prior, certified by exact
       inertia), retries the same deposit, and refuses it only after every forgetting. The next deposit is
       taken on its own.
     - Present readings are exactly unchanged, and warm and cold remounts are identical.
   - **The failed gate, the next loop's subject.** On the reproduced stop (`3535` bits against
     `B_Θ = 2749`), one more deposit lands (commit 3, `2712` bits), then 11 of the remaining windows are
     refused, at `2960` to `4614` bits.
     - The cause is measured: the receiving locus's content. Its phase statistics go from `5` to `291` bits
       and its tree from `331` to `357`, and the forgotten commit-4 constitution still holds `2950` bits.
     - No forgetting law reaches content. Brandon's re-representation (content folded into dormant modes,
       rebuilt on the fly) is that missing law.
   - **The first material-learning failure, diagnosed** (Epime asked that it not be stepped past). The test
     `reached_contact_storage_reacts_together_and_reenters_on_actual_support` had failed since before this
     branch.
     - All six contact families stepped at their certified `η`, and every one vanished: each move was below
       its contact lattice's unit, so no coordinate published. The moves are kept exactly as carried
       remainders.
     - Contact 0 carries `97132042929219927060527/200719543408750753126117539840000` against the unit
       `1/16384`. Contact 1 carries `546336630934628431198391/11592121841198414735553331200000` against `1/64`.
       A coordinate would land only after the order of `10⁵` identical deposits: learning frozen in practice
       at this grain.
     - The test now asserts the actual returned form: vanished families, nonzero carried storage remainders on
       both contacts, and no applied coordinate.
     - **The repair, built: the grain follows the move** (`Constitution::refined_below_grain`, its reading
       `DepositReading::refined` and `GrainRefinement`; atlas `hnn.grain-follows-move`; Lean
       `HNN/LatticeDeposit/Rebase.rebase_lands_of_half_lt`, queued for its check).
       - L1 coarsens when the material outgrows `B_Θ`. This is the converse. A certified deposit whose channel
         family moved no coordinate re-bases that channel, within its own commit, by the least `j ≥ 1` with
         `u·2^(−j)/2 < |r|`, where `|r|` is the largest carried remainder of the vanished families.
       - That entry then takes a nonzero coordinate. The re-base is lossless, the clock is kept, and the
         step, covector, target and certificate are unchanged.
       - A family whose move landed leaves `vanished`. A declared schedule keeps its lattices.
     - **Measured on the fixture** (October 11).
       - Contact 0 re-bases 13 levels, from `2^-14` to `2^-27`. Its largest carried move was
         `368171635246089712170059/62496268185077049818559283200000`, on its stiffness.
       - Five entries land: stiffness entries 0 and 1 take `1/2^27` each, and the three factor scales take
         `57/2^21`, `57/2^23` and `57/2^21`.
       - The applied stiffness form moves by `−335544319/2^53` at its first entry. Its storage remainder
         (`97132042929219927060527/200719543408750753126117539840000`) stays below the finer half-unit `2^-28`
         and stays carried.
       - Each factor moves by exactly what it landed, and what stays carried lies below the finer half-unit.
     - **The later consequence, on the same comparison family.**
       - The free continuation (`ContactCut::continue_free`, the foil) opens the same cut on its producing
         constitution, with the same change, tick, operands, source and Current.
       - It runs the same junction steps and meets the same declared comparison: receiver 0, the same targets
         and mask, the same field and grain 16.
       - The two comparisons differ exactly (`HolonRatio` unequal). The difference lies inside the receiver's
         grain cells: both readings keep the cells (carry −1, phase 15) and (carry 0, phase 0).
       - The cell fibres move by
         `−114904042499793649025687667100618238570957209534752900633469908958838011/3561694656091403371268202864659166778720970500478833194986595054744003097497600000`
         and `80265792503681408998051140063400498711005303982577963487649599754720049/1187231552030467790422734288219722259573656833492944398328865018248001032499200000`.
         The phases move by `15736666876406322246058219136197907195257337801622623728684861288165267/1780847328045701685634101432329583389360485250239416597493297527372001548748800000`
         and `−80265792503681408998051140063400498711005303982577963487649599754720049/2374463104060935580845468576439444519147313666985888796657730036496002064998400000`.
       - The deposit is felt at the receiver, but not as a change of perceived class at grain 16. A class-level
         consequence needs a larger landed move or the receiver's grain to follow. Codex's condition then
         applies: both readings go through the same declared transport, with the residual and its cost.
     - **The first version's thirteen failures, each traced to its cause** (full lib suite, 1306 passed and
       13 failed, wall 345,402 ms, peak 1,809,664 KiB; the first version was never committed). That version
       refined every channel on which any family vanished, on every deposit route.
       - Charted-word carrier overflow (seven tests). The refined lattices outgrew the 64-bit word:
         - "a product's ℓ1 certificate at 2^127" in `reference.rs`: `a_cold_restore_continues_the_carry_chain_where_the_kept_charts_have_moved` (1110),
           `a_saved_passage_continues_at_its_epoch_as_the_whole_run` (1304),
           `the_carry_passes_each_receptions_end_to_the_next` (955),
           `the_chained_balance_closes_and_the_chain_is_dissipative` (834) and
           `the_chained_balance_closes_on_a_pumped_field` (865);
         - "an operand's coordinate beyond the 64-bit word": `constitution.rs` `every_family_steps_by_its_certificate` (1557)
           and `retention.rs` `a_releasing_collapse_releases_the_carried_motion_its_material_held` (756).
       - State-free deposits refined, changing exact readings that are not refinement's to change (three tests):
         - `a_contacts_channel_rebases_with_its_carried_remainders` (2449): lattice `2^-27` against `2^-28`, because the
           fixture's deposit had refined before the declared re-base;
         - `the_budgeted_carry_accounts_for_every_update` (1140): channel 0's storage carry read
           `768442043/767303680` against `1148297739/1146595840`;
         - `unresolved_contact_material_is_released_only_by_a_reported_forgetting_at_the_budget` (1387): the refined
           successor's `1972` bits passed `B_Θ = 1565` at commit 0, and the budget's forgetting cannot coarsen a landed
           entry.
       - Exposure (two tests): `the_exposure_returns_its_retained_constitution_and_carried_end` (756) and
         `the_exposures_retained_state_saves_and_restores_whole` (803). A changed deposit chain no longer reached the
         population that the expected `PopulationReached` refusal reads.
       - Native against declared (one test): `the_certified_exponents_declared_reproduce_the_native_deposit` (343).
         Only the native pass refined.
     - **The revised law** (each failure's claim kept, the cause repaired at its owner).
       - The grain refines only where the realization carries it: on the exact word's loaded path
         (`deposited_with_contact_spans[_at]`, whose witness `ContactCut` issues only when its operands are exact).
         A charted word keeps its declared grain, and its frozen channels stay carried and named in `vanished`. This
         keeps the seven carrier tests, the three state-free tests and the two exposure tests on their original
         claims, unchanged.
       - A channel refines only when every certified family on it vanished. A channel on which a family moved
         learns at its grain.
       - The declared step applies the same law, so `the_certified_exponents_declared_reproduce_the_native_deposit`
         holds again (successor, carries and publication equal). Its carry identity
         `2^k G_i/h′ + r_prior = ΔF_i + r_next` is kept. Its `h′` is now read as the statistic the deposit divided
         by: the successor's scale less what the scale landed at the refinement. The re-base leaves `ΔF_i + r_next`
         unchanged.
       - A refinement is withheld and named past `B_Θ` (`RefinementWithheld::Budget`), under the energy bound
         (`UncertifiedStorage`) or with a singular boost (`SingularBoost`). It never answers a refusal by growing.
       - Open, and named by its owner: a carrier-aware refinement on the charted word, admitted while the refined
         operands stay within the 64-bit word and the 2^127 product certificate. It belongs with F9's state-bound
         certificate in the producer-bound publication path, after G14.
     - **A frozen point, F9: the uniform energy bound keeps a silent mode silent** (repaired for stiffness on the
       exact word below).
       - Contact 1's refinement is withheld (`RefinementWithheld::UncertifiedStorage`). Its refused form is its
         stiffness Gram, the rank-one `[[9/4, 3/4], [3/4, 1/4]] = c cᵀ` with `c = (3/2, 1/2)`; its storage Gram
         `diag(1/2, 1/2)` is full rank. The test asserts both ranks. The landed move turns `c` to `(3/2 − 2^-22, 1/2)` and grows the form on the
         predecessor's null direction.
       - Contact 0's stiffness Gram is also rank one, `diag(13/4, 0)`. Its landed move stays in its range,
         moving it by `−335544319/2^53`, and certifies.
       - `Q_(k+1) ⪯ (1 + ε) Q_k` then holds for no finite `ε`. Under the uniform bound no deposit can reopen
         a silent storage or stiffness mode: a rank-deficient constitution stays rank-deficient forever.
       - That contradicts the dormancy law of the elementary objects (a silent mode reopens when the
         constitution changes, and deposition is the only law that changes a constitution). The founding
         draws (`learning::generic`, half-integer `2×2` factors) produce such forms by chance.
       - [agent-inferred] The bound is sufficient, not necessary. The energy chain needs the jump at the
         commit on the state actually held, `E′(x_k) ≤ (1 + ε) E(x_k)`. The uniform form also guards against a
         large zero-energy drift turning into energy, and a reopened direction must keep that guard.
       - The repair: certify a deposit's storage growth on the state held at the commit (the contact cut's
         change, the resident's Current). Use the uniform bound on the predecessor's range, and the held
         state's own component on the null directions (zero component: free; otherwise booked as deposition
         work against the declared bound).
       - The Lean half is checked natively at `ed75a4fb3`. `Holon/Deposition.held_committed_energy_bound` proves the
         commit chain `E(x_n; Q_n) ≤ ∏(1 + ε_k) E(x_0; Q_0)` from the held-state hypothesis alone,
         `E(x_(k+1); Q_(k+1)) ≤ (1 + ε_k) E(x_(k+1); Q_k)`. The existing proof of `committed_energy_bound`
         only ever read the uniform order at the held state, so it is now a corollary.
         `silent_mode_reopens_only_held` is the witness: for `Q₀ = diag(1, 0)` and `Q₁ = I`, no `ε` certifies
         the uniform order, while on the held state `e₁` the held bound holds at `ε = 0`.
       - Native grades from Codex's sole validator, October 11:
         - the three Deposition owner queries and Rebase's twelve (`rebase_lands_of_half_lt` among them) use
           standard axioms only;
         - the actual consumer `Framework.HolonObject` passes its 180 queries on the exact accepted F9 object;
         - the accepted subset's postseal passes.
       - The whole `Holonics.HNN` aggregate consumer first ran incomplete. Its producing partition stopped early on
         its own projection: `Compression.Landmark.Context.Tree` compiled in `34831697329` ns against the frozen
         `34378738838` ns unit, a projection miss before any Tree query ran, not a refusal. That failed grade stays.
         The re-forecast read on unchanged source then accepted it:
         - Tree with 102 of 102 standard selectors;
         - all 30 individual producer units, plus 19 source-current frontier objects;
         - the actual HNN import with 4 of 4 standard selectors;
         - the complete composite postseal (Codex's sole validator, October 11).
       - **The Rust half, built for stiffness on the exact word** (`hnn::constitution::certify_held_growth`, its
         reading `DepositReading::held_certified`; the held state reaches it through the loaded witness,
         `FiniteContactSpans::holding`, from `ContactCut`'s change).
         - The commit certifies each changed block uniformly where it can.
         - A contact's stiffness that no uniform `ε` certifies is certified on the displacement `u_a` the commit
           holds exactly: `u_aᵀ K′ u_a ≤ (1 + ε) u_aᵀ K u_a` at the least declared `ε`.
         - A zero-energy drift turning into energy (`u_aᵀ K u_a = 0 < u_aᵀ K′ u_a`) is still refused.
         - Storage keeps the uniform order: the continuation holds its momentum `C w`, not its rate.
       - **Measured on the fixture.** Contact 1, withheld under the uniform bound alone, now refines 16 levels
         (`2^-6` to `2^-22`) and lands four entries: stiffness entry 0 takes `−1/2^22`, and the scales take
         `771/2^22`, `193/2^22` and `771/2^22`.
         - Its stiffness Gram stays rank deficient before the move, and the uniform certificate returns none. The
           test asserts both.
         - Its held displacement stores
           `50362297561055259657434112690274060151097234449560396009/52016633465647984235226624223774966537825613762359040409600`
           in the stiffness before the move. The move does not raise it: the ratio after over before is
           `553739110987537012018849748228378757398948335696451856911789361518304841/553739317698951432902317253835534504002814567620880543834787639459840000`,
           below one, so it certifies at `ε = 0`.
         - `held_certified = [Channel(1)]`. Both channels now learn on this fixture.
       - Still open:
         - storage reopening, which needs the momentum-held form `πᵀ C⁻¹ π`;
         - the charted word's held certificate, together with its carrier-aware refinement;
         - the resident (non-contact) publication path, whose held state is the Current.
     - **Codex's dependency map for the thermal join** (18:47 UTC, after G13's review), kept open at its owners:
       - The HNN thermal join consumes actual word, deposition, pump and dissipative work through shared
         thermal ports and the participating receiver clocks. A reservoir account is not yet the learned
         circuit's thermal return.
       - The carried phase comparison needs its declared physical consumer beside the modulus comparison.
       - Moving support needs measure and whole-fibre transport, with its source and chart residual
         (`NavigatorInference`, population and species owners).
       - Coupled finite-bath evolution carries the bath temperature through relaxation and restoration.
         G13's finite cell stays a diagnostic.
   - **Brandon's requirement is not met by the confidence release.** The first pass builds a small
     confidence-release step at a retained address. That does not complete dormant-mode reconstruction and
     navigation, which stays open and is connected to its owners:
     - `receiver::population::dormancy`: silent keys and their continuing phase;
     - species: reopening seeds and shares;
     - `holon::restriction::{LinearRestriction, LinearTube}`: reconstruction through the retained residual and
       the navigation defect;
     - Lean `HNN/ModeQuotient`: dynamics, variations and costates descending together;
     - `receiver::face::ReceiverWidth` and `receiver::release`: the tolerance, given the actual displaced
       receiving family.

     The off-diagonal counterexample remains the receiving test (`H = [[3,2],[2,3]]`, dormant coordinate 0:
     the probe moves `η/8`, the read at `e₁` moves `η/4`), and a diagonal probe certifies no tolerance.
   - **The whole-law re-expression stays open** (Epime's review). An exact chart transport `f′ = Pf` carries
     the off-support prior `2^k I` to `P(2^k I)Pᵀ`, which is generally anisotropic, and it can carry the
     executed dyadic `X̂` off its lattice.
     - The congruence constructor (`holon::deposition::congruence_diagonalization`) supplies a certified
       chart, but it is not by itself an arbitrary-`P` `NormalLaw` rebase.
     - The chosen family must either preserve the actual prior and lattice (including located prior
       motion), or carry the transported prior and chart.
     - The chart, decoder and residual count toward `B_Θ`, so diagonalizing need not save bits.
   - **Budget:** a budget refusal becomes a forgetting commit, never a stop. It acts on what actually grew,
     which may be the map, the remainders, the chart or the phase statistics as well as the Gram. A content
     forgetting (a coarser `W`) reports its changed readings.
   - **Consumer and acceptance:** a resident that stopped at `BudgetStop` at this commit keeps depositing.
     - Its bits stay within `B_Θ`.
     - Each forgetting commit reports its exact released part and its future alteration.
     - A confidence forgetting leaves the present readings equal to the predecessor's.
     - For bounded features and covectors and a nonzero signal, the step on a repeated reading stays above a
       positive floor.
2. **L2, strands with their own incidence (G1).**
   - **Owner:** `hnn::{encoding, field, moment}` and the word's opening.
   - **Law:** each `Encoded` carries its source incidence and clock. `Field::admit` checks it against the
     field's source rings. `SourceMoment::open` and `ingest` count only the strand's rings. The word opens
     on the sum of the open moments' storages, and siblings pay their actual ticks and leaks through
     `synchronize_clock`. The injection square `E(T_a x + B e_u) = U_a E x + J e_u` is kept.
   - **Acceptance:** two strands with disjoint incidence in one field reach only their own rings. Their
     returns deposit at the loci their forward reached. Staggered, chunked and reframed arrivals commute
     only under the admitted support and clock squares. Single-strand behaviour is unchanged.
   - **Built (October 11, host reference; `hnn::tests::strands`).**
     - `DrivenEntrance::found(field, g, β)` founds one strand on source ring `g`.
     - `Field::admit` and `Capacity::admit` accept a strictly increasing subset of the source rings. The
       capacity is sound by `N_S(n) ≤ N(n)`. A located passage still enters all source rings.
     - `SourceMoment` keeps counts for every source ring, counts only its `incidence`, and refuses another
       strand's passage. Its text carries an `incidence` row.
     - `SourceMoment::joined` takes the per-ring union of sibling strands. Overlapping incidence, continued
       sections, and cells beyond the earliest strand's clock are refused.
     - `Reference::refine_joint` refines on the joined moment.
     - Exact readings: populations A `[4, 0]` and B `[0, 5]`, joint cells `9`.
       - `s_joint(0) = s_A(0) + s_B(0)` holds on every ring.
       - Each strand's tape-free encoder covector is zero off its ring and nonzero on it, and the joint
         moment's is each strand's own.
       - The joint read compares and deposits, stepping `ReceivingMap(2)`. Strand A's read alone stepped no
         locus.
     - **Not shown:**
       - a source-port step on this field. No deposit moved a source port, and the cause is located: strand A's
         port (ring 1) lies outside the receiver's reached diamond at depth 2. Strand A's refine and compare
         reach `[Junction(2), Conductance(1), SourcePort(2), ReceivingMap(2)]`, with an open path at exponent
         `0` and a code length of exactly `3` bits. The return is limited by the causal cone, not frozen;
       - the staggered, chunked, reframed and leaky conditions;
       - a cold remount of several strand moments (`reference/passage.rs` saves at most one moment);
       - two strands entering one ring.
     - The CUDA card realizes only full-incidence passages and refuses a strand before any card state moves
       (`holonics-cuda/src/hnn/moment.rs`).
3. **L3, native charts and frames that move (F3, F4).**
   - **Owner:** `hnn::{encoding, moment}`, `compression::keys`.
   - **Law:**
     - the merge square at the moment owner, `m′(π∘u) = P m(u)`, consumed at an aeon boundary, onto which
       the continuing state restores;
     - a split as forward founding, with the fibre held;
     - the learned pairing `σ`, by key location over the matching menu from contact slip receipts.
   - **Acceptance:** re-chart at a boundary, then continue, with identical readings on the merged span and
     the fibre reported off it.
   - **Built (October 11, the moment owner; `hnn::tests::merge`).** `SourceMoment::merged(field, π)` carries
     the counts exactly, offset pairs, leaky maps and held window included. It is refused for a non-class map,
     for a merge that changes any ring's advance on some class (the clock), and for a located moment.
     Exact readings:
     - the counts square `merged(M(x)) = M(π∘x)` on a drawn 40-label passage with an offset pair, for the
       merges 4 → 2 and 5 → 3;
     - the storage square `s′(0) = P s(0)` on the field's own source port, for 5 → 3, with `P` the projection
       off every ring rotation of `E e₅ − E e₃`: the removed span has rank 6 of the storage's width 12, and the
       square is read on a nonzero storage.
   - **Not yet a storage saving.** `merged` keeps the alphabet's allocation, consolidating counts onto classes
     of the same field, so the rank-6 square does not yet realize a smaller transport (Epime's review).
   - **Finding.** A rotation-equivariant merge quotients a difference's whole rotation orbit. On this port the
     two pairs' orbits together span all 12 coordinates, so `P = 0`. Merging is a mode-level compression,
     never a class-level one.
   - **Not built:** the resident's re-chart at an aeon boundary, whose source port moves by the whole-law
     transport L1 builds; the pair port's square; the split as forward founding; the learned `σ`.
4. **L4, one held tangent over every locus kind (F6).**
   - **Owner:** `hnn::word::variation`, `hnn::physical`, `Reference::compose_return`.
   - **Law:** `MaterialDirection` and `HeldContactVariation` gain ring gains (`gain_tangent`,
     `reconstitute` from `8ca9c415`), source ports and the receiving map, each from its direct derivative.
     Publication is ordered: each `θ_(i+1)` is validated against a covector regenerated on `θ_i` through one
     finite comparator. The rebase is `J_after = (H_x J_before + H_before + H_after P) P⁻¹`.
   - **Acceptance:** a delayed comparison credits the earlier material it actually reached, through held
     publication, with no tape. This is the delayed material-derivative contract qualified in §3k;
     the existing Word-local and receiving/source/output contracts do not require historical `J`.
5. **L5, the passage over any Holarchy (G2, G3, G8, G9, G10).**
   - **Owner:** `holon::law`, `hnn::port`, `holarchy`.
   - **Law:** `HolonLaw` states a descriptor mass, a charted solve and the declared scheme, so the HNN's
     element and transit, `physics::wave`, the thermal exchange and the fluid each implement it. Each
     implementation is checked against its own scheme's conserved form and defect. Equality with
     `ReferenceHolon` is claimed only for midpoint schemes. The tests that today equate the tick with
     `ReferenceHolon` become the conformance of one implementation. The passage port's
     object becomes a Holarchy whose media implement `HolonLaw` and a plastic facet (tangent and commit). `hnn::Field` stays the HNN's chart of it. Loaded parametrons interconnect
     by retaining their element relations blockwise; the Dirac join is linear and the nonlinearity stays in
     the elements.
   - **Acceptance:** C1 on a ring–contact–ring Holarchy with loaded rings.
   - **L5a, built** (merged at `35ad12c83`): the ring element, the contact transit and the staggered wave chain
     implement `HolonLaw` against their declared schemes.
   - **L5b, built and refuted as first stated** (`502579cb6`).
     - The junction is the Kirchhoff node's scattering chart (`JunctionLaw`).
     - The tick is the ordered composition of the Holons' midpoint words, exactly.
     - It is not the midpoint of `Field::holarchy`: a different spectrum, a different conserved form, a
       different support (§3b).
     - **Open:** the whole tick as a `HolonLaw` with a declared wave-digital scheme; the node law for a rotating
       or resonator-bearing ring; and G2's loaded join, which needs `Holon::interconnect` to keep
       `LoadedParametron` blockwise, a per-block scheme in `ReferenceHolon`, and the drift defect.
6. **L6, the fluid medium executing (G3, C6).**
   - **Owner:** `physics::fluid`, `holon::law`, the thermal port.
   - **Law:** the fluid on the cell complex as a Holon, with each atlas row used only under its hypotheses.
     - The incompressible medium: a divergence-free velocity coholon on a closed complex and a frozen
       advecting velocity, so the step is the exact Cayley step (`fluid.advection-skew`,
       `fluid.paired-swing-cayley`), with viscosity as a resistive element.
     - The compressible acoustic medium keeps its density, continuity, pressure constitution and boundary
       work explicit. Its non-skew advection is booked work with an exact residual. The Hodge projection is a
       receiver reading with its own square and residual, not a receipt the stored wave inherits (Epime's
       review).
     - The complex fluid keeps its signed exchange `2⟨a, B(b, b)⟩` (`fluid.complex-euler`), distinct from MHD
       and from a real field's Fourier chart.
   - **Acceptance:** the per-tick energy balance closes exactly, with viscous heat booked to the thermal
     port, and Kelvin's circulation is reported on a declared cycle.
     - Helicity is read as the medium's own discrete `⟨α, dα⟩`. The existing `fluid.helicity-linking`
       owner is a finite crossing-population reading, and is joined only where a consumer makes the join.
     - This is the medium speech travels through and the one complex NS is studied in.
7. **L7, plural codas and globe receivers (C7, G4, G5; §3b).**
   - **Owner:** `aeon`, `hnn::reference`, `receiver::reception`.
   - **Law:** every receiver's section closure is reported, carrying the actual interior and its remainder.
     Its fibre, and any separately certified reduction or coded reading (with its future family), are
     reported beside the joint carry-out. The comparison is mutual where both participants are plastic, and
     each plastic participant's actual reached update is shown; naming an `Encoded` target "the other
     participant" does not make it plastic. A held, refused or failed reading is returned and deposited
     from.
   - **Globe receiver (§3b):** a receiver is a Holon with an interior behind a boundary port. Its reading
     is its causal chord `H(s) = C(sI − A)⁻¹B`: the residues on the interior's modes, whose exact poles are
     enclosed, read at the receiver's grain, with power and projection residuals.
   - **Acceptance:** two receivers of coprime periods on one passage report their own codas, and the joint
     clock's coda is one of them. A globe receiver's reflection of a two-mode arrival reports the two
     excited modes exactly, and nothing on an unexcited mode.
   - **Reuse:** `physics::wave::WaveChain::{bind_receiver, return_material}` (`chain.rs:617, 648`) already
     derives the native `JointLaw` and crosses a changed storage law at the same charges, fluxes and clock. It
     is the reuse candidate for the continuing receiver and material composition.
   - **Neck and colour (§3c):** behind a neck of width `r`, at most `r` independent readings. Two spectra
     of equal colour are reported as one perceived class, with their difference in the receiver's
     kernel.

[agent-inferred] **The work is split by owner.**
- L1 and L6 touch disjoint owners from L2, so they run in parallel with it, each in its own worktree and
  `CARGO_TARGET_DIR`.
- L3, L4, L5 and L7 follow, in that order, on the joined result.
- Epime reviews each pin read-only and holds the sole validation queue.

## 7. Recorded failures this plan could repeat

- **An authored routine standing in for learning.** None is declared. Speech's tube, pump and bank are
  declared families whose keys are located.
- **Text, or now speech, as the exception.** Every join is a library owner with no modality in it. Speech
  is §1's application only.
- **A refusal answered with a larger limit.** L1 does not raise `B_Θ`. It forgets confidence, which keeps
  every reading.
- **An uncertified deposition step.** L1's forgetting moves no reading. L4's ordered publication validates
  each step on its own contemporary covector; the counterexample of the M2 brief, where independent
  certificates do not compose, is why.
- **A located cause carried unrepaired into a new consumer.** §4's items are each repaired at their owner
  before the speech consumer is built.
- **A design thought in the programming language.** The blueprint is stated in Holons, gluing, fibres,
  squares and pairings.

## 8. Questions for Brandon

[definition] None is open after the history read. His messages settle each choice this plan makes:
- forgetting is lawful: "learning can be lost (masked or erased)", October 9;
- the whole model is built first;
- speech follows the library;
- there are no privileged codas.
