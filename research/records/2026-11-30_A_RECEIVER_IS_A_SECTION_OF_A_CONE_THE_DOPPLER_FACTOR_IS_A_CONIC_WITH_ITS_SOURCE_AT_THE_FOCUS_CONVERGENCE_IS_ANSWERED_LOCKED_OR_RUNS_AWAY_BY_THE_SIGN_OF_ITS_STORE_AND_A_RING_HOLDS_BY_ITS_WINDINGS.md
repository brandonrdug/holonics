# A receiver is a section of a cone: the Doppler factor is a conic with its source at the focus, convergence is answered, locked or runs away by the sign of its store, and a ring holds by its windings

November 30, 2026, evening. Claude, the formal thread for orchestration, continuing
[the orchestration record](2026-11-30_A_CRAFT_IS_SPLIT_ACROSS_PARTS_OR_ACROSS_TIME_THROUGH_A_STORE_OF_PARTIALS_A_CONDUCTOR_IS_A_FASTER_CHANNEL_THAT_BUYS_THE_COHERENT_FACTOR_A_PIN_IS_A_CYCLE_THAT_CARRIES_A_STRESS_AND_A_MASS_IS_THE_HELD_PART_OF_A_CURRENT.md).
Lean: [`HolonicsResearch/Foundation/ConeSection.lean`](../../lean/HolonicsResearch/Foundation/ConeSection.lean).
Receipts: [`receipts/2026-11-30_cone_section/`](receipts/2026-11-30_cone_section/).

Weights are mine. `standard` marks a published theorem, `from training` a figure recalled without
reading its source in this pass, and `agent-inferred` a reading of mine. Brandon's words are
paraphrased.

## 0. The lens

After the answer on the card's and the host's colonies, Brandon wrote that his mind moves freely
between the egg's shape, relativity and the elliptical Doppler spectra a frame sees of the face it
observes, and that this is probably the whole abstraction. Literal eggs would then be the faces of
long cycles seen at particular moments. His intuition runs on to:
- lightning leaders and polarized plates;
- shells, and circuits of form in general (voltage, and loops that close over space and time);
- crystallization (not necessarily frozen) with fractal behaviour, and how shapes emerge in nature;
- winding and crossing grains that see the contours of faces;
- the fine lattice: atoms, DNA, proteins and carbon rings as entropy lenses;
- the elements of Plato's *Timaeus*, and cones and rods as what observation converges into.

He asked for the abstract geometry to lead, since his words are referents that do not always
respect it. He once called this optics "Holonic Interactions".

## 1. What the tree held

- `egg.elliptic-family`: Hügelschäffer's egg is a Legendre curve whose modulus is `λ = k⁻⁴`,
  where `k² = (1 + β)/(1 − β)` is the Doppler ratio and `β = w/a = tanh χ` a rapidity.
- `egg.hyperbolic-circle`: an equal-distance region of the hyperbolic plane is an off-centre
  Euclidean circle.
- The egg as a generator read as a whole: [ELEMENTARY_OBJECTS](../../docs/ELEMENTARY_OBJECTS.md#the-egg-a-generator-read-as-a-whole).
- Lightning and growth: `heat.leader-breakdown` (lightning and canyon carving as one deposition
  loop, growth `∝ |⟨dφ, e⟩|^η`), `em.streamer-drift`, `fluid.adaptive-conductance` (Murray, Physarum).
- Joints and locks: `deposition.threshold-regimes` (snap, crackle, pop), and
  `rotation.lock-or-quasicrystal` (a crystal is a cycle of the joint clock, a quasicrystal an
  irrational one).
- Closure and observation: `globe.closed-mesh-twelve` (twelve pentagons),
  `winding.crystallographic-restriction`, `coupling.holonic-platonic-diffraction`,
  `wave.metamer-unison`, `cell.hexagon-three-classes-mod-common-mode`, `tube.backbone-linkage`.
- Clocks, index and stores: `code.stretch-unit-orbit` (a stretch is a boost),
  `mass.index-to-crossing-rays`, and `em.held-store-sets-the-speed` (this afternoon).

## 2. The law

**An event's spread is a cone; a receiver's "now" is a plane through it; what the receiver sees is
the section, a conic; the conic's shape is the receiver's motion relative to the source; the
section's next order (a "now" that bends, because the motion changes or the medium is graded) turns
the conic into an egg; and what the section cannot tell apart is its kernel.** The three conics are
the Swing's three motions: the ellipse the turn, the parabola the shear, the hyperbola the boost
(`motion.*`). Weight 0.8 for the composition (`agent-inferred`); each part below is standard or
checked.

## 3. The Doppler conic, the hodograph and the egg

`doppler_conic` (Lean): the Doppler factor `1/(γ(1 − β cos θ))`, plotted by direction, is the
ellipse `(x − γβ)²/γ² + y² = 1`. The source sits at a focus, the eccentricity is `β`, and the
semi-axes are `γ` and `1`. Its far vertex is the Doppler ratio `k = √((1 + β)/(1 − β)) = e^χ` and
its near vertex `1/k` (the receipt checks both to fifteen places).

The egg's modulus is therefore the squared ratio of the conic's near and far vertices:
`λ = k⁻⁴ = ((1/k)/k)²` (`egg.elliptic-family`). This is an identity once both rows are read. As a
reading (0.6): the egg is what a receiver's frame does to a cycle, and its lopsidedness is how fast
the frame moves along the egg's axis. This is his "Doppler elliptical spectra of the face a frame
observes", written as one conic.

Hamilton's hodograph (`orbit_x_hasDerivAt`, `orbit_y_hasDerivAt`, `kepler_hodograph`, Lean;
Hamilton 1846, `standard`): on the orbit `r = p/(1 + e cos θ)`, carried at the angular rate `h/r²`,
the velocities lie on a circle of radius `h/p` whose centre is offset by `e h/p`. A closed orbit
read by its velocities is an off-centre circle, the shape of `egg.hyperbolic-circle`, and its
offset is the eccentricity (the receipt integrates one orbit: deviation `2·10⁻¹⁴`). One cycle shows
an ellipse in position and an off-centre circle in velocity: two sections of one object.

A literal egg is a long cycle (a life) cut at one epoch: the whole generator held in its most
compressed section, which is how the guide defines the egg (weight 0.7).

## 4. Convergence: answered, locked or run away

**One dispersion, two signs** (`dispersion_two_signs`, `jeans_length`, Lean): `ω² = c² k² + s`.

- **Answered.** A store that pushes back (`s > 0`) never lets `ω²` fall below zero: every
  convergence is answered by a wave. This is a plasma's `ω_p²`, and with `s = m² c⁴/ħ²` a massive
  particle's, the held store of `em.held-store-sets-the-speed`.
- **Runaway.** A store that pulls (`s < 0`, gravity's `−4πGρ`) makes `ω²` negative below
  `k² = −s/c²`. Longer wavelengths grow instead of ringing (Jeans 1902, `standard`), and the length
  is `c √(π/(Gρ))`: about 1.5 light years at 200 m/s and `10⁻¹⁷ kg/m³` (receipt).

**Mass and collapse are the two signs of one law**: a held store that pushes back gives a current
its mass, and one that pulls makes a mass by collapse (weight 0.85; the identification of the Jeans
instability with a negative mass term is standard). This sharpens the afternoon's reading of mass
as convergence the medium could not answer in time.

**Locked.** Where the front settles into a period it is a crystal: a lock of joint clocks, with a
quasicrystal as the irrational case (`rotation.lock-or-quasicrystal`). Crystal does not mean frozen:
liquid crystals, quasicrystals and time crystals are locks of other clocks.

**Growth fronts** (`standard`): a front that advances at the field's normal gradient, with the field
harmonic outside it (Laplacian growth), is unstable when flat, because a bump gathers field lines
at its tip (Mullins and Sekerka 1964).
- Surface tension answers the short bumps.
- With the lattice's anisotropy the tips lock to its axes: a snowflake's six arms.
- With none they branch without end: diffusion-limited aggregation, of dimension about 1.71 in the
  plane (Witten and Sander 1981).
- Lightning is the same growth with the field raised to a power `η` (Niemeyer, Pietronero and
  Wiesmann 1984; the tree's `heat.leader-breakdown`). The channel's conductance grows with its own
  current until the return stroke closes the loop, the deposition loop of Physarum and Murray
  (`fluid.adaptive-conductance`).

**Crystallization with fractal behaviour is the runaway branch of growth, held at its tips by a
lock** (weight 0.75, `agent-inferred` as the composition). A polarized plate is the front's other
face: charge held on two surfaces until the field between them reaches breakdown, and the leader is
that store discharging along a path it builds.

## 5. Closure holds

- **A ring's modes are its windings** (`ring_mode`, `ring_mode_energy`, Lean). On a ring of `N`
  sites the mode `j ↦ ω^j` with `ω^N = 1` is moved by its two neighbours to `2 cos(2πk/N)` times
  itself; the receipt checks the six-ring. Electrons fill the windings `k = 0`, then the pairs
  `±1, ±2, …`, so shells close at `2, 6, 10, … = 4m + 2` (Hückel, `standard`), and benzene's six
  close the first pair. A closed shell under a magnetic field carries a ring current: a loop that
  holds a winding, the pin of the orchestration record read in electrons (weight 0.8).
- **A shell holds by twelve defects.** A closed shell of hexagons needs exactly twelve pentagons
  (`globe.closed-mesh-twelve`): C₆₀'s twelve pentagons among twenty hexagons, the virus capsids of
  Caspar and Klug, compound eyes. Its curvature lives at the defects.
- **Plato's solids.** A lattice admits only 1-, 2-, 3-, 4- and 6-fold turns
  (`winding.crystallographic-restriction`). So the icosahedron and the dodecahedron of the
  *Timaeus* are the five-fold shapes no lattice can tile and every closed shell of this kind must
  use. The *Timaeus* built its elements from two right triangles: faces composed into closed
  solids, which is the tree's diffraction of a face orbit (`coupling.holonic-platonic-diffraction`)
  (weight 0.7).
- **Tissues** hold shape set points as voltage patterns across cells joined by gap junctions
  (Levin's bioelectric work, `from training`, 0.6). These are circuits whose loops close over space,
  and over time as a shape regrows to them.
- **DNA** is the tree's helical code (strands paired by a fixed-point-free involution). A protein
  folds by pinning small loops first and converging into a basin (folding funnels, `from
  training`, 0.6). The crossings of its backbone are its coarse word (`tube.backbone-linkage`).

## 6. Cones and rods: observation as a quotient

Three kinds of cone turn a whole spectrum into three numbers, so colour is a quotient. Metamers,
different spectra with one colour, are its kernel, and two receivers of one population of modes
each merge what the other separates (`wave.metamer-unison`). Rods are one channel at high gain.
**Every observation is a section, and what it cannot tell apart is its kernel**: that is Holonic
Interaction read as optics. The entropy lens of a carbon ring is the same statement, since a ring
admits only its windings and merges every configuration that winds alike (weight 0.75,
`agent-inferred`).

## 7. What follows for the machine

- A change of tempo is a boost (`code.stretch-unit-orbit`), so a held voice and its copy played at
  ratio `k` should ring the sound line's prime circle bank as one pattern moved by `log k` along log
  period, never as a new pattern. Guess (0.6, a host read on the lead's saved states): the copy's
  bank response, shifted by the nearest ratio of bank periods to `k`, correlates with the
  original's at least twice as well as unshifted.
- Growth with a lock: a part founded where tension gathers (`contact.tension-founds-face`) behaves
  as a growth tip. Without a lock (a pin from the field's own periods) its founding branches without
  end, and with one it settles. This is a reading for the founding law, which the engine does not
  yet hold.

Not transferred: biology's and astronomy's figures, the Hückel energies, Levin's results. They are
charts.

## 8. Receipts

- [`checks.py`](receipts/2026-11-30_cone_section/checks.py) and its output:
  - the Doppler conic at `β = 0.3, 0.6, 0.9` (deviation under `4·10⁻¹⁵`, forward vertex equal to
    the Doppler ratio);
  - a Kepler orbit integrated over twenty time units against its hodograph circle (`2·10⁻¹⁴`);
  - the six-ring's modes against `2 cos(2πk/6)`, and the closed shells `2, 6, 10, 14`;
  - one Jeans length.
- Lean: `HolonicsResearch/Foundation/ConeSection.lean` builds at the pinned toolchain in a cloud
  container.
- Atlas rows: `frame.doppler-conic`, `motion.kepler-hodograph-circle`,
  `winding.ring-modes-are-windings`, `wave.dispersion-two-signs`.
