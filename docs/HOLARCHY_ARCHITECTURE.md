# Holon & Holarchy as Executable Wave–Particle Data Structures

This guide derives the executable C23 + NVPTX data structures in [`src/holon`](../src/holon/holon.h) (and [`src/holon/holon.card.c`](../src/holon/holon.card.c)), unifying the wave-digital medium ([`src/wave`](../src/wave/wave.h), [WAVE_MEDIUM](WAVE_MEDIUM.md)) with Lean's formal `PortHolon` ([`Holon/Element.lean`](../lean/Holonics/Holon/Element.lean)), `Dirac` ([`Holon/Dirac.lean`](../lean/Holonics/Holon/Dirac.lean)), `Cayley` ([`Holon/Cayley.lean`](../lean/Holonics/Holon/Cayley.lean)), `Holarchy` ([`Holarchy/Join.lean`](../lean/Holonics/Holarchy/Join.lean)), and `Transport` ([`ContinuingTube.lean`](../lean/Holonics/Transport/ContinuingTube.lean), [`JunctionLaw.lean`](../lean/Holonics/Transport/JunctionLaw.lean))—without repeating past eras' mistakes.

## 1. Why Past `Holon` Data Structures Failed

1. **October Rust (`d5ed4adc1`):** Literally transliterated Lean *verification certificates* into runtime structs (`BigInt` rational matrices `[F | E]` validating $FE^T + EF^T = 0$, `SymmetricForm` inertia checks, heap binary `Arc<Join>` trees). Mathematically faithful, computationally unrunnable at scale or on GPU warps.
2. **November Rust (`8d019d50`, `crates/engine`):** Dropped `Holon` and `Holarchy` for flat masked attention + integer Adam. Aligned fixed 2-digit columns (`93/96`), failed carry chains past two digits, and had no compositional interconnection.
3. **December C (`src/simplex` + `programs/waves.c`):** Reduced the medium to 1D Kneser-Ney + standalone LPC, discarding clean text/code/arithmetic corpora and all non-local relational structure.

## 2. The Cayley Wave-Scattering `Holon` and Flat CSR `Holarchy`

By the Cayley transform (`Holon/Cayley.lean`), any power-neutral Dirac bond $(f, e)$ converts identically into incoming/outgoing unsigned opposing wave pairs $(a, b)$ with port power $\langle e, f \rangle = \tfrac{1}{2}(\|a\|^2 - \|b\|^2)$.

- **`Holon` (SoA wave-particle cell):** Holds Lean's exact four port slices (`Ports σ ρ π α`):
  - **Storage $\sigma$:** Conjugate wave-particle pairs `(q, p)` + `Turning` phase rings `(at, period, turns)`.
  - **Resistive $\rho$:** `WavePair` cancellation contacts recording exact physical annihilation heat $2\min(f,b)$.
  - **External $\pi$:** Wave-scattering boundary ports `(a, b)` plus a coarse restriction handle feeding a parent Holon.
  - **Active $\alpha$:** Parametric pump ports modulating interior impedances or locking subharmonic wells.
- **`Holarchy` (flat dynamic CSR hypergraph of `Holon`s):** Shared external ports `(holon_A, port_A) ↔ (holon_B, port_B)` obey Lean's identity port-join law (`f_B = -f_A`, `e_B = e_A`, `interfacePower = 0`, `sharedFace_silent`). In wave variables, that entire law is a zero-cost, branch-free unsigned register swap executed in parallel across all wires on the RTX 4080 SUPER (`holarchy_exchange_ports` in [`src/holon/holon.card.c`](../src/holon/holon.card.c)):
  $$a_B \leftarrow b_A, \qquad a_A \leftarrow b_B$$
  Interface power cancels identically by construction; hiding paired ports exposes the remaining unpaired ports as the composite Holon's $\pi$.

## 3. Wave–Particle Duality & Exact Pythagorean Torsion

Excitations are simultaneously **extended waves** (dispersive cavity interference, 2D Huygens–TLM diffraction, Kelly–Lochbaum reflections) and **mobile discrete particles** (localized 2-simplex coincidences, carry/borrow quanta, refractory spikes, torsion windings, scoped wormhole keys).

- **Kirchhoff multi-port scattering (`holon_scatter_kirchhoff`):** Passive $m$-port junction $b_i = \frac{2}{\sum Z_j}\sum Z_j a_j - a_i$ in exact unsigned `WavePair` arithmetic.
- **Exact Pythagorean / Cayley Torsion (`holon_torsion_step`):** Replaces unstable explicit-Euler springs with an exact integer orthogonal rotation on conjugate 2-planes $(q_1, q_2)$ with integer twist ratio $\tau = n/d$:
  $$R(n/d) = \frac{1}{d^2 + n^2}\begin{pmatrix} d^2 - n^2 & -2dn \\ 2dn & d^2 - n^2 \end{pmatrix}$$
  Strictly norm-preserving ($q_1'^2 + q_2'^2 \le q_1^2 + q_2^2$), zero floats, zero signed types, injecting chiral curl/helicity that breaks detailed balance without energy blowup.

## 4. Universal Biological Receptors & Shaped Cavities

- **Rods (`HolonRod`):** Broadband unsigned energy/envelope integrators detecting macro-landmarks (speech pauses/syllable bursts, image frame borders, clause/block boundaries).
- **Cones (`HolonCone`):** Channel-selective resonant ratios whose kernel ($\ker \pi_{\text{cone}}$) defines metamer equivalence classes across speakers, handwriting slants, or distributional synonyms.
- **Steerable Antennae (`HolonAntenna`):** Active boundary couplers that pivot lag/slot offsets `(slot_delta, offset, reflected)` to minimize annihilation heat across necks and folds.
- **Tubes, Necks, Folds, Junctions & Wormholes:** Longitudinal transport commutes with transverse renormalization (`ContinuingTube.lean`). High-branching / non-repeating symbols act as **Necks** (pinches) and **Folds** (mirror boundaries, $U S U = S^{-1}$); valence-$\ge 3$ **Junctions** balance tangential phase and normal carry flux (`JunctionLaw.lean`); **Wormholes** bind distant stations across scopes with explicit winding/holonomy.

## 5. Unsupervised Discrete Logic: Arithmetic & Code Without Canned Solvers

Implemented in `HolonLogic` ([`src/holon/holon.h`](../src/holon/holon.h)) with **zero hardcoded digits, operators, or brackets**:

1. **Unsupervised Neck Discovery:** Identifies structural delimiter/operator symbols strictly from bigram topology (zero self-repeat + structural frequency or left/right neighborhood asymmetry).
2. **Forward & Dihedral-Reflected Antennae:** Aligns symbols across a fold neck both forward (`slot 0[j] → slot 1[j]`, solving unseen-length copy) and reflected (`slot 0[L-1-j] → slot 1[j]`, solving unseen-length reverse).
3. **Right-Aligned Valence-3 Junction + Bidirectional Carry/Borrow Wave:** On binary records `A [op] B [fold] C`, discovers the neutral identity symbol $z$ automatically at $r=0$ (`(a, z) → a`), learns the base collision map at $r=0$, and attributes every deviation at $r \ge 1$ backward to `(a_{r-1}, b_{r-1}, c_{in})` as a discrete carry/borrow particle. At write time, one right-to-left wave sweep settles carries across arbitrary widths (`2–20+` digits) before emitting left-to-right—solving unseen 6–8 digit addition carry cascades and subtraction borrow cascades from 2–3 digit training streams alone.
4. **Unsupervised Torsion Pairs & Scoped Wormhole Binding (Code Logic):** Discovers conjugate delimiter pairs (`()`, `[]`, `{}`) strictly by zero-negative, elastically bounded winding (`max_w * 16 < count`, forward return-to-zero dominance), tracks live scope winding depth, and binds assignment/parameter identifiers into scoped wormhole cavities that constructively reinforce in-scope references downstream.

## 6. Cross-Modal Compounding: Multi-Step Echoes & 2-Level Speech Holarchy

- **Multi-step phase-echo time-reversal in `WavePortCavity`:** Reflecting a composite 2-step phase-echo `(prev_sym, sym)` backward breaks the single-letter 28-mode ceiling on clean prose (`transcripts.txt`) and Python code (`python-codes-25k`), scaling interior semantic/syntactic cavities naturally with corpus richness.
- **2-Level Speech `Holarchy`:** Wires **Holon 0** (8 ms Kelly–Lochbaum vocal-tract cavity, `src/wave`) through its coarse $\pi$ port and a **Rod** envelope landmark detector to **Holon 1** (higher-order syllable/word coincidence sequence Holon over vocal-tract mode IDs), lifting open-loop audio from 16 ms vocal whispers into multi-syllable speech trajectories—and exposing external ports ready to couple directly with clean transcript Holons.
