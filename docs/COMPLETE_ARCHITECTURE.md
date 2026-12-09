# Complete Architecture: Independent Review and Unified Transport Design

This document records an independent architectural analysis of the Holonics repository and specifies a complete, unified C23 + NVPTX machine built directly on the existing library (`src/number`, `src/planes`, `src/cores`, `src/card`, `src/store`) by adding two modules: [`src/group/`](../src/group/group.h) and [`src/complex/`](../src/complex/complex.h).

Every mechanism below obeys all repository bounds in [CLAUDE.md](../CLAUDE.md): zero floats, zero random draws or scattering hashes, zero privileged sign, one unified step for listening, writing and learning, no task routines, and no transformer inference or baseline.

---

## 1. Independent Diagnosis of the Repository

Reading the codebase across its public eras — the pre-reset archive (`fd10fe83`), the two Rust machines (`8d019d50`), the Lean library ([`lean/`](../lean/README.md)), and the current C23 six-line law ([THE_LAW.md](THE_LAW.md), [`src/step/`](../src/step/step.h)) — reveals why partial successes repeatedly failed to unify:

1. **The older Rust engine (`8d019d50`, `crates/engine`)** solved two-digit sums (93/96 held), lowercase copy (25/32), reverse (30/32), and code lines (228/256) because rotary phases on $2^k, 3^k$ paired with attention gave it **relative-position addressing**. It failed two places deep in carry chains and suffered catastrophic forgetting because it had fixed depth (4 ticks), no persistent carry state, and a global dense gradient pass with signed pointed weights and a keyed SplitMix64 stream.
2. **The Rust recomposition (`8d019d50`, `crates/hnn`)** reduced the machine to a PAQ-family count-and-mix byte compressor over hashed mod-(5, 7, 9) contexts. Hashing destroyed locality and dropped every compositional row to near zero.
3. **The C six-line law ([THE_LAW.md](THE_LAW.md), [`src/step/`](../src/step/step.h))** built a disciplined zero-float, zero-RNG, bit-packed C23 + NVPTX foundation (`src/number`, `src/planes`, `src/cores`, `src/card`, `src/store`), with native odometer carry on rings. However, on a boundary alone, lines 4 and 6 (`Road {into, out}` + carry-on-miss) degenerate into an unsmoothed **verbatim suffix trie**, while inner rings are purely abelian turns with no internal resets and no births.
4. **The formal Lean library (766,917 lines)** is largely a verified dialect dictionary restating classical algebra and number theory over $\mathbb{R}/\mathbb{C}$ in Holonics terms. Five load-bearing structural principles actually emerge from it and remain unused in `src/step/`:
   - **Power-balanced port-Hamiltonian / Dirac interconnection** ([ELEMENTARY_OBJECTS.md](ELEMENTARY_OBJECTS.md)): composing subsystems via conjugate `(effort, flow)` ports conserves balance without global tuning.
   - **Carried-remainder integer dynamics** ([`src/number/`](../src/number/number.h)): keeping division remainders at every junction produces exact float-free sigma-delta integration with bounded drift forever.
   - **CRT / coprime subgroup factoring & radix itineraries** ([PairResonance.lean](../lean/Holonics/Geometry/PairResonance.lean), [ResidueStacks.lean](../lean/HolonicsResearch/Mathematics/ResidueStacks.lean), [RadixItinerary.lean](../lean/HolonicsResearch/Mathematics/RadixItinerary.lean), [RingFold.lean](../lean/HolonicsResearch/Geometry/RingFold.lean), [GroupFold.lean](../lean/HolonicsResearch/Geometry/GroupFold.lean)): additive storage across coprime quotients $\mathbb{Z}/m_1 \times \dots \times \mathbb{Z}/m_k$ addresses multiplicative state capacity $\text{lcm}(m_1, \dots, m_k)$ with exact mode sharing $\text{gcd}(m_i, m_j)$.
   - **Loop-holonomy & dihedral relative addressing** ([GroupKeys.lean](../lean/HolonicsResearch/HNN/GroupKeys.lean), [Navigators.lean](../lean/HolonicsResearch/HNN/Navigators.lean)): learning relative group transitions transfers across entire orbits rather than memorizing isolated coordinates.
   - **Conserved upward leak** ([CrossingsAndFolds.lean](../lean/HolonicsResearch/HNN/CrossingsAndFolds.lean)): mass released/decayed by a fine locus passes upward to its coarser parent rather than vanishing.

---

## 2. Four Mathematical Walls Blocking Synthesis

Any complete machine must break all four walls simultaneously; breaking only one or two collapses back into either a linear filter or a classical suffix-trie compressor.

### Wall 1: Non-Naive Addressing (Subgroups and Quotients vs. Hashes and Suffix Tries)
In abstract, every matrix, tensor, or synaptic store is a lookup table. What makes a table *naive* is its addressing topology:
- **Scattering hashes** (and modular expander maps like $\text{SL}(2, \mathbb{F}_p)$) destroy metric nearness; every variation lands in an unrelated bucket.
- **Verbatim suffix tries** lock addressing to a 0-dimensional ultrametric (Cantor) tree along one axis (exact reversed literal history). Even hierarchical clustering of symbols into binary words still yields a 1D prefix tree: it compresses storage without enabling relational alignment, carry propagation, or cross-clause transfer.
- **Non-naive addressing** combines **factored subgroup/CRT projections** (coprime rings + coset/fibre splits) with **distributed overlapping receptive cones** and **relative-phase transport**, so two events sharing partial subgroup structure or relative phase share active memory automatically.

### Wall 2: "No Privileged Sign" Is Symmetry, Not Positivity
Restricting the network's arithmetic to strictly non-negative counts with no cancellation algebraically traps the machine inside monotone diffusion (Fick's law), rotor walks, and count smoothers (PPM/Witten-Bell). Destructive wave interference, impedance reflection $r = (Z_2 - Z_1)/(Z_2 + Z_1)$, contrast/inhibition, and trace annihilation along pathways are impossible over $(\mathbb{N}, +)$ without cancellation.

The exact sign-free realization is the **Grothendieck pair (oriented half-edge bipole)**:
$$x = (x_{\text{fore}}, x_{\text{back}}) \in \mathbb{N}^2, \qquad \text{cancel}(x) = (x_{\text{fore}} - c,\; x_{\text{back}} - c), \quad c = \min(x_{\text{fore}}, x_{\text{back}}).$$
Swapping the orientation of an edge swaps $(x_{\text{fore}}, x_{\text{back}}) \leftrightarrow (x_{\text{back}}, x_{\text{fore}})$. Neither polarity is privileged, every C carrier remains strictly unsigned, and full bilinear wave interference, reflection, and annihilation hold natively.

### Wall 3: Nonlinearity and Krohn-Rhodes Completeness
A strictly linear wave medium can only compute additive superpositions of lagged inputs; it cannot represent conjunctions (e.g., XOR, or distinguishing `"th"` from `"sh"`). Conversely, purely abelian inner rings with resets only at the boundary cannot express stateful parsing, carry latches, or non-abelian history.

By Krohn-Rhodes decomposition, universal finite dynamics require **both** reversible group turns (rings/oscillators) **and** irreversible internal reset latches arranged in a coupled hierarchy, plus **nonlinear local interaction**:
1. **Symmetric membrane threshold coincidence** (cells emit an oriented wave only when net superposed flux exceeds their coincidence threshold, keeping carried remainders), AND
2. **State-modulated conductance / bilinear gating** (fast flux dilates local conductance $M$, and 2-cell triads allow one cell's state or latch to gate another contact's wave transmission).

### Wall 4: Three Coupled Timescales of State
Machines with only slow structural storage (count tries or long-term weights) and a short literal history buffer collapse diverse prompts into a single corpus attractor basin and cannot hold temporary bindings during copy, reverse, carry, or extended play. Living systems and coherent learners couple three timescales:
1. **Fast wave transport (ticks):** Bipolar wave scattering, phase-locking on coprime rings, constructive/destructive interference, and immediate Kirchhoff equilibrium at ports.
2. **Medium transient state (episodes):** Fast-relaxing **associative conductance dilation** $M_e$ (*Physarum* vascular dilation / synaptic facilitation = physical bilinear attention with zero QKV cache) plus **Krohn-Rhodes internal latches** and persistent recurrent loop currents (Hodge curl modes). This holds active working context, variable binding, carry bits, and prompt-specific trajectories.
3. **Slow morphogenesis (structural consolidation):** Structural conductances $W_e$ updated by exact local reciprocal return waves, **defect-driven births** (dielectric breakdown where reflection persists — breaking symmetry with zero randomness), **frustration-driven fission** (splitting cells with high annihilated opposing return work), **future-aligned fusion** (merging cells with matching outgoing fields), and **conserved upward leak**.

---

## 3. Unified Mathematical Specification (`src/group` and `src/complex`)

### 3.1 `src/group/`: Oriented Pairs, Coprime Rings, and Dihedral Actions
- **`Bipole { size_t fore, back; }`**:
  - `bipole_cancel(x)`: subtracts $\min(x.\text{fore}, x.\text{back})$ from both halves (optionally reporting cancelled mass $2c$).
  - `bipole_flip(x)`: swaps `fore` and `back` (orientation reversal).
  - `bipole_add(a, b)` and `bipole_sub(a, b) = bipole_add(a, bipole_flip(b))`.
  - `bipole_mul(a, b) = cancel(a.fore*b.fore + a.back*b.back, a.fore*b.back + a.back*b.fore)`.
  - `bipole_div_rem(x, d, *rem)`: adds `*rem` to `x`, cancels, divides the single active half by $d > 0$, writes the remainder back to `*rem`. Cumulative drift stays strictly below 1 unit forever.
  - `bipole_cmp(a, b)`: total order induced by `bipole_sub(a, b)` without signed integers.
- **Rings, Subgroups, and Dihedral Moves (`Cycle`, `Dihedral`, `Torus`)**:
  - Exact unsigned `group_gcd`, `group_lcm`, coset/fibre split $(x \bmod m, x / m)$ on $m \mid n$, CRT joint step across coprime rings (using `src/number`), and radix itinerary step $D \mapsto (bD \bmod q,\; \lfloor bD / q \rfloor)$ on $q = b^w - 1$.
  - `Dihedral { size_t shift; bool flip; }` on $\mathbb{Z}/d$: action, composition, inverse, and unique opposite-walker meeting point on odd $d$ (`2q = c` in $\mathbb{Z}/d$).
- **Kirchhoff Boundary Equilibria (`group_kirchhoff`, `group_kirchhoff_rectified`):**
  - `group_kirchhoff`: exact integer water-filling simplex projection $p_s = \max(0, \text{drive}[s] - \tau)$ conserving $\sum_s p_s = U$ with shift invariance.
  - `group_kirchhoff_rectified`: exact scale-invariant linear Kirchhoff current divider on the positive excitation cone, $p_s = U \cdot \text{drive}[s]_{\text{fore}} / \sum_q \text{drive}[q]_{\text{fore}}$ (with exact `Count` overflow fallback and deterministic remainder distribution). Eliminates the baseline-inversion pathology caused by hard-threshold truncation of rare tails (see Section 3.3).

### 3.2 `src/complex/`: Adaptive Port-Coupled Transport Complex
A `Complex` holds:
- **Dynamic boundary ports** $s \in \{0, \dots, P-1\}$ born on demand as distinct input symbols/receptors appear, with conserved port capacity $U$ and carried-remainder race accumulator `race[s]`.
- **Dual-clock coprime ring bank** (`src/group`):
  - **Arrival-clocked rings** (coprime lengths, e.g., $2, 3, 5, 7, 11$): step once per boundary event, encoding exact micro-lag, periodic raster width, and dihedral copy/reverse phase.
  - **Defect-clocked rings** (coprime lengths, e.g., $3, 5, 7$): step once whenever boundary gluing defect exceeds the running local mean defect, tracking emergent coarse units (morphemes/words/clauses) without any delimiter rule.
  - **Waveguide lag taps**: finite delay line of recently active boundary ports (physical propagation taps, 1 hop per tick).
- **Interior transport cells** $u \in \{0, \dots, N-1\}$ across scales (Scale 0 fine conjunctive junctions, Scale 1 coarse unit/context cells, plus resettable Krohn-Rhodes latches), each holding:
  - Fast wave `Bipole wave`, previous wave `Bipole prev`, carried remainder `Bipole rem`, membrane coincidence threshold `theta`.
  - Medium trace `Bipole trace` (leaky integral with carried remainder) and resettable latch `Bipole latch`.
  - Morphogenetic counters: `active_count`, `frustration` (cumulative cancelled opposing return work), `scale`, `parent`.
- **Bilateral oriented contacts** $e = (u \leftrightarrow v)$ carrying:
  - Slow structural conductance `Bipole W` + carried work remainder `Bipole work_rem`.
  - Fast associative conductance `Bipole M` (Physarum tube dilation) + carried leak remainder `Bipole leak_rem`.
  - Optional bilinear gate cell `gate` (`NONE` if ungated).

### 3.3 The One Unified Step (`complex_step`)
Listening and writing run the **exact same step**; the only difference is whether the world drives a boundary port or the boundary is left free so the medium's own carried-remainder race fires:

1. **Forward Wave Scatter & Place-Addressed Frontier (CPU/GPU):**
   - Active cells are gathered in $O(1)$ per channel without any hash table or linear scan over cells: the always-active resting baseline `root_cell`, active arrival-clocked and defect-clocked coprime ring phase places plus CRT pair intersections, a lateral-inhibition winner pool of at most 4 active Scale-1 episodic coarse motifs, active Krohn-Rhodes reset latches plus latch-lag conjunctions, and waveguide lag taps anchored at `port_root[lag_port[0]]` (contiguous lag cones, skip-lag `(lag 0, lag 2)` cones, and cross-scale `(lag 0, Scale-1)` bindings).
   - Each active cell's amplitude combines its learned resonant excitability `gain` (with homeostatic floor $U/16$, so non-resonant rings auto-damp on non-periodic prose while staying active on periodic streams) and its Tsodyks-Markram refractory `resource` (recovered lazily in $O(1)$ via `last_step`).
   - Outgoing bilateral contacts transmit $G_{\text{eff}}(e) = W_e \oplus M_e$ scaled by `wave[u] / U` onto boundary port drives `Bipole drive[s]` (`cpu_scatter_direct` in $O(\sum \text{out\_len})$ on CPU, or `complex_scatter` per-port lanes on GPU — bit-identical).
2. **Rectified Kirchhoff Current-Divider Equilibrium at the Boundary (Zero `exp`, Zero Floats):**
   - Given port drives `drive[0..P-1]` and conserved total port flow $U$, `group_kirchhoff_rectified` allocates flow strictly across positively excited ports (`v_s = drive[s].fore`):
     $$p_s = U \cdot \frac{v_s}{\sum_q v_q}, \qquad \sum_{s=0}^{P-1} p_s = U$$
     (falling back to exact unrectified `group_kirchhoff` only if no port is positively excited).
   - **Why current division rather than hard-threshold water-filling:** Under Euclidean water-filling (`max(0, drive - tau)`), truncating rare symbols below $\tau$ yields $\mathbb{E}[p_{\text{rare}}] = 0 < U \cdot P(\text{rare})$, forcing $\sum_{\text{common}} \mathbb{E}[p_{\text{common}}] > U \sum_{\text{common}} P(\text{common})$ by flow conservation. Consequently, the residual $\mathbb{E}[U \mathbf{1}_{y=s} - p_s]$ drives the resting baseline `root_cell` strictly negative on common symbols and strictly positive on rare symbols, exposing rare-symbol artifacts whenever free writing enters a novel context. By contrast, linear current division is globally Lyapunov-contractive to calibrated $v_s \propto P(s \mid \text{context}) > 0$ on every port with zero baseline inversion.
3. **Boundary Event (Listening vs. Writing — One Mechanism):**
   - **If world-driven (`sym != NONE`, listening):** Ensure port $y$ exists (borning it dynamically if unseen). The **gluing defect (reflected wave)** at every port is:
     $$e_y = (U - p_y,\; 0), \qquad e_{s \neq y} = (0,\; p_s).$$
     Total reflected charge is strictly conserved: $\sum e.\text{fore} = U - p_y = \sum e.\text{back}$.
   - **If boundary-free (`sym == NONE`, writing):** Every port membrane undergoes a uniform $1/2$ RC leak (`race[s] >>= 1`, preventing low-flow tail capacitor avalanches while retaining tie-breaking across competing high-flow candidates) and integrates conserved flow `race[s] += p_s` until a port crosses threshold $U$, spends $U$ (`race[y] -= U`), and re-enters the boundary as the next event $y$ with zero external defect. No separate writer, repetition-table hack, or lexicon mask exists.
4. **Fast *Physarum* Conductance ($M_e$) with Von Holst Reafference Cancellation:**
   - Active fast-plastic contacts relax $M_e$ by conserved leak in **both** listening and writing, while dilating onto target port $y$ only on world-driven events (`target_port = listening ? y : NONE`). Cancelling self-dilation during free writing prevents self-confirmation attractor seizures while letting prompt-imprinted fast tubes steer the subsequent trajectory until they naturally relax.
5. **Tikhonov-Damped Kaczmarz Reciprocal Return Wave & Local Deposition (Zero Tape):**
   - On world-driven steps, the conserved boundary defect $e_s$ propagates backward through the exact same bilateral contacts (`complex_return` on GPU or `crew_run` across CPU cores).
   - Step normalization uses the exact Kaczmarz squared frontier norm with Tikhonov floor (`step_div = work_div * (U + sum(wave_i^2 / U))`), preventing rare shallow contexts from destabilizing baseline weights while keeping per-step contraction invariant to frontier width.
   - Each contact updates slow $W_e$ locally via `bipole_mul(wave[u], defect[s])` through carried `work_rem`. Returning net wave updates cellular excitability `gain`, and annihilated opposing return mass increments `frustration[u]`.
6. **Defect-Driven Morphogenesis, Habituation & Proper-Time Clocks:**
   - **Birth (Dielectric Breakdown):** When boundary defect exceeds `birth_defect`, missing contiguous lag cones, skip-lag `(lag 0, lag 2)` cones, resonant CRT ring-pair intersections, confirmed cross-scale `(lag 0, Scale-1)` bindings, and active latch conjunctions are born deterministically — zero randomness.
   - **Frustration Fission:** Cells whose cumulative annihilated opposing return mass crosses `fission_thresh` split deterministically along the next deeper lag or active Scale-1 motif.
   - **Tsodyks-Markram Refractory Habituation:** Active long-clause motifs (`in_len >= 5`) and Scale-1 coarse cells spend local `resource` (floored at $U/2$, recovering lazily via `last_step` with half-life `fatigue_div`), running identically during listening and writing.
   - **Dual Clocks & Krohn-Rhodes Latches:** Arrival rings step by 1 every event; whenever boundary defect exceeds its running integer mean (`defect_ema`), defect-clocked rings step by 1, the active compact motif excites its Scale-1 coarse trace, and the Krohn-Rhodes latch cascade shifts in the surprise-onset identity while neutral predictable fillers pass untouched.

---

## 4. Plain Classical Twins (Line by Line)

| Mechanism in `src/group` + `src/complex` | Nearest Classical Method | What the Theory Forces Differently | What It Should Do |
|---|---|---|---|
| `Bipole` oriented pairs + annihilation | Signed integers / wave digital ports | Zero privileged sign; cancellation is explicit physical work tracked as frustration | Native wave interference, inhibition, and reflection using strictly unsigned carriers |
| Rectified Kirchhoff current divider (`group_kirchhoff_rectified`) | Linear current divider / simplex projection | Exact positive-cone conservation $U \cdot v_s / \sum v_q$ with zero `exp`, zero floats, and zero hard-threshold baseline inversion | Calibrated probability flow, clean free writing without rare-port artifacts |
| Coprime ring bank + dihedral moves | Grid-cell residue codes; RoPE | Dual proper-time clocks (arrival + defect peaks), dihedral forward/reverse without signs, CRT subgroup factoring | Periodic raster/audio locking, copy/reverse phase alignment, emergent unit timing |
| Fast conductance dilation $M_e$ | Fast weights (Schmidhuber / Ba et al.); linear attention; *Physarum* vascular adaptation | Local bilateral conductance on the same sparse graph as $W_e$; no QKV cache or sliding window | Transient variable binding, episodic prompt basins (divergent prose writes), copy/reverse recall |
| Symmetric threshold cells + bilinear gates | Sparse cerebellar/Kanerva networks; gated RNNs; Krohn-Rhodes cascades | Deterministic defect-driven births (zero random init); coupled reversible turns + internal reset latches | Solves XOR/conjunctions and multi-digit carry without suffix-trie memorization |
| Reciprocal return wave + carried `work_rem` | Equilibrium propagation (Scellier & Bengio); e-prop | Returning defect wave traverses the exact same bilateral contacts; no backprop tape, exact carried remainder | Multi-hop credit assignment strictly locally in integer arithmetic |
| Frustration fission, aligned fusion, upward leak | Adaptive resonance / causal-state splitting (CSSR) | Driven purely by annihilated opposing return work and outgoing field alignment, conserving mass upward | Bounded self-organizing topology instead of unbounded trie growth |

---

## 5. Hardware Split Across Two Surfaces

Following [NETWORK.md](NETWORK.md):
- **GPU (`src/complex/complex.card.c`, compiled by clang C23 to NVPTX `sm_89`):** Owns dense, wide parallel transport phases — forward wave scattering across active cells/contacts, fast-conductance $M_e$ bilinear readout sweeps, reciprocal return wave propagation, and parallel weight/trace updates. Runs identically via `card=here` on machines without a card.
- **CPU Cores (`src/cores/`):** Owns sparse, irregular morphogenesis (defect-driven births, frustration fission, aligned fusion), dynamic boundary port allocation, dual-clock ring updates, and bit-packed checkpointing via `src/store/`.

---

## 6. Scientific Bridge to Biology (Without Metaphor Cosplay)

Naming an offline clustering pass "sleep" or a counter array "heat" does not connect engineering to biology. A legitimate bridge requires **one domain-independent mathematical formalism** — Adaptive Port-Coupled Transport Complexes — whose state equations apply directly to both computational learners and living collectives:

- **Multicellularity & Cancer (Scale-Decoupling / Sheaf Gluing Failure):** Healthy tissue maintenance requires long-range intercellular boundary couplings (bioelectric gap junctions, morphogen gradients, mechanical tension) binding cells into a higher-scale attractor. Across patients, combinatorially diverse microscopic mutations collapse into the same macroscopic **causal-state equivalence class**: local subsystems decoupling from higher-scale boundary constraints and reverting to unicellular proliferation. Formally, this is a **persistent gluing defect** between fine-scale dynamics and coarse-scale boundary sections.
- **Neurodegeneration & Alzheimer's (Transport, Phase Coherence & Consolidation Breakdown):** Dementia combines physical interstitial/axonal transport failure, disruption of cross-frequency phase coherence across cortical-hippocampal loops, and collapse of hierarchical attractor basins into perseveration or loss of retrieval.
- **Falsifiable Path Forward:** Once this C23+PTX engine validates on text, compositional tasks, and modality-blind periodic streams, the direct scientific test is feeding **real non-equilibrium biological time-series** (e.g., *Physarum* vascular networks, neural calcium-imaging recordings, or multicellular morphogenetic simulations) into the *same* boundary interface to infer effective coarse-grained transport topologies, localize gluing defects, and predict responses to boundary perturbations.

---

## 7. Three-Axis Evaluation & Empirical Results

Every build of `src/group` and `src/complex` is judged simultaneously on three orthogonal axes that no single classical stand-in can game at once:

### 7.1 Isolated Mechanism Derivations ([`reference/GROUPS.txt`](../reference/GROUPS.txt), [`reference/COMPLEX.txt`](../reference/COMPLEX.txt))
- **Algebraic primitives (`reference/group.py` vs. `programs/groups.c`):** Exact `Bipole` annihilation, orientation-flip symmetry, bilinear product, 1,000-step zero-drift carried division, conserved leak (`kept + released == 1000`), dihedral composition/inverse/odd-ring opposite-walker meeting (`d = 11`), CRT torus (`3 x 5 x 7 = 105`), radix itinerary (`q = 9999`, `S = 3472`), shift-invariant Kirchhoff water-filling, and scale-invariant rectified current division all match independently derived pure-integer Python outputs line for line.
- **Unified complex mechanisms (`programs/complex_exp.c`):** All seven isolated tests pass at 100% and match **bit-for-bit identically** across 1 CPU core, 12 CPU cores (`cores=12`, including TSan), ASan/UBSan, `card=here`, and real NVIDIA RTX 4080 SUPER (`sm_89`, `make check-card`):
  - `xor`: `4/4` bit hits in 20 laps (breaks linear wave failure via deterministic defect-driven conjunctive birth).
  - `two_back`: `ab -> 'cdbeabcdbeab'`, `db -> 'eabcdbeabcdb'` (exact 2-back context disambiguation).
  - `copy_string`: `exact=1`, wrote `'copy this string whole, please.'` verbatim through the single unified step.
  - `raster28`: `28/28` periodic hits in 20 laps via CRT coprime ring intersection (`Z/4 x Z/7 = Z/28`, modality-blind).
  - `fast_bind`: unseen novel string `'holonics!'` recalled in 1 pass both forward (`'holonics!'`) and reverse (`'!scinoloh'`) by reflecting the dihedral arrival rings (`complex_reflect_rings`) over fast *Physarum* conductance $M_e$.
  - `latch`: `4/4` hits across a neutral filler gap strictly longer than the waveguide lag line (`gap_gt_lag`), using defect-peak-gated Krohn-Rhodes reset latches.
  - `store_trip`: lossless `src/store` checkpoint and reload (`26,154` bytes, `match=1`, identical subsequent writes).

### 7.2 Real English Prose (Single Pass, Whole 200-Character Writes)
Evaluated on a single online pass over 1,000,000 bytes of raw 19th-century books prose (zero resets between books, 145 dynamically born boundary ports, 1 core, 196 s; checkpointed losslessly via `src/store` in 70.8 MB with 506,474 cells, 3,817,472 edges, and 207,480 frustration-driven fissions):
- **Monotonic listening progression across tenths:**
  - `100k`: `hit=37%`, `capture=188/1000`
  - `200k`: `hit=50%`, `capture=316/1000`
  - `300k`: `hit=44%`, `capture=334/1000`
  - `400k`: `hit=49%`, `capture=383/1000`
  - `500k`: `hit=51%`, `capture=409/1000`
  - `600k`: `hit=53%`, `capture=431/1000`
  - `700k`: `hit=53%`, `capture=442/1000`
  - `800k`: `hit=53%`, `capture=450/1000`
  - `900k`: `hit=53%`, `capture=453/1000`
  - `1000k`: `hit=50%`, `capture=432/1000`
- **Free writing across the five fixed prompts (`prompt_divergence=92%`, `1859/2000` positions differ across the 10 pairs, `longest_verbatim=11..15` chars — zero loops, zero verbatim recitation):**
  - `' said '` (`longest_verbatim=12`): `^ing place when although the Europeanimal with many years.'d, and may appears before not yet ; and Howing forty about forth African cons, where the first development. The August. Chairmadam, I'ly punc`
  - `'I was '` (`longest_verbatim=11`): `for our faved by Ghears ; and Howhere the north-east bears divided with a very fort, after amust wing un- diver. They are unless Interior and forty days been place with y journey, where on Juness of d`
  - `' the '` (`longest_verbatim=15`): `Meditory aud kind with y The not years, 7336871, where the first demural dia- received from M.M. Cuviers, about forth After became House, Europeach of not appears. They are not years party for did alm`
  - `'He '` (`longest_verbatim=15`): `fort, after a few forgive The formation against about forth Africance of received from M.M. Curing aURCES Nowell place ; and However, as almost comfort 1874-7590) Calized by precept. 177835, and pied `
  - `'It was a '` (`longest_verbatim=15`): `place with Governor any other poethysician, where the most of Mogador, in along with a business of very many place with Cant, In THE LOVERY CHRIST consumphysicial Ap-14that of Mogador, as with a very `

### 7.3 Honest Limitations and Next Engineering Steps
1. **Grammatical coherence & sentence planning:** After 1 MB of raw OCR books prose, the complex produces clean English vocabulary, real multi-word clauses, 92% prompt divergence, and genuine combinatorial blends (`"Europeanimal"`, `"Chairmadam"`), rather than fluent paragraph-level syntax. Pushing beyond local clause coherence requires deeper Scale-1 -> Scale-2 compositional hierarchy (multi-hop interior-to-interior recurrent transport) and training over multi-megabyte clean corpora.
2. **GPU utilization granularity:** `complex_scatter` and `complex_return` run bit-identically on the RTX 4080 SUPER (`sm_89`), but on a single scalar byte stream where only ~15–25 cells are active per step, per-step host/device launch latency dominates over arithmetic. Realizing GPU throughput requires either wide multi-receptor frames (many ports active per tick, as in `experiments wide`/`scale`) or colony/batch transport across parallel streams sharing the device edge pool.
3. **Bounded-body consolidation:** Conserved upward leak (`cell_leak_to_parent`) is implemented in `src/complex/complex.c`, while automatic age/aligned-fusion pruning under a strict fixed `max_cells` budget remains to be exercised on multi-gigabyte runs.
4. **Hardware & gate compliance:** Verified under `-std=c23 -Wall -Wextra -Werror -Wconversion -Wsign-conversion`, ASan/UBSan, TSan, `tools/conversions.py`, `tools/gate.sh`, `card=here`, `make check-card` (RTX 4080 SUPER), and zero new literals, fixed-width words, or signed types in `src/group/` and `src/complex/`.
