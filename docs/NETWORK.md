# The network: each mechanism once

One block a mechanism: the names it has gone by here, the strongest statement Lean checks about it, its physics, its nearest
counterpart in tissue, what each machine in `crates/` does under its name, and what a builder still lacks. Read December 6, 2026 from the
Lean and the code. `F/` is `lean/Holonics`, `R/` is `lean/HolonicsResearch`. A new idea changes a line here or nothing.

**How deep the Lean is.** Of 177 theorems sampled as the strongest on these mechanisms, 44 close by `rfl`, `simp` or `ring`, 108 are a
few lines of standard algebra, and 25 carry an argument of their own. Nearly all restate a classical fact on the theory's objects, over
ℝ, ℂ or an abstract field. Four things the theory asks for have no checked statement at all: one step that is listening, writing and
learning; sparse binding; a deposit that is nonzero only where a path crossed; an attention on counts. The tissue lines are the nearest
known mechanism, an analogy unless a line says exact.

## Rings and number

**1. A ring: a counter on a finite interval that closes.** Names: ring, parametron, clock, epoch, cycle, residue phase.
- Checked: a ring of `d` states reads its phase as the residue and its completed turns as `(r + N)/d` (`F/Objects/Parametron.lean:371`,
  algebra, ℕ). The LC and Floquet statements are over ℝ and ℂ with assumed certificates.
- Physics: store and flow exchanging at `ω = 1/√(LC)`; a parametric oscillator past its bifurcation.
- Tissue: the ring of head-direction cells, which holds one phase (Seelig and Jayaraman 2015); central pattern generators.
- Machines: older, positions turned on periods `2^k` and `3^k`, with nothing stored on a ring. Recomposition, a byte's residues by 5, 7
  and 9, and delay rings that count repeats.
- Lacking: what a ring stores, its pump, and many rings coupled.

**2. An address on coprime rings.** Names: symbol word, located key, residue frame, coprime torus.
- Checked: coprime rings stepped one place a tick are one ring of `m·n` places (`F/Geometry/PairResonance.lean:79`); a function on
  `ZMod(∏ m_j)` is uniquely a sum of terms that each read a subset of the rings (`R/Compression/SymbolWord.lean:420`, over a field).
  Both are the Chinese remainder theorem.
- Physics: commensurate motion on a torus.
- Tissue: the grid-cell code, place held as phases on modules of different period and read as a residue number system (Fiete, Burak
  and Brookings 2008).
- Machines: older, the address is a position, never a symbol. Recomposition, residues of one byte only.
- Lacking: which subsets a state uses, and any update.

**3. Two rings locking.** Names: lock, resonance, horizon, joint clock.
- Checked: integer rates `u`, `v` lock at `p/q` exactly on the multiples of the reduced pair, and the least return is `q`
  (`R/Geometry/LockAddress.lean:362`, substantive, ℤ); a rate pair closes its joint cycle iff `q` divides the count, and an irrational
  rate never closes (`F/Aeon/Clock/Lock.lean:190`).
- Physics: mode locking, Arnold tongues, the Farey tree.
- Tissue: phase locking at `n:m` between rhythms, such as gamma nested in theta (Lisman and Jensen 2013).
- Machines: older, `lock` names the attention score. Recomposition, the `locked ring` is a pointer to the longest repeat. In neither do
  two rings lock.
- Lacking: when a lock forms, how a finite run detects it, how locks interact.

**4. The carry.** Names: carry, winding, odometer, cocycle.
- Checked: the carry is the exact defect of additivity of the winding (`F/Geometry/PhaseCarry.lean:55`); no integer re-reading of a
  digit removes it (`R/Compression/FacesOnCycles.lean:154`, ZMod n); the carry into the top place cannot be read from fewer than all
  places (`R/HNN/Navigators.lean:155`, substantive, ℕ).
- Physics: a winding number; a phase slip.
- Tissue: phase precession, a cell firing earlier in each cycle as its field is crossed (O'Keefe and Recce 1993).
- Machines: older, `carry circles` are gated running sums, and her measured state does not hold the carried digit. Recomposition, absent.
- Lacking: a mixed-radix chain in a network, and the step that passes a carry.

**5. A count with its carried remainder.** Names: precision, lattice word, feedback, grain.
- Checked: a state that is a whole count and a remainder in a half-unit cell, where a tick adds the remainder, rounds and carries the
  new remainder, keeps every running total within half a unit for ever (`F/HNN/LatticeWord.lean:517`, ℚ); an entry with no update keeps
  its value and remainder and releases nothing (`F/HNN/LatticeDeposit.lean:503`).
- Physics: charge in whole quanta; error feedback.
- Tissue: integrate and fire: spikes are the count and the membrane potential under threshold is the remainder.
- Machines: older, an optional `lattice` mode of its optimiser. Recomposition, its counts are counts and its weights are pointed.
- Lacking: the same lattice under listening, writing and learning, and a remainder with no privileged sign.

## Reading

**6. A face.** Names: face, coholon, receipt, release.
- Checked: a face is the potential at the outgoing port less the incoming, a closed path sees only what is not a drop, and a cycle of
  joints is orientable iff its joint signs multiply to +1 (`F/Objects/Pairing.lean:82`, `:205`; discrete Stokes over a commutative ring).
- Physics: the voltage across an element.
- Tissue: none stated.
- Machines: both end in a base-2 softmax over the alphabet and call it the face.
- Lacking: a face as counts, and that faces are all that is stored.

**7. A ratio, divided once.** Names: ratio, softmax, Gibbs posterior, attention weight.
- Checked: the carrier that composes is the pair (total weight, weighted current), with the division done once at the read; a mean of
  means does not compose (`F/Computation/AttentionModeCompression.lean:81`, `:104`, identities over ℝ).
- Physics: the Gibbs distribution and its partition sum.
- Tissue: divisive normalisation among competing cells (Carandini and Heeger 2012).
- Machines: older, `2^score` over the row's exact sum. Recomposition, `(c + 1/8)/(C + m/8)` from counts.
- Lacking: an integer statement; the descent bounds are over ℝ with `exp` and `log`.

**8. Attention.** Names: attention chart, input-conditioned contact, selection by agreement.
- Checked: the normalised score face is the Gibbs posterior of the scores (`AttentionModeCompression.lean:88`, ℝ). No theorem of
  permutation equivariance was found, and none on counts.
- Physics: interference of phases before intensity.
- Tissue: communication through coherence, a group hearing the sender it is locked in phase with (Fries 2005, 2015).
- Machines: older, query, key, value and a softmax, rebuilt for each stretch. Recomposition, none.
- Lacking: nodes that persist, meet and close; everything.

**9. A navigator and its landmark.** Names: navigator, walker, swing, landmark.
- Checked: a navigator is a pair (direction, offset) reading the place `d·q + b`; pairs compose as the infinite dihedral group; two
  opposite walkers on an odd ring meet once a lap (`R/HNN/Navigators.lean:54`, `:77`); a word of half-turns is a translation or a point
  reflection (`F/Geometry/Motion.lean:538`).
- Physics: reflections and translations of a line; a screw motion.
- Tissue: path integration reset at landmarks, on the same ring of cells as mechanism 1 (Seelig and Jayaraman 2015).
- Machines: older, a learned pace a class. Recomposition, a position walker for arithmetic rows.
- Lacking: the walker tied to a ring the machine holds.

**10. A key, and a loop that closes.** Names: key, closure, menu loop, fibre.
- Checked: a loop closes at the true key exactly when the known word fixes the port's image; the keys consistent with the loops seen
  form a fibre that only shrinks as loops are added, up to a gauge orbit (`F/Transport/HelicalPairInteraction.lean:465`,
  `F/Compression/Core/Keys.lean:125`, permutations).
- Physics: the holonomy of a loop; on a `Z_n` grid it equals the curvature enclosed (`R/Gauge/RingGauge.lean:234`).
- Tissue: none stated.
- Machines: older, `key` is the attention key and the key file seeds its pseudo-random stream. Recomposition, hash keys.
- Lacking: how a finite search finds a key, and a closure the run itself produces.

## Writing and keeping

**11. A deposit only where current crossed.** Names: deposition, sparse binding, Joule law.
- Checked: the deposit at an edge reads only that edge's flux and drop, which is how the law is defined; an unreached edge is unchanged
  only under the hypothesis `Γ e 0 0 = 0` (`F/Objects/Deposition.lean:222`, `:253`). Sparse binding has no Lean.
- Physics: Joule heat in the element the current passes.
- Tissue: plasticity only at synapses that were active, and capture only where a synapse was tagged (Frey and Morris 1997).
- Machines: older, every weight moves on every section. Recomposition, counts move only for the contexts met.
- Lacking: that the update is nonzero only on the path taken, and that writing is in the same step.

**12. Leak and upkeep.** Names: halving, fade, forgetting.
- Checked: a leaking store holds arrival `j` at weight `γ^age` (ℝ); once counts halve at 255 the order of deposits matters
  (`R/HNN/StandingParts.lean:135`).
- Physics: RC decay.
- Tissue: synaptic decay and homeostatic scaling (Turrigiano 1998).
- Machines: older, weight decay. Recomposition, halving at 255, at a rate set by hand.
- Lacking: a leak on a finite interval that the theory sets.

**13. Founding.** Names: founding, birth, standing part.
- Checked: a candidate ring founds only when its code surplus exceeds its cost, and costs summing below one bound the chance of a false
  founding at every horizon (`R/HNN/FoundingVille.lean:664`, ℝ, Ville's inequality).
- Physics: none stated.
- Tissue: synapses formed and pruned.
- Machines: older, growth that keeps the function, by a typed command. Recomposition, greedy selection of contexts by bits saved.
- Lacking: the threshold as an inequality on counts.

**14. The least state sufficient for the future.** Names: retention, compression, kernel, receiver, store.
- Checked: the kernel quotient of the map to all future faces is the coarsest lawful retention (`F/Compression/Core/FaceMap.lean:183`,
  any field). It is the minimal realisation of Nerode and Kalman.
- Physics: a sufficient statistic.
- Tissue: consolidation from a fast store to a slow one (McClelland, McNaughton and O'Reilly 1995).
- Machines: neither.
- Lacking: anything finite, and the step that finds the quotient.

## Structure

**15. An interior eliminated.** Names: tower, tube, region, globe, Schur complement.
- Checked: the interior of a balanced network reduces exactly to a map on its boundary (`F/Objects/Membrane.lean:153`,
  `F/Holon/Restriction.lean:158`, any field, interior block invertible).
- Physics: the Dirichlet-to-Neumann map; an effective impedance.
- Tissue: a dendritic tree reduced to its response at the cell body (Rall).
- Machines: older, far places summed by octave, an approximation. Recomposition, a second count model over segments.
- Lacking: the singular case, and any dynamics.

**16. A join that conserves.** Names: contact, holon, holarchy, port.
- Checked: joining parts at shared ports conserves power iff the gains obey `Eᵀ F = 1`, and coupled rates must be whole multiples of
  one joint rate (`F/Holarchy/Join.lean:140`). It is Tellegen's theorem.
- Physics: an ideal transformer.
- Tissue: none stated.
- Machines: older, `contact` is a product with the neighbouring place. Recomposition, `contact` is a hashed context.
- Lacking: a join on counts.

**17. Exact, coexact and dormant.** Names: constitution, harmonic mode, cell holonomy.
- Checked: with positive rational weights a motion splits uniquely into the three parts, and the number of dormant modes depends on the
  incidence alone (`F/Foundation/HodgeReceiver.lean:355`, `:502`, ℚ); friction keeps the harmonic part
  (`R/Physics/Fluid/FrictionKeepsHarmonic.lean:125`).
- Physics: Kirchhoff's laws; the Helmholtz split.
- Tissue: none stated.
- Machines: neither.
- Lacking: weights that are counts, and an update.

**18. The paired strand.** Names: helical code, complement.
- Checked: the second strand is the complement read backward, an anti-homomorphism of words (`F/Transport/HelicalCode.lean:127`).
- Tissue: exact. It is the pairing of the two strands of DNA.
- Machines: neither.

## Mathematics no machine cites

`R/Zeta`, `R/EllipticCurve`, `R/Hodge`, `R/Fluid` and `R/Gauge` are 1,051 files. They hold restatements, classical bounds, bounded
cases and reductions to hypotheses that stay open; none proves its named problem. What a machine of rings and counts could take from
them is small and exact: the residue and carry laws of `R/Mathematics` (`ResidueStacks`, `RadixItinerary`, `ResetCarry`,
`CarryChainEulerian`), holonomy on `Z_n` grids (`R/Gauge/RingGauge.lean`), one contact a tick on a graph
(`R/Physics/Wave/GraphCone.lean`), and exchange that does no work conserving energy (`R/Fluid/NavierStokesTriadConservation.lean`).
