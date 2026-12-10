# Concepts, and the medium built from them

This page tracks Holonics' concepts and states the one machine built from them, the medium in [`src/simplex`](../src/simplex/simplex.h).
Each built part is written as its state and its equation, beside its nearest classical method; the concepts not yet in the machine
are listed after it. The state of the work and its measurements are in the [README](../README.md); the library is laid out in
[the network guide](NETWORK.md).

## The medium

**Complex.** Vertices are contexts: the ground g (the empty context), one port a symbol (the context of one symbol), and the dual
vertex v of each face σ = (u0, u1) → v, which holds u0's context followed by u1's. A vertex's depth is its context's length.

**Active set.** At moment t the port of the symbol y_t is active, and a face fires where u0 was active at t − 1 and u1 is active at
t, its vertex becoming active in turn, until nothing more fires. So A_t is every held context that ends at t, each once. A face's
firing is a coincidence of two waves; nothing else carries the moment forward.

**Counts of counts.** Each vertex v holds counts c_v(w) on its edges to ports, with n_v = Σ_w c_v(w) and T_v the number of w with
c_v(w) > 0. When y arrives it enters the deepest active vertex, c(y) += 1; where that edge is new, one count goes on to the next
shallower active vertex, and so on, stopping at the first vertex that already had the edge. So a deep vertex counts tokens and a
shallow one counts the distinct deeper contexts through which a symbol first came: counts of counts, recursively down to the
ground. Each depth d keeps its frequencies of frequencies, N1(d) and N2(d), the edges holding one count and two.

**The wave.** A pulse W = 2^32 enters the deepest active vertex. Vertex i is a junction: of the W_i that reaches it, it holds
H_i W_i and deals that among its successors as (c(w) − D) / (n − D T), with D = N1(d) / (N1(d) + 2 N2(d)); the rest goes on to the
next shallower active vertex, then to the ground, then evenly to every port. Every split is a floor whose remainder goes on, so the
ports always hold all of W. With H_i = (n − D T) / n this is interpolated Kneser-Ney: p(w) = (c(w) − D)⁺ / n + (D T / n) p'(w).

**Tubes.** H_i is not fixed. Junctions are classed by κ = (the binary places of n, T), and each class keeps two counts, what it
carried and what passed it by. When the world's symbol y comes, its flow f(y) returns along the junctions it came through: junction
i gave a_i of it, and f(y) − Σ_{j<i} a_j reached it, so its class is credited K a_i / f(y) and debited K (f(y) − Σ_{j≤i} a_j) / f(y).
The class then holds H_κ = (carried_κ + h) / (carried_κ + missed_κ + K), where h / K is Kneser-Ney's (n − D T) / n, its first K of
evidence. A tube widens with what it carried of the world and narrows with what it let pass: the step of expectation-maximization
for the weights of a stick-breaking mixture, taken online, the returning wave as the adjoint.

**Division.** Each symbol heard divides one context: the shallowest vertex of A_{t−1} not yet followed by y_t gets the face
(u0, port y_t), and its new vertex takes y_{t+1} as its first count. The complex grows by about one vertex a symbol.

**Mouths.** When nothing clamps the boundary, she writes. A mouth fires on a coincidence, as a face does: its drive is the flow met
by itself, ⌊f(w) / 2^16⌋², and the drives are dealt one symbol a moment by carried remainders, each exit paid the whole when it is
the most owed. Nothing is drawn and nothing is picked by the most; over a passage each symbol is written in proportion to its drive.
Writing does not learn.

**Fusion.** Two vertices are one state where one class describes their futures more cheaply than two: the Pearson statistic of
their 2 × d table, X² = Σ_w (c_u(w) s_v − c_v(w) s_u)² / (s_u s_v (c_u(w) + c_v(w))), is at most (d − 1) log₂(s_u + s_v), and
their extensions by each symbol pass the same test, recursively. Gluing folds the extensions together. It is built and checked on
a small world; it does not run on the stream (README).

**One moment.** Listening: the ports' flow is the guess (a hit where the world's symbol holds the most), the world's symbol's
flow returns to the tubes and its counts along the active vertices, one context divides, and its port fires the faces. Writing: the
same, except that the mouths' deal sets the symbol and nothing returns.

| Part | Nearest classical method | What differs here |
|---|---|---|
| Complex and active set | A context tree / suffix trie walked by its matching contexts (PPM) | Contexts are grown by right extension, faces fire on coincidence, and no order bound exists |
| Counts of counts and the wave | Interpolated Kneser-Ney with one discount an order (Chen and Goodman, 1998); its deterministic minimal-path form is the sequence memoizer's (Wood and others, 2009) | Nothing in the estimate; integers throughout, every split a floor whose remainder goes on |
| Tubes | Interpolation weights fitted by expectation-maximization (deleted interpolation, Jelinek and Mercer, 1980), online and by class of context, as PPMZ's secondary escape estimation (Bloom, 1998) | The credit is the world's symbol's flow returned along its path, in integers |
| Division | LZ78 and PPM context growth | One context a symbol, the shallowest missing, with no order bound |
| Mouths | Sampling at temperature 1/2 | No draw: sigma-delta (Bresenham) dealing of the squared flow |
| Fusion | ALERGIA (Carrasco and Oncina, 1994), CSSR (Shalizi), Myhill–Nerode minimization | The test is a description-length one, in binary places |

## Concepts not yet in the machine

- **Unified multi-scale wave medium, Holarchy & renormalization tower.** Built in [`src/wave`](../src/wave/wave.h) ([WAVE_MEDIUM](WAVE_MEDIUM.md)), [`src/holon`](../src/holon/holon.h) ([HOLARCHY_ARCHITECTURE](HOLARCHY_ARCHITECTURE.md), [UNIFICATION_AND_SCALE](UNIFICATION_AND_SCALE.md)), and [`src/tower`](../src/tower/tower.h) ([RENORMALIZATION_TOWER](RENORMALIZATION_TOWER.md)) alongside [`src/simplex`](../src/simplex/simplex.h): unsigned opposing-flux `WavePair` algebra, automatic scale-free manifold discovery (`wave_lag_resonance_sweep` on the card), one shared interior resonant cavity (`WaveCavity`, incremental $O(D)$ card row sync & `wave_cavity_heat_sweep`), generation-stamped sparse time-reversal port collision (`WavePortCavity`, constant-budget sigma-delta dealing, anti-copying evidence discounting), 3-scale `SeqTower` (bytes ↔ word units ↔ slow topic resonance with inline exact carry-borrow arithmetic & live torsion scope), spatial `VisionField` (`tower_vision_edge_sweep` & `tower_stereo_depth_sweep` on the card, 16-point junction topology, T-junction monocular occlusion depth, compositional parts & shift/occlusion-tolerant `PartConstellation`), flat CSR `Holarchy` port-exchange & Kirchhoff kernels (`holon.card.c`), and `CrossBridge` (exact integer causal monotonic DP proper-time audio↔text alignment with learned per-context dwell). Remaining open: multi-frame optical flow / 3D object persistence across scenes, dynamic hierarchical scale depth beyond 3 levels, and scaling single-speaker speech corpora into the thousands of utterances for intelligible connected synthesis.
- **Faces as shears.** A heard symbol as an integer 2 × 2 matrix of determinant one written in L and R; her passage as a point on
  the Farey line, Euclid's algorithm giving the faces back; charts of that point (the tree, the line, the primes), glued by the
  Chinese remainder theorem. *Twin:* transfer matrices; fractal prediction machines (Tiňo and Dorffner).
- **Cells and membranes.** Farey intervals that divide at the mediant where disagreement lasts and fuse where it does not, and
  exchange across shared ends, J = −L∇μ, so a passage never heard borrows from passages that end alike. *Twin:* context trees grown
  and pruned (Rissanen, VLMC, CSSR); smoothing over a graph Laplacian of contexts.
- **Tubes as units.** A path often crossed thickens into a unit, a morpheme, heard as a symbol by the level above, which lends its
  expectation down; tube conductance per path rather than per class (Tero and others, 2007). *Twin:* hierarchical context models;
  Harris segmentation.
- **Cilia.** Transport up and down the tower as the area a cycle of parts encloses in its shape space (Shapere and Wilczek), so a
  direction is which way a cycle is crossed. *Twin:* coupled oscillators, metachronal waves.
- **Knots.** Round a local cycle of cells the faces multiply to a matrix; a hyperbolic class is a modular knot whose linking number
  with the trefoil (Ghys) is its hand: a memory no local smoothing unties.
- **Interior transport.** Anisotropy, tension and elasticity on the paths between interior vertices, so the wave crosses more than
  the one depth chain; the card's launch timing as part of the medium's dynamics; coarse-graining as renormalization with no cap.
- **Fusion that keeps nesting.** The glue above breaks the chain of nested contexts the wave runs down (README). Pruning a vertex
  into its suffix parent where they agree keeps it.

## The ring step, retired

From December 6 to 9 the machine was a ring step in six lines (land, come, meet, go on, wear, reach), with ten experiments
derived first; it is whole at [`afa50c33`](https://github.com/brandonrdug/holonics/tree/afa50c33) with its page. On the first
megabyte of the books it named the next symbol 46 times in a hundred; its plain twin was a context tree grown a symbol a
recurrence. Beside it stood a Witten-Bell suffix trie (`programs/machine.c`, 4.7 million cells at 1 MB, writes copied 26 to 43
symbols at a time). Both left `main` on December 9 for the medium above.
