# The network as a library

The machine is one C library with a half that runs on the card. [The concept page](THE_LAW.md) states the medium and its plain
twins; this page states how the library is cut into modules and what each owns. The machines that came before it are whole at
their commits: the Rust engines at [`8d019d50`](https://github.com/brandonrdug/holonics/tree/8d019d50/crates), and the ring step
(`src/step`, its store and its experiments) with the Witten-Bell machine (`programs/machine.c`) at
[`afa50c33`](https://github.com/brandonrdug/holonics/tree/afa50c33).

## The modules

Each module is a directory of `src/` holding one header and its C; a module's kernels sit beside its C. Programs in `programs/` are
not part of the library: each runs the library and prints lines that a file holds. `reference/` holds the slow, obvious arithmetic
that derives those lines first.

| Module | It owns | Its mathematics | Used by |
|---|---|---|---|
| `number` | A value as a class on a graph of places: its width, widened by need; closing edges (a path Z/2^n, a ring Z/(2^n - 1), a twisted ring Z/(2^n + 1), coprime rings), each reduction returning its winding; release with its remainder; a refusal for a value that does not fit; pools grown to the next Fibonacci number. | Positional and mixed radix (Knuth, vol. 2) | everything |
| `planes` | Values held bit-sliced: plane k holds place k of 64 values on the processor, 32 on a warp. Add, compare and release run on every lane at once. | Carry as a boundary step, a + b = (a XOR b) + 2(a AND b) (Kogge and Stone; Brent and Kung) | `programs/numbers.c` |
| `card` | The card's half: the driver opened at run time, memory, copies that wait or do not, launches, and the stand-in that runs each kernel's C on the processor (`card=here`), so the card's lines are checked on any machine. | | `simplex` |
| `cores` | A crew of threads, one pinned to each physical core, that runs a phase's parts at once, each part owning what it touches. | Bulk-synchronous phases (Valiant) | nothing yet |
| `simplex` | The medium: the complex of contexts, its counts of counts, the wave, division and fusion, the dealer at the mouths, and the face sweep on the card. | Interpolated Kneser-Ney over a data-grown context set; ALERGIA's fold for fusion; sigma-delta at the mouths | `programs/simplex.c`, `wave` |
| `wave` | Unified multi-scale wave-digital simplicial medium ([WAVE_MEDIUM](WAVE_MEDIUM.md), [UNIFICATION_AND_SCALE](UNIFICATION_AND_SCALE.md)): opposing-flux `WavePair`, self-discovered manifold turning points, shared interior resonant cavity (`WaveCavity`) with $O(D)$ incremental card row sync & intrusive transition lists, generation-stamped sparse time-reversal port cavity (`WavePortCavity`, unbounded coincidence depth), data-derived Schur-Levinson Kelly-Lochbaum tube, differentiated zero-DC glottal `Turning` excitation, coprime prime turbulence, and 2D Huygens-TLM + 2:1 parametron lock. | Wave-digital scattering (Kelly-Lochbaum, TLM), acoustic time-reversal focusing, passive bistable parametrons, renormalization $\pi$ | `programs/wave.c`, `holon` |
| `holon` | Executable Cayley wave-scattering `Holon` and flat CSR `Holarchy` ([HOLARCHY_ARCHITECTURE](HOLARCHY_ARCHITECTURE.md), [UNIFICATION_AND_SCALE](UNIFICATION_AND_SCALE.md)): four typed port slices `(σ, ρ, π, α)`, parallel Kirchhoff junction scattering & zero-imbalance port exchange (`holon.card.c`), exact Pythagorean Cayley torsion, rod & cone/metamer receptors, unsupervised neck/torsion-pair/carry-borrow relational logic (`HolonLogic`), live scoped wormhole binding & torsion gate (`HolonScope`), 2-level speech Holarchy (`HolonSpeech2`), and 3-Holon proper-time Audio↔Text Holarchy (`HolonCrossModal`). | Port-Hamiltonian Dirac structures & Cayley transform, discrete Cosserat torsion, Krohn-Rhodes resets, dihedral reflection, cumulative-energy proper-time coupling | `programs/holon.c`, `tower` |
| `tower` | Unified multi-scale renormalization tower ([RENORMALIZATION_TOWER](RENORMALIZATION_TOWER.md)): 3-scale `SeqTower` (bytes ↔ dynamic prefix-trie word units ↔ slow topic resonance with inline `HolonLogic` arithmetic & `HolonScope` torsion), spatial `VisionField` & `EdgeField` (4-orientation opposing-flux edge sweep on the card, 16-point structural junction topology, T-junction border-ownership monocular occlusion depth, binocular stereo disparity sweep on the card, compositional edge-part discovery, shift/occlusion-tolerant `PartConstellation` matching), and `CrossBridge` (proper-time audio↔text coupling with exact integer causal monotonic DP warping and learned per-context dwell). | Multi-scale renormalization $(\pi_s, \iota_{s+1})$, opposing-flux gradient topology, border-ownership precedence DAGs, monotonic dynamic programming | `programs/tower.c` |

## The two media

The processor and the card are both parts of her: a few cores with deep caches, and thousands of lanes in warps of 32. The library
is C23 and clang builds both halves: a module's `<module>.card.c` becomes PTX that the driver loads at run time.

Today the medium's step is sparse: about twenty active vertices a symbol, a few thousand operations, 3.6 microseconds a symbol on
one core. Its one kernel, the face sweep (a lane a face, firing where both legs are active), checks that the card computes what the
processor does, and it is slower than the processor at this size, because it crosses the port every hop. The card's proper part is
the dense work that grows with the whole complex, not with one symbol: the fusion sweep over every pair of vertices that share a key,
and many passages heard or written at once. Neither is on the card yet.

## What the Rust taught

Seven maps read the five crates on December 7, each claim at a line of `8d019d50`. What carried over: one number owner for both
media, sums whose results never hang on their order, refusals OR'd into a status word, and a port that does not make the card wait
on a readback. What did not: random draws and seeds, hashes that place an address, signed differences and sign gates, and silent
narrowing from 128 to 64 bits. The gate's `bounds` step reads the library for floats and draws.
