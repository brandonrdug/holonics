# Holonics in Lean

[definition] This project develops Holonics as a reusable mathematics of situated objects,
interaction, transport and receiver-relative description. Lean holds the mathematics; the C library
in `src/` is what runs (the Rust engines the older modules name are whole at `8d019d50`). Begin with the framework, then follow a physical, computational or target-specific
realization. The [framework guide](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/FORMAL_FRAMEWORK.md) explains the connections, and the
[elementary objects](../docs/ELEMENTARY_OBJECTS.md) own the vocabulary.

[definition] The Lake package is `holonics`, with two libraries. `Holonics` (sources under
`Holonics/`, the default target) is the foundation: the transitive import closure of
`Holonics.Framework`. `HolonicsResearch` (sources under `HolonicsResearch/`) is every other module;
it imports `Holonics`, and nothing in `Holonics` imports it. Both use the same subject
subdirectories (`Foundation/`, `Geometry/`, `Physics/`, `Fluid/`, `Hodge/`, …), so a subject can
span the two libraries. Declarations live under the namespace `Holonics`, and a module's namespace
is `Holonics.<Subject>.<Name>`. Owners of the navigator (the fractal navigator of the elementary
objects) carry its name (`Holon/Navigator`, `Foundation/NavigatorInference`,
`Transport/NavigatorTraceFaces`, …); "generator" stays where it means a group or word-monoid
generator (the `Generator` letters of transport words), the Lie generator `ξ` or a generating
function.

## Import by mathematical subject

```lean
import Holonics.Framework
```

[definition] Narrower entry points expose the same owners without importing the research umbrella.
They add no axioms or alternative definitions.

| Import under `Holonics.Framework` | Read it for |
|---|---|
| `HolonObject` | The Holon as one object: `Holon/{Port,Dirac,Complex,Element,Navigator,Restriction,Law,Conformance,Deposition,Reaction,Cayley}` |
| `Objects` | The elementary objects' proved joins: `Objects/{Pairing,Deposition,Ratio,Parametron,RelativeCompleteness,…}` |
| `Core` | Occurrences, holons, addressed interaction, receiver fibres, standing and release, natural charts and ordered transport |
| `Geometry` | Orientation, constraints, lattices, screws, phase carry, pair resonance, recursive scale and curvature |
| `Dynamics` | Local clocks, world tubes, the helical pair interaction, serial screw chains, cell holonomy, source moments and changing constitution |
| `Information` | Normalization, complete receiver families, navigator inference, entropy/action and future-exact compression |
| `Physics` | Coupled incidence, phase carriers, membranes, quantum/crystal evolution and spacetime receivers |
| `Computation` | Execution, recurrent ecologies, classical learning charts and morphology continuation |

[definition] These are overlapping mathematical subjects, not layers of a machine. A molecular
conformation, an electrical circuit and an HNN can use the same coupled incidence algebra while
keeping different constitutive laws and physical evidence.

## The elementary spine

[definition] The spine lives in `Holonics/`; paths below are relative to it.
`Foundation/Holon.lean` starts with an occurrence population, oriented source and target ports,
and a receiver. `Holon.Interaction` is an actual pullback join. Serial composition
keeps both occurrences and their joining equality; its Preimage Fibre keeps compatible causes.
`BoundaryHolon` adds an explicit boundary law; `CausalNaturalHolon` transports the whole diagram
through admitted parameter changes. The port Holon `H=(K,∂_A; Π; 𝒟; 𝓔; G; π)` is
`Framework.HolonObject`.

[definition] `Foundation/TransportWord.lean` keeps ordered transport words;
`Foundation/ReceiverHistoryCompression.lean` extends receiver factorization through every admitted
finite word; `Foundation/CompleteReceiverHistory.lean` adds completeness, identifying quotient
equality with equality of all declared receiver/history faces and returning a separating history
when quotients differ (its declarations keep the `Holonics.Foundation.ReceiverHistory`
namespace). Commutation can make an endpoint insensitive to order without erasing the carrying
occurrences. Neither a number nor a theorem's printed name is a Holon's identity.

[definition] `Transport/AddressedLinearizedPassage.lean` owns the linearized differential on an
addressed passage, its pullback-joined two-step composition, reverse-order adjoint, receiver
radical and complete preimage fibres; `Transport/SituatedReturnedDifference.lean` keeps the
dependent connection-square return. `Transport/ChangingReceiver`, with its mechanical and
nonlinear-fluid instances `Physics/MechanicalReceiver` and `Physics/FluidReceiverClosure`, joins
changing constitutive geometry, receiver scales and retained feedback in one difference calculus
([guide](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/FORMAL_FRAMEWORK.md#changing-constitution-and-changing-grain-are-one-returned-comparison)).
[`Physics/ConstitutiveModulation`](Holonics/Physics/ConstitutiveModulation.lean) connects
changing conformation and internal current to the complete coupled response.

[definition] A module belongs to `Holonics` when a framework owner consumes it. In `Fluid/` that
is the finite Galerkin carrier the fluid receiver instance reads
(`Fluid/NavierStokesFiniteGalerkin`), the torus Fourier and heat charts it is built on, the
material polygon, the curved transport and the Einstein fluid dynamics; the rest of the
Navier–Stokes target chain (the Picard, dyadic, weighted, terminal and official passages) is in
`HolonicsResearch/Fluid`, beside the coordinate Haar/subset receivers and higher-difference
descents it alone consumes.

## Targets and proof scope

[definition] `lake build HolonicsResearch` builds every module under `HolonicsResearch/` (the
library declares the glob `HolonicsResearch.*`). `HolonicsResearch.lean` is the research import
face: `Holonics.Framework` plus every research module, the subject owners the targets (RH, Hodge,
complex Euler/Navier–Stokes, BSD) use among them, so its build reads them beside each other.

[definition] Every `.lean` file is built by a target beside its library's root. A module added
under `Holonics/` is imported by an owner that `Holonics.Framework` reaches (the subject entry
points under `Holonics/Framework/`, or an umbrella such as `Holonics/HNN.lean`), and a module added
under `HolonicsResearch/` is imported by `HolonicsResearch.lean` or by a module it reaches, in the
same change. `python3 tools/lean_census.py` reads this from the text and runs in gate 1. Reason
(November 18): twelve modules under `Holonics/` stood outside the foundation's closure, so no
target built them while five atlas rows were graded `formal-checked` on them, and ten research
modules were built by the glob alone, never beside the rest. The targets are
instances of Holonic Compression and landmark discovery
([the line](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/THE_MACHINE.md#the-line-the-rebuild-serves)), not a separate category,
so their Lean is filed by subject:

| Directory | Subject |
|---|---|
| `Zeta/` | ξ and ζ, zeros, Foster tanks, de Bruijn–Newman heat flow, Weil explicit formula, the critical line |
| `Hodge/` | finite Hodge decomposition, cycles and cohomology, barycentric and stellar subdivision, the Hodge index |
| `Fluid/` | Navier–Stokes and complex Euler: vorticity, enstrophy, Fourier/Duhamel charts, dyadic Hodge bands, helicity |
| `EllipticCurve/` | Birch–Swinnerton-Dyer: descent, congruent numbers, Selmer, Tunnell, Brandt, Jacobi/theta, heights |
| `Gauge/` | Yang–Mills energy, flow and gap, gauge covariance, lattice gauge nets |
| `Coupling/` | the receiver forms the targets share: positivity is realization, the chain and its remainders, the Hilbert transport chain, the target statements |
| `Geometry/`, `Physics/`, `Foundation/`, `Transport/`, `Computation/`, `Mathematics/`, `Landmarks/`, `Holon/` | the existing subjects; winding (Farey, LocalFactor, TraceSequence, ledgers), the Swing, Poincaré/Ricci, P versus NP, primes |

Author and conjecture names stay as source attribution and statement coordinates. The retired August 28
[catalogue](https://github.com/brandonrdug/holonics/blob/2d34b819/lean/TARGETS_FORMAL_CATALOG.md) is historical scope
testimony; order and position
belong to [THE_REBUILD](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/plans/THE_REBUILD.md) and [CONSTRUCTION_STATE](https://github.com/brandonrdug/holonics/blob/fd10fe83/CONSTRUCTION_STATE.md).

[definition] Lean's mathematical `ℝ` and `ℂ`, classical mathematics and Mathlib are admitted
mathematical charts, not device floats. Physical interpretation still needs units, constitutive
laws, boundaries and calibrated receivers. Kernel acceptance proves the stated theorem under its
assumptions; it supplies neither a molecular experiment nor a trained Athena. Lean is exterior
verification and never enters the HNN.

## Verify

```sh
# From the repository root: the foundation library (the pinned Lake default).
bash tools/lean_check.sh

# A subject or one changed owner.
bash tools/lean_check.sh Holonics.Framework.Geometry
bash tools/lean_check.sh Holonics.Physics.ConstitutiveModulation

# Every research module, when a change reaches that scope.
bash tools/lean_check.sh HolonicsResearch
```

[definition] `tools/lean_check.sh` is the only entry point. It builds from source with this
project's [toolchain](lean-toolchain) and [dependency manifest](lake-manifest.json), never updates
versions, and fails on any declaration elaborated with `sorry`. `.lake/` caches are kept. Mathlib
and Cslib are pinned to v4.33.0; Physlib is pinned by revision in [lakefile.toml](lakefile.toml).
