# Research

What left the working tree on December 6 is whole at commit
[`fd10fe83`](https://github.com/brandonrdug/holonics/tree/fd10fe83). The working tree keeps one page of it:
[what the records established, by era](records/SUMMARY.md). Nothing here schedules work or states the theory. The machine to build is [the concept page](../docs/CONCEPTS.md), the mechanisms with
their checked statements are on the [network page](../docs/NETWORK.md), and the state of the work is the [README](../README.md).

| What left the tree | Files | Where it stands |
|---|---|---|
| dated records with their receipts | 13,272 | [`research/records`](https://github.com/brandonrdug/holonics/tree/fd10fe83/research/records) |
| papers: Typst sources, generated scenes and rendered pages | 384 | [`research/papers`](https://github.com/brandonrdug/holonics/tree/fd10fe83/research/papers) |
| the August drawing pages | 119 | [`research/design`](https://github.com/brandonrdug/holonics/tree/fd10fe83/research/design) |
| the symbolic workbook and one-off measurement scripts | 64 | [`research/notebook`](https://github.com/brandonrdug/holonics/tree/fd10fe83/research/notebook) |
| fixtures and run pins | 27 | [`research/fixtures`](https://github.com/brandonrdug/holonics/tree/fd10fe83/research/fixtures), [`research/runs`](https://github.com/brandonrdug/holonics/tree/fd10fe83/research/runs) |
| the canon and sixteen guides, listed below | 60 | [`docs`](https://github.com/brandonrdug/holonics/tree/fd10fe83/docs) |
| rulers and one-off probes | 130 | [`tools`](https://github.com/brandonrdug/holonics/tree/fd10fe83/tools) |

```bash
git show fd10fe83:research/<path>             # one file as it stood
git grep -n '<term>' fd10fe83 -- research docs   # search all of it
git checkout fd10fe83 -- research/papers      # bring a part back into a working tree
```

## The guides

Sixteen guides left on December 6, when [the concept page](../docs/CONCEPTS.md) was written on one page. Three guides remain:
the law, the [network page](../docs/NETWORK.md) of mechanisms with their checked statements, and
[ELEMENTARY_OBJECTS](../docs/ELEMENTARY_OBJECTS.md), the vocabulary of the Lean library. The Rust engines left on December 7
with their guides (THE_ENGINE, THE_LEVEL): `8d019d50`. A Lean docstring or an atlas row that names one of the pages below means the
page at the commit above.

| Guide | What it holds |
|---|---|
| [THE_MACHINE](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/THE_MACHINE.md) | the machine in its geometry and its law, as stated in November |
| [HNN_FORMULA](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/HNN_FORMULA.md) | the formula of October, with the classical networks read as restrictions of it |
| [FORMAL_FRAMEWORK](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/FORMAL_FRAMEWORK.md) | formal statements of objects, interaction and changing geometry, with their Lean owners |
| [HOLON](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/HOLON.md) | the computational Holon and the helical pair interaction |
| [RECEIVER_HOLARCHY](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/RECEIVER_HOLARCHY.md) | the receiver as a Holon: perspective, flux, compression |
| [WINDING_CARRY_AND_PLACEMENT](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/WINDING_CARRY_AND_PLACEMENT.md) | winding, carry, faces and placement under the helical pair |
| [HELICAL_GEOMETRY](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/HELICAL_GEOMETRY.md) | screw generators, paired faces and continuing transport |
| [MASS_ENERGY_AND_CAUSAL_TRANSPORT](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/MASS_ENERGY_AND_CAUSAL_TRANSPORT.md) | mass, energy and causal transport as one construction |
| [HOLONIC_FLUID_CONSTRUCTION](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/HOLONIC_FLUID_CONSTRUCTION.md) | from the half-turn to Euler, stress and diffusion |
| [FLUID_REFLECTION_AND_CONCENTRATED_INTERIORS](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/FLUID_REFLECTION_AND_CONCENTRATED_INTERIORS.md) | lightning leaders, torus friction and collisions as fluid reflection |
| [ANALYTIC_FLUX_AND_RECEIVING_BASINS](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/ANALYTIC_FLUX_AND_RECEIVING_BASINS.md) | analytic flux, evolving sources and receiving basins |
| [CONSTRAINT_MODES_AND_RECEIVER_FACES](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/CONSTRAINT_MODES_AND_RECEIVER_FACES.md) | named constants as constraint modes |
| [THE_MEDIUM](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/THE_MEDIUM.md) | one step and four faces of the modelling library |
| [HOLONIC_NOTATION](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/HOLONIC_NOTATION.md) | the notation |
| [RETRACTIONS](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/RETRACTIONS.md) | the dated index of retracted capabilities |
| [EXTERNAL_RESOURCES](https://github.com/brandonrdug/holonics/blob/fd10fe83/docs/references/EXTERNAL_RESOURCES.md) | the external reading list |
| [the canon](https://github.com/brandonrdug/holonics/tree/fd10fe83/docs/canon) | 44 pages of doctrine and tablets from July to September, each dated |

## The papers

Thirteen rendered papers, copied from the laboratory and written in its vocabulary. Each keeps its own hypotheses; none is the
current statement of a law. `P` owners in the [atlas](../docs/atlas/) name their Typst sources at the commit above.

| Paper | What it argues |
|---|---|
| [Elements of Holonics](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/papers/rendered/elements-of-holonics.pdf) | the elementary layer: occurrence, comparison, boundary, transport, return, scale-turn, curvature |
| [Elementary Holonics: objects, generation and coupled fields](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/papers/rendered/elementary-holon-generation.pdf) | the computational synopsis of the Holon and the model |
| [Synopsis: elementary causality](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/papers/rendered/synopsis-elementary-causality.pdf) | the notation registry and the mathematical spine |
| [Foundations of the Relational Holonic Calculus](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/papers/rendered/soma-holonics-foundations.pdf) | the first mixed volume: foundations, formula, learning, machine |
| [Categorical Holonics](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/papers/rendered/categorical-holonics.pdf) | composition, typed interaction and local observation as a category; a face is assembled over a bounded region |
| [Causal formulation ecologies](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/papers/rendered/causal-formulation-ecologies.pdf) | different formulations of π, e, prime powers and zeta compared as spans |
| [Prime and Archimedean formulation atlas](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/papers/rendered/prime-archimedean-formulation-atlas.pdf) | valuations on a simplex, the product formula, finite and infinite places joined |
| [Receiver-relative arithmetic calculus](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/papers/rendered/receiver-relative-arithmetic-calculus.pdf) | boundary crossings of prime valuations as typed transport |
| [Riemann receiver geometry](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/papers/rendered/riemann-receiver-geometry.pdf) | the Riemann hypothesis line as a geometric argument, stopped at the inequality still owed |
| [Prime number observatory](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/papers/rendered/prime-number-observatory.pdf) | a showcase of the prime-number observations and their open boundaries |
| [Knot causal topology](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/papers/rendered/knot-causal-topology.pdf) | a knot against its diagram, braid and skein class; substitution and compression on them |
| [HNN and information chemistry](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/papers/rendered/hnn-information-chemistry.pdf) | twenty-eight plates: current, curvature, orientation, knots, folds, kinetics |
| [HNN composition atlas](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/papers/rendered/hnn-composition-atlas.pdf) | twenty plates of the architecture as it was drawn then |
