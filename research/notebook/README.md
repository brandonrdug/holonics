# Holonics symbolic mathematics notebook

This is a symbolic mathematical research surface. Its derivations and Lean checks establish
their stated mathematical scope. Reusable results connect to the [research routes](../records/README.md)
and their formal/library owners; current construction order remains in the roadmap.

The notebook assumes familiarity with ordinary linear-algebra computation. It does not use
arbitrary numerical substitutions as a default route to understanding. Its primary object is a
family of coupled symbolic relations and the geometry of the fibers, strata, transports, and
obstructions those relations define.

The first unit is **The geometry inside a characteristic receiver**. It studies the symbolic map

```text
Mat₂(K) → A²,      M ↦ (tr(M), det(M))
```

by unfolding named operations into the entries `a,b,c,d`, changing coordinates, locating the
discriminant strata, describing whole receiver fibers, and deriving the infinitesimal directions
caused by conjugation.

It is deliberately adjacent to R33 without stating the closed commutator trace law under active
source separation.

## Surfaces

- `book/main.typ` renders the open symbolic workbench.
- `book/solutions.typ` renders the derivation companion.
- `book/figures/` contains native vector construction diagrams tied to the symbolic relations.
- `lean/U001Trace.lean` checks the same relations as general polynomial identities.
- `attempts/sheet.typ` renders a blank symbolic algebra canvas for handwriting.
- `ledger/questions.typ` records unresolved relations without forcing them into exercise answers.

Three further directories are measurement surfaces, not part of this unit:
- `hnn_design/`: the HNN's measurement harnesses; [its README](hnn_design/README.md) is their
  route (index, commands, records, receipts).
- `motion/`: the exact symbolic checks of the
  [motion record](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/records/2026-09-28_THE_SWING_IS_A_MOVE_ABOUT_A_GRIP_A_GRIP_TURNS_A_PUSH_BOOSTS_AND_A_FREE_BODY_FALLS.md).
- `arithmetic/`: the exact checks (standard library) of the
  [arithmetic contract](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/records/2026-09-29_THE_ARITHMETIC_CONTRACT_A_NUMERAL_IS_A_FACE_OF_A_COUNTING_NAVIGATOR_AND_ITS_PRODUCER_IS_A_KEY.md),
  `python3 research/notebook/arithmetic/contract_checks.py`.

## Build and check

From the repository root:

```sh
bash research/notebook/check.sh
```

This produces:

- `research/notebook/build/notebook.pdf`, the open workbench;
- `research/notebook/build/notebook-solutions.pdf`, the derivation companion;
- `research/notebook/build/notebook.png`, a first-page preview; and
- `research/notebook/build/attempt-sheet.pdf`, a reusable symbolic algebra canvas.

The command also checks `research/notebook/lean/U001Trace.lean` through the repository's pinned
`lean` Lean/Mathlib environment without modifying that package.

## Figure grammar

The diagrams are not screenshots or decorative surfaces. Each one distinguishes:

- the source chart or reference incidence;
- the coordinate or algorithmic transport;
- the resulting receiver fiber or stratum;
- auxiliary and tangent directions; and
- what the visible construction forgets.

The current sources are `characteristic-map.svg`, `quadric-fibers.svg`, and
`fiber-transport.svg`. They can be edited independently of the prose while remaining vector-native
inside the Typst render.

## Suggested motion through a unit

This is not a required sequence. It records the mathematical motion the artifact was built to
support:

1. Expand every named receiver into its coupled variables.
2. Search for a change of coordinates that exposes the relation's geometry.
3. Hold a receiver fixed and describe the whole source fiber.
4. Vary one coupling symbolically and solve for the locus where the qualitative case changes.
5. Find transformations tangent to or acting inside the fiber.
6. Ask which parts are intrinsic and which depend on the chosen chart.
7. Use Lean to check a general identity, not a list of evaluated instances.
8. Change the formal statement or coordinate map and observe which proof obligation changes.

Handwritten pages may be stored as `attempts/U001/U001-A01.pdf`. Only the object, coordinate map,
derived relation, and unresolved question need to be transferred into the searchable Typst record.
