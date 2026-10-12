# Dynamics executing encoded dynamics is the native composition of the acoustic step

Refs #146 #63 #62. October 10. A read-only audit of current source and history at main `67ddf98b`; no build.

[definition; read-only audit, October 10, from Brandon's clarification that evolving dynamics can encode or
emulate other dynamics] What exists, read at the owners:
- **The square, proved and consumed.**
  - Lean: `HNN/Encoding` (`encoding_descends_iff`, `injection_square`, `encoding_reduced_recurrence`,
    `continuation_intertwines`), `Physics/ReflectedBoundaryMemory` (the moving form `Ė + E A = U E`) and
    `Foundation/ReceiverHistoryCompression` (every ordered admitted word, with `D E = ρ`).
  - Rust: `Encoding::squares` checks `D E = ρ`, `E T_a = U_a E` and the injection square exactly, and
    `Encoded::through` and `check_step` call it.
  - The acoustic located chain (`PassageChart::located → Encoding::found → Encoded::through →
    check_step`) consumes it, so the field's ring dynamics execute the located helix's transport
    exactly. It is finite and linear, with `B` empty: the within-cell fibre stays outside.
- **Fluid owners, proved, none an emulation.**
  - The finite-Galerkin receiver law, with its chart rate and hidden feedback (`Physics/FluidReceiverClosure`).
  - The complex fluid's energy exchange (`Physics/Fluid/ComplexFluid`).
  - The fluid-to-Möbius navigator relation (`Physics/Fluid/Singularity`; Rust `physics::fluid::singularity`,
    which has no consumer outside its owner).
  - At this October 10 source cut, no Rust fluid time advance. **Superseded October 11:**
    `physics::fluid::medium::FluidMedium::tick` now executes the periodic cubical medium,
    and `tick_with_port` consumes the participating pressure-port Holarchy. The
    [current scheme and scope](2026-10-11_THE_FLUID_MEDIUM_EXECUTES_AS_A_HOLON_ONE_COUPLING_PER_TICK_INSIDE_A_CONE_OF_ONE_HOP.md)
    and [compiled-forcing receiver mapping](../../docs/HOLONIC_FLUID_CONSTRUCTION.md#10-forced-fluid-motion-and-its-computation-receiver)
    distinguish that implemented advance from the still-owed concrete NS computation chart.
- **External, source-inspected only:** the forced-NS universal computation (catalogue family 376) at
  `github.com/openai/math` `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`.

**Corrected the same day** (Brandon's challenge, relayed by Codex at 16:30). The paragraph above first named "a
missing term" from the absence of a fluid import. That overstated absence: the composition this architecture
needs for its current step is already native, and an external Navier–Stokes source is optional. Read in four
classes:

1. **Implemented, and consumed end to end in the acoustic step.**
   - The source's pressure drives a ring's port. `WavePort` holds the ring's continuing mode state, the
     quotient sufficient for its response, and the recording is a non-participating source by design.
   - The ring's own exact step (`ResonatorOperands::step`) makes the section word: the receiving forms
     `D E = ρ` read its crossings, on the ring's clock, with the helix's lift as the address.
   - The located chart executes that word's transport in the field's ring dynamics, `E T = U E`, checked
     exactly at every consuming step (`Encoding::squares`, `Encoded::check_step`).
   - The learner's compare, deposit and ingest close the feedback.
   - The decoder's continuing ring state re-executes the source's dynamics from decoded classes, with the
     within-cell index as the complete residual, and returns every sample exactly (D1).

   Dynamics executing encoded dynamics, with a clock map and a residual, is this composition.

   **Its scope** (Codex's source confirmation). `E` is founded on the located helix's transport of the
   section word. It is not a demonstrated homogeneous linear encoding of the whole pressure-driven ring
   state. Exact source recovery uses the ring's own continuing state plus the within-cell fibre, which
   D1 requires and which needs no further operation.
2. **Proved, and not exercised end to end:**
   - the injection square with a nonempty `B`, `E(T x + B e_u) = U E x + J e_u`: the `B`-bearing charts
     satisfy it, but `Encoded::through` admits only located charts;
   - the moving form `Ė + E A = U E` (`Physics/ReflectedBoundaryMemory`);
   - the finite-Galerkin receiver law (`Physics/FluidReceiverClosure`);
   - the fluid-to-Möbius navigator relation (`Physics/Fluid/Singularity`).
3. **A demonstrated missing state or operation for the current product step: none found.**
   - `WavePort`'s join to a resident is documented as owed, but the current acceptances do not need it:
     the decoder carries the same continuing state through the ring's step.
   - The complete-cost and retained-window loop composes existing owners at the test boundary.
4. **Optional:** an external programmed-fluid source (catalogue family 376) as a further `Φ_source`. It is
   not required, and no layer from it to audio is designed.
