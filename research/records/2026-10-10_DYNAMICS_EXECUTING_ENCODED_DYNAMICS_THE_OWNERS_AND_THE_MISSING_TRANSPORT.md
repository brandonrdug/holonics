# Dynamics executing encoded dynamics: the owners, and the missing transport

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
  - No Rust fluid time advance.
- **External, source-inspected only:** the forced-NS universal computation (catalogue family 376) at
  `github.com/openai/math` `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb`.

**The missing term.** A source-qualified transport `E Φ_source = Φ_native E`, with its clock map, `D E = ρ`
and the remaining fibre (the complete residual), consumed by the acoustic path. The inspected acoustic code
imports no fluid operator. This is a join between existing owners, not an absence of the mathematics.
THE_REBUILD §4 holds it, with equation extraction (#146).
