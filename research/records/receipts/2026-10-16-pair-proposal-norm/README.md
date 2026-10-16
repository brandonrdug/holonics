# Pair proposal norm verification receipt

The experiment branches from c36c40e. No raw private frame, native checkpoint, target-cell log,
or machine-specific path is included here. Original checkpoint, feature-off baseline binary,
three separately named two-cell states, raw exact traces and analysis are preserved privately.

- `native-tests`: seven exact/native controls, feature enabled.
- `build-*`: one-job debug-zero, incremental-disabled builds, using the existing target.
- `comparison.json`: exact matched-source own/joint certificate and realized-publication results.
- `candidate`, `baseline`, `baseline-plain`: independently cloned same-cp4 arms; two target cells
  each, fixed 60-second execution budget, two Rayon threads, original checkpoint hash unchanged.
- `full-gate`: first full gate, workspace check and 64 doctests passed; clippy could not create its
  default Rustup home.
- `full-gate-fixed`: corrected existing Rustup-home environment; feature-off workspace check, guard lints and all 64 doctests PASS within the same 180-second budget. Feature-on full-workspace gate was not run.

The fixed limits are execution resource guards, not HNN precision, rank or step parameters.
The exact bound's 2 and 3R are analytically derived. No arbitrary rate multiplier was introduced.
The native tests include equal-eta full checkpoint byte equality. Separate traced/untraced
feature-off arms are also byte-identical, and agree with the saved earlier diagnostic control.
Feature-on changes only the two pair-output carry blocks and checkpoint checksum on these cells;
all material, other carries, charts, ledger and passage match feature-off exactly.

Publication result: eta increases by 128 for both offsets on both cells, but every actual pair
factor delta and frozen-operand output change remains zero. This is a useful negative measurement,
not useful learned navigation, output quality, a full training section or a descent theorem.

GPU execution is not available: neither nvidia-smi nor /dev/nvidia* exists in this environment.
Source inspection covers the shared host construction used by CUDA, but device parity is untested.
The Lean uniform-bound/monotonicity/rounding lift and existing full nonlinear descent remain #62.
