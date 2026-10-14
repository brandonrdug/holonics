#!/usr/bin/env bash
# Gate 1 for any code change (CLAUDE.md, AGENTS.md): the workspace check, THE_MACHINE's guard lints
# (no floats, no disallowed types or methods: guards 7 and 12) and the guards' doctests: every
# library doctest, so the compile_fail constructions in `hnn` (guards 2, 3, 4, 10, 16, 18), on the
# receiver's sealed families (guard 20, `receiver::population`), at the wave chain's producing
# receiver, and at the notebook's exterior (guards 19, 21, 22, `exterior_guards`) all run. A guard
# that is not run does not hold: the lint receipt had failed unnoticed since October 1 because gate
# 1 was `cargo check` alone, and until October 5 the doctests outside `hnn` were filtered out. Run
# from the repository root; CARGO_TARGET_DIR should be the worktree's own.
set -u -o pipefail
# These are actual include_str! inputs of the all-targets check. Isolated source
# freezes query this SAME declaration, include the files and bind their hashes;
# an omitted fixture refuses before compilation rather than consuming a Gate.
source_fixtures=(
  docs/THE_MACHINE.md
  research/records/receipts/source-observer-20261007/affine-witness.tsv
)
if [[ ${1:-} == fixture-paths ]]; then
  printf '%s\n' "${source_fixtures[@]}"
  exit 0
fi
missing=0
for fixture in "${source_fixtures[@]}"; do
  if [[ ! -f "$fixture" ]]; then
    printf 'gate source-fixtures: missing %s\n' "$fixture" >&2
    missing=1
  fi
done
if (( missing )); then exit 66; fi
printf 'gate source-fixtures: ok\n'
if [[ ${1:-} == fixture-preflight ]]; then exit 0; fi
status=0
run() { local name=$1; shift; local start; start=$(date +%s%3N)
  if "$@"; then printf 'gate %s: ok (%s ms)\n' "$name" "$(( $(date +%s%3N) - start ))"
  else printf 'gate %s: FAILED (%s ms)\n' "$name" "$(( $(date +%s%3N) - start ))"; status=1; fi; }
run check cargo check --workspace --all-targets
run guard-lints cargo clippy -p holonics --all-targets -- -D clippy::disallowed_types \
  -D clippy::disallowed_methods -D clippy::float_arithmetic
run guard-doctests env RUSTC_BOOTSTRAP=1 cargo test -p holonics --doc
exit $status
