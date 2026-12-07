#!/usr/bin/env bash
# The gate for any change (CLAUDE.md), on any machine: the library and its programs built with every warning an error; the outcomes
# held by the reference arithmetic, the programs and the programs under the address and undefined-behaviour sanitizers; the bounds
# read off the library's text; the tools' controls; the guides' links and the atlas's owners; the Lean census; the sizes.
#
# The bounds step reads the code of src/ and programs/, comments stripped by the compiler, for a float type or a library draw, and
# fails on any. A bound that no step reads does not hold: the older engine's lint receipt failed unnoticed from October 1, because
# its gate was a compile alone.
#
#   bash tools/gate.sh        from anywhere; exit status is the gate's
set -u -o pipefail
cd "$(dirname "$0")/.."
status=0
run() { local name=$1; shift; local start; start=$(date +%s%3N)
  if "$@"; then printf 'gate %s: ok (%s ms)\n' "$name" "$(( $(date +%s%3N) - start ))"
  else printf 'gate %s: FAILED (%s ms)\n' "$name" "$(( $(date +%s%3N) - start ))"; status=1; fi; }
bounds() {
  local f hits bad=0
  for f in $(git ls-files 'src/*.[ch]' 'src/*.cu' 'src/*.cuh' 'programs/*.[ch]' 'programs/*.cu'); do
    hits=$(cc -fpreprocessed -dD -E -P -x c "$f" | grep -nwE 'float|double|rand|srand|random|drand48|lrand48|rand_r')
    [ -z "$hits" ] || { printf '%s: %s\n' "$f" "$hits"; bad=1; }
  done
  return $bad
}
run library make -s check
run bounds bounds
run trunk-census-controls python3 tools/test_repo_census.py
run run-watch-controls python3 tools/test_runs.py
run period-panel-controls python3 tools/test_period_panel.py
run measure-controls python3 tools/test_measure.py
run terrain-panel-controls python3 tools/test_terrain_panel.py
run copy-length-controls python3 tools/test_copy_length.py
run unfold-world-controls python3 tools/test_unfold_world.py
run human-messages-controls python3 tools/test_human_messages.py
run link-check-controls python3 tools/test_link_check.py
run wave-passage-controls python3 tools/test_wave_passage.py
run gsm8k-tools-controls python3 tools/gsm8k/test_tools.py
run raster-panel-controls python3 tools/test_raster_panel.py
run guide-links python3 tools/link_check.py links
run atlas-owners python3 tools/link_check.py atlas
run lean-census-controls python3 tools/test_lean_census.py
run lean-census python3 tools/lean_census.py
run size-check python3 tools/size_check.py
exit $status
