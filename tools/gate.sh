#!/usr/bin/env bash
# The gate for any change (CLAUDE.md), on any machine: the library and its programs built with every warning an error; the outcomes
# held by the reference arithmetic, the programs and the programs under the address and undefined-behaviour sanitizers; the bounds
# read off the library's text; the tools' controls; the guides' links and the atlas's owners; the Lean census; the sizes.
#
# The bounds step reads the code of src/ and programs/, comments stripped by the compiler, for a float type, a float literal or
# header, a library or system draw, or a hash's mixing constant, and in src/ for a signed type outside the two files that speak to
# the driver and the system; the conversions step reads clang's syntax tree for a value widened into a sign without a word; the
# reference's arithmetic is read for a float or a true division. Each fails on any. A bound that no step reads does not hold: the older engine's lint receipt failed unnoticed from October 1, because
# its gate was a compile alone.
#
#   bash tools/gate.sh        from anywhere; exit status is the gate's
set -u -o pipefail
cd "$(dirname "$0")/.."
status=0
run() { local name=$1; shift; local start; start=$(date +%s%3N)
  if "$@"; then printf 'gate %s: ok (%s ms)\n' "$name" "$(( $(date +%s%3N) - start ))"
  else printf 'gate %s: FAILED (%s ms)\n' "$name" "$(( $(date +%s%3N) - start ))"; status=1; fi; }
HASHES='811c9dc5|cbf29ce484222325|1000193|100000001b3|9e3779b9|9e3779b97f4a7c15|9e3779b1|cc9e2d51|1b873593|85ebca6b|c2b2ae35|ff51afd7ed558ccd|c4ceb9fe1a85ec53|85ebca77|c2b2ae3d|27d4eb2f|165667b1|bf58476d1ce4e5b9|94d049bb133111eb|5bd1e995|c6a4a7935bd1e995|61c88647|2545f4914f6cdd1d|5851f42d4c957f2d|d1b54a32d192ed03'  # multiplicative and xor-shift mixers (FNV, golden-ratio, Murmur, xxHash, SplitMix, PCG)
bounds() {
  local f text bare hits bad=0
  for f in $(git ls-files 'src/*.[ch]' 'programs/*.[ch]'); do
    text=$(cc -fpreprocessed -dD -E -P -x c "$f")
    bare=$(printf '%s\n' "$text" | sed -E "s/\"([^\"\\\\]|\\\\.)*\"/\"\"/g; s/'([^'\\\\]|\\\\.)*'/0/g")
    hits=$(
      printf '%s\n' "$text" | grep -nwE 'float|double|rand|srand|random|srandom|initstate|setstate|random_r|[delmnj]rand48|rand_r|getrandom|getentropy|arc4random(_buf|_uniform)?|_?rdrand(16|32|64)?(_step)?|_?rdseed(16|32|64)?(_step)?' | sed 's/^/draw or float type: /'
      printf '%s\n' "$text" | grep -nE '#[[:space:]]*include[[:space:]]*<(math|tgmath|complex|fenv|float)\.h>|/dev/u?random' | sed 's/^/float header or system draw: /'
      printf '%s\n' "$bare" | grep -nE '(^|[^A-Za-z0-9_.])([0-9]+\.[0-9]*|\.[0-9]+)([eE][-+]?[0-9]+)?[fFlL]?([^A-Za-z0-9_.]|$)|(^|[^A-Za-z0-9_x])[0-9]+[eE][-+]?[0-9]+|0[xX][0-9a-fA-F.]*[pP][-+]?[0-9]' | sed 's/^/float literal: /'
      printf '%s\n' "$bare" | grep -niE "0x0*($HASHES)([uUlL]*)([^0-9a-fA-F]|$)" | sed 's/^/hash constant: /'
      true)
    [ -z "$hits" ] || { printf '%s:\n%s\n' "$f" "$hits"; bad=1; }
  done
  return $bad
}

# The tools draw nothing either (December 7): their code, comments and strings set aside, holds no library draw or seed, and reads no
# digest as a number or an order (a hash that scatters is a draw by another name); a digest kept whole as a checksum or a name stays.
draws() {
  git ls-files 'tools/*.py' | python3 -c '
import io, sys, tokenize
NAMES = {"random", "default_rng", "shuffle", "permutation", "getrandbits", "randbytes", "randint", "randrange", "SystemRandom",
         "secrets", "urandom", "uuid1", "uuid4", "hash"}
READS, DIGESTS = {"int", "from_bytes", "sorted", "sort"}, {"digest", "hexdigest", "sha1", "sha256", "md5", "blake2b", "crc32"}
bad = 0
for path in sys.stdin.read().split():
    opens, last = [], None  # each open bracket: whether a call that reads a number or an order opened it
    for t in tokenize.generate_tokens(io.StringIO(open(path, encoding="utf-8").read()).readline):
        if t.type == tokenize.OP and t.string in "([{":
            opens.append(t.string == "(" and last in READS)
        elif t.type == tokenize.OP and t.string in ")]}" and opens:
            opens.pop()
        if t.type == tokenize.NAME and (t.string in NAMES or (t.string in DIGESTS and any(opens))):
            print(f"{path}:{t.start[0]}: {t.string}")
            bad = 1
        last = t.string if t.type == tokenize.NAME else None
sys.exit(bad)'
}
# The reference derives the outcomes in whole numbers: no float literal, no true division, no float or math module, and no draw.
reference_integers() {
  git ls-files 'reference/*.py' | python3 -c '
import io, sys, tokenize
NAMES = {"float", "math", "cmath", "decimal", "Decimal", "statistics", "numpy", "random", "secrets", "hash", "urandom"}
bad = 0
for path in sys.stdin.read().split():
    for t in tokenize.generate_tokens(io.StringIO(open(path, encoding="utf-8").read()).readline):
        num = t.type == tokenize.NUMBER and not t.string.lower().startswith(("0x", "0o", "0b")) and any(c in t.string.lower() for c in ".ej")
        if num or (t.type == tokenize.OP and t.string in ("/", "/=")) or (t.type == tokenize.NAME and t.string in NAMES):
            print(f"{path}:{t.start[0]}: {t.string}")
            bad = 1
sys.exit(bad)'
}
run library make -s check
run bounds bounds
run conversions python3 tools/conversions.py
run conversions-controls python3 tools/test_conversions.py
run reference-integers reference_integers
run draws draws
run trunk-census-controls python3 tools/test_repo_census.py
run run-watch-controls python3 tools/test_runs.py
run period-panel-controls python3 tools/test_period_panel.py
run measure-controls python3 tools/test_measure.py
run copy-length-controls python3 tools/test_copy_length.py
run reads-controls python3 tools/test_reads.py
run loudness-controls python3 tools/test_loudness.py
run logic-panel-controls python3 tools/test_logic_panel.py
run human-messages-controls python3 tools/test_human_messages.py
run link-check-controls python3 tools/test_link_check.py
run wave-passage-controls python3 tools/test_wave_passage.py
run gsm8k-tools-controls python3 tools/gsm8k/test_tools.py
run raster-panel-controls python3 tools/test_raster_panel.py
run sound-raster-controls python3 tools/test_sound_raster.py
run guide-links python3 tools/link_check.py links
run atlas-owners python3 tools/link_check.py atlas
run lean-census-controls python3 tools/test_lean_census.py
run lean-census python3 tools/lean_census.py
run size-check python3 tools/size_check.py
exit $status
