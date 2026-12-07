#!/usr/bin/env bash
# The derived outcomes, held twice: the reference arithmetic and the step in C each print law/OUTCOMES.txt exactly. Gate step
# `law-outcomes` runs this from the repository root. `law time` (experiment 3 measured) is not held here: a time is no outcome.
set -eu -o pipefail
cd "$(dirname "$0")/.."
python3 law/derive.py | diff - law/OUTCOMES.txt
out="${CARGO_TARGET_DIR:-target}/law"
mkdir -p "$out"
cc -std=c11 -O2 -Wall -Wextra -Werror -o "$out/law" law/law.c law/experiments.c
"$out/law" | diff - law/OUTCOMES.txt
