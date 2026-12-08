#!/usr/bin/env python3
"""No silent widening into a sign, read off the compiler's own syntax tree (gate step `conversions`).

C converts operands without saying so: a type narrower than `int` (a byte, a short, a bit-field of a standard type) is promoted to
the signed `int` before any operator, and a mix of widths goes to the wider. A word search cannot see either, so this reads clang's
syntax tree of each file of the library and fails on an implicit integer conversion that lands on a signed type, or that leaves a
_BitInt type (`_BitInt(N)`, whose operands keep their width and wrap in Z/2^N, unless a plain literal or an `int` drags them out).

    python3 tools/conversions.py              # every C file of src/ but the two that speak to the system; exit status is the check's
    python3 tools/conversions.py FILE...      # those files

The card's driver (src/card/card.c) and the system's calls (src/store/store.c) hand their own signed types and are not read.
"""
import json, subprocess, sys

SKIP = {"src/card/card.c", "src/store/store.c"}


def signed(t):
    t = t.replace("const ", "").replace("volatile ", "").strip()
    if t.startswith("unsigned") or t in ("bool", "_Bool", "char"):
        return False
    return t in ("int", "long", "long long", "short", "signed char", "signed", "long int", "short int") or t.startswith("_BitInt")


def bitint(t):
    return "_BitInt" in t


def bare(t):  # a type with its names seen through (a typedef of _BitInt(5) is _BitInt(5))
    return t.get("desugaredQualType", t.get("qualType", ""))


def casts(path):
    out = subprocess.run(["clang", "-std=c23", "-Isrc", "-D_POSIX_C_SOURCE=200809L", "-fsyntax-only", "-Xclang", "-ast-dump=json", path],
                         capture_output=True, text=True)
    if out.returncode:
        sys.exit(f"{path}: clang refused it:\n{out.stderr}")
    here = {"file": path, "line": 0}
    found = []

    def place(loc):  # a location prints its file and line only where they change, in the dump's order
        for k in ("spellingLoc", "expansionLoc"):
            if k in loc:
                place(loc[k])
        if "file" in loc:
            here["file"] = loc["file"]
        if "line" in loc:
            here["line"] = loc["line"]

    def walk(n):
        if isinstance(n, list):
            for v in n:
                walk(v)
            return
        if not isinstance(n, dict):
            return
        for k in ("loc", "range"):
            if k in n:
                if k == "loc":
                    place(n[k])
                else:
                    place(n[k].get("begin", {}))
        if n.get("kind") == "ImplicitCastExpr" and n.get("castKind") in ("IntegralCast", "IntegralToBoolean") and n.get("inner"):
            to, frm = bare(n.get("type", {})), bare(n["inner"][0].get("type", {}))
            at = (here["file"], here["line"])
            truth = frm.replace("const ", "") in ("bool", "_Bool")  # a truth value read by && || ! ?: is no quantity
            if n["castKind"] == "IntegralCast" and frm != to and not truth and (signed(to) or (bitint(frm) and not bitint(to))):
                found.append((*at, frm, to))
        for k, v in n.items():
            if k in ("loc", "range"):
                if k == "range":
                    place(v.get("end", {}))
                continue
            if isinstance(v, (dict, list)):
                walk(v)

    walk(json.loads(out.stdout))
    return [f for f in found if f[0] == path]


def main(argv):
    files = argv or [f for f in subprocess.run(["git", "ls-files", "src/*.c"], capture_output=True, text=True).stdout.split()
                     if f not in SKIP]
    bad = 0
    for f in files:
        for path, line, frm, to in casts(f):
            print(f"{path}:{line}: {frm} widened into {to} without a word")
            bad = 1
    return bad


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
