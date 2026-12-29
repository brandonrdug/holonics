#!/usr/bin/env python3
"""No silent widening into a sign, _BitInt escape, or arithmetic bool promotion (gate step `conversions`).

Reads clang's JSON AST across host C23 (`src/*.c`, including included `src/*/*.h` headers) and
NVPTX freestanding kernels (`src/*/*.card.c` under `nvptx64-nvidia-cuda -march=sm_89`).

    python3 tools/conversions.py                 # full host + NVPTX scan (exits 1 on any hit)
    python3 tools/conversions.py --report        # same, plus breakdown by module and category
    python3 tools/conversions.py FILE...         # those files (plus included src/*/*.h headers)

The card's host driver (src/card/card.c) hands CUDA's own signed ABI types and is skipped.
"""
import collections, json, os, re, subprocess, sys

SKIP = {"src/card/card.c"}
CARD_ARCH = "sm_89"
HOST_FLAGS = ["clang", "-std=c23", "-Isrc", "-D_POSIX_C_SOURCE=200809L", "-fsyntax-only", "-Xclang", "-ast-dump=json"]
CARD_FLAGS = ["clang", "-std=c23", "-Isrc", "-ffreestanding", "--target=nvptx64-nvidia-cuda",
              f"-march={CARD_ARCH}", "-fsyntax-only", "-Xclang", "-ast-dump=json"]


def strip_qual(t):
    return t.replace("const ", "").replace("volatile ", "").strip()


def signed(t):
    t = strip_qual(t)
    if t.startswith("unsigned") or t in ("bool", "_Bool"):
        return False
    return (t in ("int", "long", "long long", "short", "signed char", "signed",
                  "long int", "short int", "char", "__int128", "__int128_t")
            or t.startswith("_BitInt"))


def is_bool(t):
    return strip_qual(t) in ("bool", "_Bool")


BITINT_RE = re.compile(r"^(?:unsigned )?_BitInt\((\d+)\)$")


def bitint(t):
    return "_BitInt" in t


def bitint_narrowing(frm, to):
    """True when leaving _BitInt or changing width other than widening unsigned _BitInt(1) literal `1uwb`."""
    if not bitint(frm):
        return False
    if not bitint(to):
        return True
    mf, mt = BITINT_RE.match(strip_qual(frm)), BITINT_RE.match(strip_qual(to))
    if mf and mt:
        wf, wt = int(mf.group(1)), int(mt.group(1))
        if wf < wt and strip_qual(frm) == "unsigned _BitInt(1)" and strip_qual(to).startswith("unsigned "):
            return False
        return wf != wt
    return True


def bare(t):
    return t.get("desugaredQualType", t.get("qualType", ""))


def norm_path(p):
    return os.path.normpath(p).replace("\\", "/")


def is_bool_expr(n):
    while isinstance(n, dict) and n.get("kind") in ("ImplicitCastExpr", "ParenExpr") and n.get("inner"):
        if n.get("kind") == "ImplicitCastExpr" and n.get("castKind") == "IntegralToBoolean":
            return True
        if is_bool(bare(n.get("type", {}))):
            return True
        n = n["inner"][0]
    return isinstance(n, dict) and is_bool(bare(n.get("type", {})))


def bool_exempt(parent, child_idx):
    if not parent:
        return False
    pk, op = parent.get("kind"), parent.get("opcode")
    inners = parent.get("inner") or []
    if pk == "BinaryOperator" and op in ("&&", "||"):
        return True
    if pk == "UnaryOperator" and op == "!":
        return True
    if pk == "BinaryOperator" and op in ("==", "!=") and len(inners) == 2:
        return is_bool_expr(inners[0]) and is_bool_expr(inners[1])
    if pk == "ConditionalOperator":
        if child_idx == 0:
            return True
        if child_idx in (1, 2) and len(inners) == 3:
            return is_bool_expr(inners[1]) and is_bool_expr(inners[2])
    if pk == "ImplicitCastExpr" and parent.get("castKind") == "IntegralToBoolean":
        return True
    return False


def scan(path, card=False, include_headers=True):
    cmd = (CARD_FLAGS if card else HOST_FLAGS) + [path]
    out = subprocess.run(cmd, capture_output=True, text=True)
    if out.returncode:
        sys.exit(f"{path} ({'nvptx' if card else 'host'}): clang refused it:\n{out.stderr}")
    want = norm_path(path)
    here = {"file": want, "line": 0}
    found = []

    def place(loc):
        for k in ("spellingLoc", "expansionLoc"):
            if k in loc:
                place(loc[k])
        if "file" in loc:
            here["file"] = norm_path(loc["file"])
        if "line" in loc:
            here["line"] = loc["line"]

    def walk(n, parent=None, child_idx=None):
        if isinstance(n, list):
            for i, v in enumerate(n):
                walk(v, parent, i)
            return
        if not isinstance(n, dict):
            return
        for k in ("loc", "range"):
            if k in n:
                place(n[k] if k == "loc" else n[k].get("begin", {}))
        if n.get("kind") == "ImplicitCastExpr" and n.get("castKind") == "IntegralCast" and n.get("inner"):
            to, frm = bare(n.get("type", {})), bare(n["inner"][0].get("type", {}))
            if frm != to:
                cat = None
                if is_bool(frm):
                    if not bool_exempt(parent, child_idx):
                        cat = "bool-arith"
                elif signed(to):
                    cat = "signed"
                elif bitint_narrowing(frm, to):
                    cat = "bitint"
                if cat:
                    found.append((here["file"], here["line"], frm, to, cat))
        for k, v in n.items():
            if k in ("loc", "range"):
                if k == "range":
                    place(v.get("end", {}))
                continue
            if isinstance(v, (dict, list)):
                walk(v, n, None)

    walk(json.loads(out.stdout))
    seen, kept = set(), []
    for f, line, frm, to, cat in found:
        keep = (f == want) or (include_headers and f.startswith("src/") and f.endswith(".h"))
        key = (f, line, frm, to, cat)
        if keep and key not in seen:
            seen.add(key)
            kept.append((f, line, frm, to, cat, "nvptx" if card else "host"))
    return kept


def casts(path, card=False, include_headers=True):
    return [(f, line, frm, to) for f, line, frm, to, _, _ in scan(path, card=card, include_headers=include_headers)]


def main(argv):
    report = "--report" in argv
    args = [a for a in argv if a != "--report"]
    files = args or [f for f in subprocess.run(["git", "ls-files", "src/*.c"], capture_output=True, text=True).stdout.split()
                     if f not in SKIP]
    seen, all_hits = set(), []
    for f in files:
        passes = [False, True] if f.endswith(".card.c") else [False]
        for is_card in passes:
            for item in scan(f, card=is_card, include_headers=True):
                key = item[:5] + (item[5],)
                if key not in seen:
                    seen.add(key)
                    all_hits.append(item)
    by_mod = collections.Counter()
    by_cat = collections.Counter()
    for f, line, frm, to, cat, med in sorted(all_hits):
        mod = "/".join(f.split("/")[:2])
        by_mod[mod] += 1
        by_cat[(med, cat)] += 1
        print(f"{f}:{line} [{med}/{cat}]: {frm} widened into {to} without a word")
    if report or all_hits:
        print(f"CONVERSIONS total={len(all_hits)} by_cat={dict(sorted(by_cat.items()))} by_mod={dict(sorted(by_mod.items()))}")
    return 1 if all_hits else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
