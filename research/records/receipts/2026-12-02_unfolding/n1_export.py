"""The walk's fitted rates as the text the engine founds its walkers from.

    python3 n1_export.py RATES.pt OUT.txt scale=S|FIT.out

RATES.pt is a state the walk's ruler (`n1_walk.py`) saved with `out=`; `scale` is the spread of her read over the fit's rows,
the number the ruler prints on its first line ("her read D coordinates on a scale of S"), given as that number or as the
ruler's output file it is read from. OUT.txt is written in the form `WalkerRows::founded_from` reads
(`crates/engine/src/field/walkers.rs`): a head `walk-rates D <D> scale <s> entries read|kinds <K>`, then one line a name,
the name and its numbers in the ruler's row-major order. The entries read the kinds' log-weights (`entries kinds K`) where
the ruler fitted them over the kinds (`terms`), else her read (`entries read`). Refused for rates fitted with `both`: the
engine's founding holds no residual slopes beside the kinds' rows.

The rates are the ruler's own numbers, natural logarithms over her read divided by the scale; the engine converts them
(bits, its grains, the share) as `founded_from` states. Nothing here is a law or a reading: it moves numbers between two
of the walk's own realizations.
"""

import re
import sys

import torch

ORDER = ["WA", "WS", "cA", "cAs", "cAe", "cS", "w_ent", "b_ent", "w_dir", "b_dir", "W_unit", "b_unit", "W_fig", "b_fig", "w_edge", "b_edge"]


def scale_of(word):
    try:
        return float(word)
    except ValueError:
        with open(word) as f:
            for line in f:
                m = re.search(r"on a scale of ([0-9.eE+-]+)", line)
                if m:
                    return float(m.group(1))
    sys.exit(f"no scale in {word}")


def main():
    if len(sys.argv) != 4 or not sys.argv[3].startswith("scale="):
        sys.exit(__doc__)
    rates = torch.load(sys.argv[1], map_location="cpu")
    if any(k in rates for k in ("r_ent", "r_dir", "r_edge", "R_unit", "R_fig")):
        sys.exit("rates fitted with `both`: the engine's founding holds no residual slopes beside the kinds' rows")
    missing = [k for k in ORDER if k not in rates]
    if missing:
        sys.exit(f"rates without {', '.join(missing)}")
    width = rates["WA"].shape[1]
    de = rates["w_ent"].shape[0]
    entries = "read" if de == width else f"kinds {de}"
    lines = [f"walk-rates D {width} scale {scale_of(sys.argv[3][len('scale='):])!r} entries {entries}"]
    for name in ORDER + (["kappa"] if "kappa" in rates else []):
        values = rates[name].detach().double().reshape(-1).tolist()
        lines.append(" ".join([name] + [repr(v) for v in values]))
    with open(sys.argv[2], "x") as f:
        f.write("\n".join(lines) + "\n")
    print(f"WALK_EXPORT D={width} entries={entries} names={len(lines) - 1}")


if __name__ == "__main__":
    main()
