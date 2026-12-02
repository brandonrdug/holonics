#!/usr/bin/env python3
"""A run that slips a place: its presence at each field of a worked chain (the record §11.14).

usage: g2_slip.py TOOLS [N] [SEED]

TOOLS is the tree's `tools` directory (for `unfold_world.py`'s worked chain). Draws N products a radix (3 to 10; 60 where none is
given), operands of two to five places and a multiplier of one place, and reads each passage (the question and its worked chain)
with a ruler's reader: at a place, a lag's run is the count of places just before it that agree with the place that lag behind,
and the standing run is the longest of two places or more (the nearer lag where two tie). Three hypotheses are read at each place
of the chain: the standing run continued (the symbol its lag behind), the run slipped past one source place (its lag less one:
a place of the source left out), and the run slipped back one (its lag and one: a place read again). By field (`u3_fields.py`,
beside this file, with a form place named by the field it follows and its count from it): the share of places whose written
symbol the continued run holds, the share the slipped-past run holds where the continued run does not, and the share the
slipped-back run holds where neither does; and, of the places where the slipped-past run alone holds it, the share at which the
source place left out is a figure's last place (the place after it a space or a line's end). Its controls are in the table: the
first state's strand is the question's operand moved whole, and the space after it needs no slip. Prints counts and shares; it
reads nothing of hers.
"""
import collections
import os
import random
import sys

sys.path.insert(0, sys.argv[1])
import unfold_world as uw  # noqa: E402

here = os.path.dirname(os.path.abspath(__file__))
ns = {"collections": collections}
exec("def fields" + open(os.path.join(here, "u3_fields.py")).read().split("def fields")[1].split("tabs = []")[0], ns)
fields = ns["fields"]
n = int(sys.argv[2]) if len(sys.argv) > 2 else 60
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 20261202)


def named(text):
    """`fields` with a form place named by the field it follows and its count from it."""
    out, prev, k_form = [], "a line's first place", 0
    for k, lab in fields(text):
        if lab == "form":
            k_form += 1
            out.append((k, f"form {k_form} after {prev.split(' (')[0]}"))
        else:
            if lab != "line feed":
                prev = lab
            k_form = 0
            out.append((k, lab))
    return out


tab = collections.defaultdict(lambda: [0, 0, 0, 0, 0])
GROUND = (" ", "\n")
chains = 0
for b in range(3, 11):
    for _ in range(n):
        width = rng.randint(2, 5)
        a, m = rng.randrange(b ** (width - 1), b ** width), rng.randrange(2, b)
        q, text = uw.record(f"{uw.numeral(a, b)} * {m} = ", *uw.worked_chain(a, m, b))
        full = q + text
        chains += 1
        run = collections.defaultdict(int)  # lag -> places agreed just before the present place
        labs = dict(named(text))
        for i in range(1, len(full)):
            lab = labs.get(i - len(q))
            if lab is not None:
                best = max(run.items(), key=lambda t: (t[1], -t[0]), default=(0, 0))
                d = best[0] if best[1] >= 2 else None
                x = full[i]
                stay = d is not None and full[i - d] == x
                past = d is not None and d > 1 and full[i - d + 1] == x
                back = d is not None and i - d - 1 >= 0 and full[i - d - 1] == x
                c = tab[lab]
                c[0] += 1
                c[1] += stay
                c[2] += (not stay) and past
                c[3] += (not stay) and (not past) and back
                if past and not stay:  # the source place left out is i - d: is it a figure's last place?
                    c[4] += full[i - d] not in GROUND and full[i - d + 1] in GROUND
            new = collections.defaultdict(int)
            for lag in range(1, i + 1):
                if full[i] == full[i - lag]:
                    new[lag] = run[lag] + 1
            run = new

print(f"chains {chains} (radix 3 to 10, {n} a radix); the share of a field's places whose written symbol each hypothesis holds")
print(f"{'field':62s} places  the run   slipped past  slipped back  of the slips past, at a figure's last place")
for lab in sorted(tab):
    c = tab[lab]
    print(f"{lab[:62]:62s} {c[0]:5d}   {c[1] / c[0]:6.3f}     {c[2] / c[0]:6.3f}        {c[3] / c[0]:6.3f}        {(f'{c[4] / c[2]:6.3f}' if c[2] else '     -')}")
