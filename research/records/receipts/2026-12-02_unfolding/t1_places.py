#!/usr/bin/env python3
"""T1's records read with the chain given: the joined face's code at each kind of place of the table world's panel (guess T1).

usage: t1_places.py PANEL PLACES [PLACES ...]

PANEL is `tools/unfold_world.py --table-panel`'s first list (name, prompt, reference: a record's table, its earlier records and
its question as the prompt, its chain as the reference). Each PLACES is the lead's `read-place-shares` output on those rows at one
state (PLACE rows: name, offset in the reference, written class, the joined face's share of the written symbol, her own face's,
the switch, whether the joined face's top is the written symbol, the reader's share, then the reader's share by kind). Each
reference place is named by the world's own law (`table_sources`): a record's answer (`table`), its left side (`meeting`, five
places, at its line's first place or inside parentheses), a question's places before the value (`held`), the value (`value`),
the run after it (`slid`) and the form. A row's tables are read from its prompt: a sign's table is a ring where its values
stand in a cycle under some order (an identity, and one value whose powers reach every value), else drawn entry by entry.

Printed per state: the answer's nats a place and the reader's share, by the row's letters (a section's or the held ones) and by
its table (a ring or drawn); a step of a chain (its record and the question it leaves) in nats, with the share the run after the
value carries; and a record's left side over its five places, at its line's first place and inside parentheses. Counts and
means only; the rows and the states are not in the tree. Nats are `-ln` of the joined share.
"""
import collections
import math
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "..", "tools"))
import unfold_world as uw  # noqa: E402


def ring(table, sign):
    vals = sorted({k[0] for k in table if k[1] == sign} | {k[2] for k in table if k[1] == sign})
    op = lambda a, b: table.get((a, sign, b))
    for e in vals:
        if all(op(e, a) == a and op(a, e) == a for a in vals):
            for g in vals:
                seen, x = [], e
                for _ in vals:
                    seen.append(x)
                    x = op(x, g)
                if x == e and len(set(seen)) == len(vals) and all(op(seen[i], seen[j]) == seen[(i + j) % len(vals)] for i in range(len(vals)) for j in range(len(vals))):
                    return True
    return False


def row_places(prompt, reference):
    lines = prompt.split("\n")
    table, k = {}, 0
    while k < len(lines) and (r := uw.table_line(lines[k])) is not None and r[3] is not None:
        table.setdefault(r[:3], r[3])
        k += 1
    q = lines[-1]
    e = uw.table_read(q[:-3])
    src = uw.table_sources(prompt, e, table)
    if "".join(ch for ch, _, _ in src) != reference:
        return None
    # steps: each meeting's record and the question it leaves, named by where the meeting stood
    steps, ex, at = [], e, 0
    while uw.table_leaves(ex) > 2:
        x, s, y, m, alone = uw.table_meeting(ex)
        steps.append(m)
        ex = uw.table_put(ex, table[(x, s, y)])
    signs = {k[1] for k in table}
    return src, steps, all(ring(table, s) for s in signs), any(ring(table, s) for s in signs)


def main():
    rows = {}
    for line in open(sys.argv[1]):
        name, prompt, ref = line.rstrip("\n").split("\t")
        rows[name] = row_places(prompt.replace("\\n", "\n"), ref.replace("\\n", "\n"))
    bad = [n for n, v in rows.items() if v is None]
    print(f"panel: {len(rows)} rows; places named by the world's law in {len(rows) - len(bad)} (refused: {len(bad)})")
    for path in sys.argv[2:]:
        at = collections.defaultdict(dict)
        for line in open(path):
            f = line.rstrip("\n").split("\t")
            if f[0] == "PLACE":
                at[f[1]][int(f[2])] = (-math.log(max(float(f[4]), 1e-12)), float(f[8]), [float(v) for v in f[9:]])
        print(f"\n{os.path.basename(path)}")
        ans = collections.defaultdict(list)
        step_rows, left = [], collections.defaultdict(list)
        for name, v in rows.items():
            if v is None or name not in at:
                continue
            src, steps, all_ring, any_ring = v
            letters = "held" if ":letters-" in name else "section"
            table = "ring" if all_ring else "drawn" if not any_ring else "mixed"
            # a step runs from the line feed before a record's left side to the place before the next one
            starts = [i for i in range(len(src)) if src[i][1] == "meeting" and (i == 0 or src[i - 1][1] != "meeting")]
            for i, (ch, kind, lag) in enumerate(src):
                if i not in at[name]:
                    continue
                nat, share, _ = at[name][i]
                if kind == "table":
                    ans[letters].append((nat, share))
                    ans[table].append((nat, share))
            for k, s0 in enumerate(starts):
                a, b = s0 - 1, (starts[k + 1] - 1 if k + 1 < len(starts) else len(src) - 1)
                places = [i for i in range(a, b) if i in at[name]]
                total = sum(at[name][i][0] for i in places)
                slid = sum(at[name][i][0] for i in places if src[i][1] == "slid")
                step_rows.append((total, slid))
                lf = sum(at[name][i][0] for i in range(s0, s0 + 5) if i in at[name])
                left["at its line's first place" if steps[k] == 0 else "inside parentheses"].append(lf)
        for key in ("section", "held", "ring", "drawn", "mixed"):
            if ans[key]:
                n = len(ans[key])
                print(f"  a record's answer, {key + ' letters' if key in ('section', 'held') else 'under a ' + key + ' table' if key != 'mixed' else 'tables mixed'}: {n} places, {sum(a for a, _ in ans[key]) / n:.3f} nats a place, the reader's share {sum(s for _, s in ans[key]) / n:.3f}")
        allans = ans["section"] + ans["held"]
        print(f"  a record's answer, every row: {len(allans)} places, {sum(a for a, _ in allans) / len(allans):.3f} nats a place, the reader's share {sum(s for _, s in allans) / len(allans):.3f}")
        if step_rows:
            t = sum(a for a, _ in step_rows)
            print(f"  a step of a chain: {len(step_rows)} steps, {t / len(step_rows):.3f} nats a step, the run after the value carrying {sum(s for _, s in step_rows) / max(t, 1e-12):.3f} of it")
        for key in ("at its line's first place", "inside parentheses"):
            if left[key]:
                print(f"  a record's left side {key}: {len(left[key])} steps, {sum(left[key]) / len(left[key]):.3f} nats over its five places")


if __name__ == "__main__":
    main()
