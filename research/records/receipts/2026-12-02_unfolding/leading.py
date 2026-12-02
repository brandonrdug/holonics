#!/usr/bin/env python3
"""The two-digit products that differ, over the reads: which digit, and by how much (the record §11.8).

usage: leading.py FORMS_WRITTEN...

Each FORMS_WRITTEN is the lead's `write-next` output on a panel of asks; none is in the tree. Prints counts only.
"""
import collections
import sys

NL = "\\n"
diff = collections.Counter()
n = units = 0
for path in sys.argv[1:]:
    for line in open(path):
        name, prompt, written, ref = line.rstrip("\n").split("\t")
        if " * " not in prompt.split(NL)[-1] or written.startswith(ref + NL):
            continue
        her = written.split(NL)[0]
        if len(ref) == 2 and len(her) == 2 and her.isdigit():
            n += 1
            if her[1] == ref[1]:
                units += 1
                diff[int(her[0]) - int(ref[0])] += 1
print(f"two-digit products that differ, written as two digits: {n}; the last digit agrees in {units}")
print("of those, her leading digit less the reference's:", dict(sorted(diff.items())))
