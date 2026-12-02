#!/usr/bin/env python3
"""A2's panel: each ask past a worked chain's first step, with one part of what stands behind it (the record §11.8).

usage: a2_panel.py PANEL_WORKED_ASKS > PANEL_CTX

PANEL_WORKED_ASKS is the lead's panel of the worked chains' asks (name, the chain up to an ask, the reference answer; tab
separated, a line feed written as backslash n). Behind a product record of a later step the chain holds, nearest last, the step
before's product record, its sum record and the state; behind a sum record, the state and its own product record. Each row here
keeps the ask and a part of those lines, so her answer is read with each part alone, with pairs, and with the one step whole.
"""
import sys

NL = "\\n"
for line in open(sys.argv[1]):
    name, prompt, ref = line.rstrip("\n").split("\t")
    k = int(name.rsplit(":a", 1)[1])
    if k < 2:
        continue
    tag = name.split(":", 1)[1]
    lines = prompt.split(NL)
    ask = lines[-1]
    if k % 2 == 0:
        product, total, state = lines[-4], lines[-3], lines[-2]
        parts = {
            "p-bare": [],
            "p-prod": [product],
            "p-sum": [total],
            "p-state": [state],
            "p-prod-sum": [product, total],
            "p-sum-state": [total, state],
            "p-prod-state": [product, state],
            "p-step": [product, total, state],
        }
    else:
        parts = {
            "s-bare": [],
            "s-prod": [lines[-2]],
            "s-state-prod": lines[-3:-1],
            "s-step": lines[-5:-1],
        }
    for part, behind in parts.items():
        print(f"ctx:{part}:{tag}\t{NL.join(behind + [ask])}\t{ref}")
