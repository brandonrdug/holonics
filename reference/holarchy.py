#!/usr/bin/env python3
"""The holarchy's reference arithmetic: the lines `build/holarchy` must print, derived from Python's integers (docs/THE_LAW.md).

Levels of the medium (reference/simplex.py), each hearing the units of the level below. A unit of a level ends where that level's
certainty halves: the most the wave gives one port before a symbol is below half of what it gave before the last. Writing: the top
level deals a unit, and each level below spells it, following its parts without learning.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from simplex import Medium  # noqa: E402


class Level:
    def __init__(self):
        self.m = Medium()
        self.parent, self.sym, self.child, self.unit = [None], [None], [{}], [None]   # node 0: the empty run
        self.unit_node = []
        self.at = self.held = self.cuts = 0

    def node_past(self, at, sym):
        if sym not in self.child[at]:
            self.child[at][sym] = len(self.parent)
            self.parent.append(at), self.sym.append(sym), self.child.append({}), self.unit.append(None)
        return self.child[at][sym]

    def unit_of(self):
        if self.unit[self.at] is None:
            self.unit[self.at] = len(self.unit_node)
            self.unit_node.append(self.at)
        return self.unit[self.at]

    def spell(self, u):
        out, at = [], self.unit_node[u]
        while at:
            out.append(self.sym[at])
            at = self.parent[at]
        return out[::-1]


class Holarchy:
    def __init__(self, levels):
        self.lv = [Level() for _ in range(max(levels, 1))]

    def hear(self, sym, k=0):
        L = self.lv[k]
        L.m.step(sym)
        mx = max(L.m.flow_now) if L.m.flow_now else 0
        if L.at and mx < L.held - (L.held >> 1):
            u = L.unit_of()
            L.at = 0
            L.cuts += 1
            if k + 1 < len(self.lv):
                self.hear(u, k + 1)
        L.at = L.node_past(L.at, sym)
        L.held = mx

    def close(self):
        for k in range(len(self.lv) - 1):
            L = self.lv[k]
            if not L.at:
                continue
            u = L.unit_of()
            L.at = L.held = 0
            L.cuts += 1
            self.hear(u, k + 1)

    def spell_down(self, k, u):
        out = []
        for part in self.lv[k].spell(u):
            self.lv[k].m.follow(part)
            out += [part] if k == 0 else self.spell_down(k - 1, part)
        return out

    def write(self):
        top = len(self.lv) - 1
        while top and not self.lv[top].m.port_sym:
            top -= 1
        u = self.lv[top].m.step(None)
        if u is None:
            return []
        return [u] if top == 0 else self.spell_down(top - 1, u)


SUBJECT, VERB, OBJECT = ["the cat", "the dog", "a bird", "my aunt"], ["saw", "fed", "met", "heard"], ["the fox.", "a cow.", "her son.", "the king."]


def lap(m):
    """The 64 sentences, the j-th taken at j = i m modulo 64, so no lap repeats another's order."""
    return " ".join(f"{SUBJECT[j % 4]} {VERB[j // 4 % 4]} {OBJECT[j // 16 % 4]}" for j in (i * m % 64 for i in range(64))) + " "


def world():
    h = Holarchy(2)
    text = lap(37) + lap(21) + lap(13)
    for ch in text:
        h.hear(ord(ch))
    shown = []
    for unheard in ["the dog heard a cow. ", "my aunt fed the king. "]:
        line = ""
        for ch in unheard:
            before = h.lv[0].cuts
            h.hear(ord(ch))
            line += ("|" if h.lv[0].cuts > before else "") + ch
        shown.append(line)
    print(f"units heard={len(text)} L0_units={len(h.lv[0].unit_node)} L1_symbols={len(h.lv[1].m.port_sym)} "
          f"L1_units={len(h.lv[1].unit_node)} cuts='{shown[0]}' '{shown[1]}'")
    for L in h.lv:
        L.m.reset_wave()
        L.at = L.held = 0
    for ch in "the dog ":
        h.hear(ord(ch))
    h.close()
    wrote = []
    while len(wrote) < 120:
        w = h.write()
        if not w:
            break
        wrote += w
    print(f"write prompt='the dog ' wrote='{''.join(chr(c) for c in wrote[:120])}'")


if __name__ == "__main__":
    world()
