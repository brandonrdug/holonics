#!/usr/bin/env python3
"""Morphemes as the elements: partials of words cut by counts, located by the frames they can fill.

An exterior instrument beside Athena, built on research/periodic_table.py. Every decision is an integer or rational
comparison; nothing is drawn; no octet is given a meaning.

    python3 research/morpheme_table.py OUT --data DATA [--octets N]

  1. separators: of the octet groups (periodic_table.pool), the one whose octets, used as cuts, leave pieces that recur
     most (tokens a type); an octet is inside words when more than half its occurrences have no separator on either side;
  2. words: maximal runs of octets inside words;
  3. morphemes: a word is cut where the certainty about the next octet halves from one prefix to the next, or the
     certainty about the previous octet halves from one suffix to the next (the machine's own cut, read both ways);
  4. frames: each morpheme in a word sits between a left neighbour (or the word's start) and a right one (or its end);
     morphemes are pooled when every pair in a pool shares more than half its frames' mass;
  5. signatures: the set of right frames a word-initial morpheme takes, and how many morphemes share each set;
  6. substitution: a morpheme replaced by another of its pool, and whether the word made is heard;
  7. factorization: how many ways each word splits into morphemes that recur, as in a ring with or without unique
     factorization;
  8. relabelling: the same counts on the stream under a fixed substitution of the octets.
"""
import argparse
import collections
import json
from fractions import Fraction as F
from pathlib import Path

import periodic_table as P


def octet_groups(stream, price):
    ub = collections.Counter(stream)                # a dict keeps first occurrence: ties fall in the stream's own order
    ids = [b for b, c in ub.items() if c > price]
    lft, rgt = P.profiles(list(stream), ids)
    groups, _ = P.pool(ids, lft, rgt)
    return groups, ub


def segments(stream, cut):
    out, cur = collections.Counter(), bytearray()
    for b in stream:
        if b in cut:
            if cur:
                out[bytes(cur)] += 1
                cur = bytearray()
        else:
            cur.append(b)
    if cur:
        out[bytes(cur)] += 1
    return out


def separators(stream, groups, price):
    """The group of the octet whose two neighbours are most diverse and least tied to each other, weighed by its count:
    count x (shared mass of the neighbours' joint law with the product of their margins) x (1 - collision mass on the
    left) x (1 - collision mass on the right). A word's end does not foretell the next word's beginning."""
    joint = collections.defaultdict(collections.Counter)
    for i in range(1, len(stream) - 1):
        joint[stream[i]][(stream[i - 1], stream[i + 1])] += 1
    best = None
    for x, j in joint.items():
        n = sum(j.values())
        if n <= price:
            continue
        L, R = collections.Counter(), collections.Counter()
        for (l, r), v in j.items():
            L[l] += v
            R[r] += v
        tied = F(sum(min(v * n, L[l] * R[r]) for (l, r), v in j.items()), n * n)
        dl = F(sum(v * v for v in L.values()), n * n)
        dr = F(sum(v * v for v in R.values()), n * n)
        score = n * tied * (1 - dl) * (1 - dr)
        if best is None or score > best[0]:
            best = (score, x)
    return next(set(g) for g in groups if best[1] in g)


def inside(stream, sep, price):
    """Octets more than half of whose occurrences have no separator on either side."""
    seen, ok = collections.Counter(), collections.Counter()
    for i in range(1, len(stream) - 1):
        b = stream[i]
        if b in sep:
            continue
        seen[b] += 1
        if stream[i - 1] not in sep and stream[i + 1] not in sep:
            ok[b] += 1
    return {b for b, n in seen.items() if n > price and 2 * ok[b] > n}


def words(stream, inner):
    out, cur = collections.Counter(), bytearray()
    for b in stream:
        if b in inner:
            cur.append(b)
        elif cur:
            out[bytes(cur)] += 1
            cur = bytearray()
    if cur:
        out[bytes(cur)] += 1
    return out


END = 256


def certainties(vocab):
    """For every prefix, its count and its most common continuation's count (the word's end counts as one); the same for
    every suffix and its most common predecessor."""
    nxt = collections.defaultdict(collections.Counter)
    prv = collections.defaultdict(collections.Counter)
    for w, k in vocab.items():
        for i in range(len(w) + 1):
            nxt[w[:i]][w[i] if i < len(w) else END] += k
            prv[w[len(w) - i:]][w[len(w) - i - 1] if i < len(w) else END] += k
    fwd = {p: (max(c.values()), sum(c.values())) for p, c in nxt.items()}
    bwd = {s: (max(c.values()), sum(c.values())) for s, c in prv.items()}
    return fwd, bwd


def halves(a, b):
    """True when certainty a = (top, total) is below half of certainty b."""
    return 2 * a[0] * b[1] < b[0] * a[1]


def cuts(w, fwd, bwd):
    out = set()
    for i in range(1, len(w)):
        if halves(fwd[w[:i]], fwd[w[:i - 1]]):
            out.add(i)
        if i + 1 <= len(w) and halves(bwd[w[i:]], bwd[w[i + 1:]]):
            out.add(i)
    return sorted(out)


def split(w, cs):
    edges = [0] + cs + [len(w)]
    return tuple(w[a:b] for a, b in zip(edges, edges[1:]))


def morphemes(vocab):
    fwd, bwd = certainties(vocab)
    seg = {w: split(w, cuts(w, fwd, bwd)) for w in vocab}
    types = collections.Counter(m for parts in seg.values() for m in set(parts))
    # a piece heard in one word type alone is no element: join it to the smaller neighbour until every piece recurs
    for w, parts in seg.items():
        parts = list(parts)
        while len(parts) > 1:
            lone = [i for i, m in enumerate(parts) if types[m] < 2]
            if not lone:
                break
            i = lone[0]
            j = i - 1 if i == len(parts) - 1 or (i > 0 and len(parts[i - 1]) <= len(parts[i + 1])) else i + 1
            a, b = min(i, j), max(i, j)
            parts[a:b + 1] = [parts[a] + parts[b]]
        seg[w] = tuple(parts)
    return seg


def network(vocab, seg):
    """The bipartite network of a word's parts: each morpheme's profile is the morphemes it joins inside words, on its
    left ('L', x) and on its right ('R', y), weighed by the words' counts. A word's start and end are not partners."""
    prof = collections.defaultdict(collections.Counter)
    for w, k in vocab.items():
        parts = seg[w]
        for j, m in enumerate(parts):
            if j:
                prof[m][("L", parts[j - 1])] += k
            if j + 1 < len(parts):
                prof[m][("R", parts[j + 1])] += k
    return prof


def positions(vocab, seg):
    pos = collections.defaultdict(collections.Counter)
    mass = collections.Counter()
    for w, k in vocab.items():
        parts = seg[w]
        for j, m in enumerate(parts):
            pos[m]["whole" if len(parts) == 1 else "first" if j == 0 else "last" if j == len(parts) - 1 else "inner"] += k
            mass[m] += k
    return pos, mass


def place(pos):
    tot = sum(pos.values())
    for p in ("whole", "first", "last", "inner"):
        if 2 * pos[p] > tot:
            return p
    return "mixed"


def show(m):
    return P.spell(m) if isinstance(m, bytes) else str(m)


def factorizations(w, inventory, cap=3):
    """How many ways w splits into members of the inventory (counted to cap)."""
    ways = [0] * (len(w) + 1)
    ways[0] = 1
    for i in range(1, len(w) + 1):
        for j in range(i):
            if ways[j] and w[j:i] in inventory:
                ways[i] = min(cap, ways[i] + ways[j])
    return ways[len(w)]


def table(name, stream, rep, num, top=300):
    price = len(stream).bit_length()
    head = stream[:1 << 18]                     # the octet groups and the separators are read on the first 256 KiB
    groups, ub = octet_groups(head, len(head).bit_length())
    sep = separators(head, groups, len(head).bit_length())
    inner = set(range(256)) - sep               # a word is what lies between separators
    vocab = words(stream, inner)
    seg = morphemes(vocab)
    pos, mass = positions(vocab, seg)
    tokens = sum(vocab.values())
    multi = sum(k for w, k in vocab.items() if len(seg[w]) > 1)
    inventory = set(mass)
    rep.append(f"\n## {name}\n\nSeparators found: `{''.join(P.glyph(b) for b in sorted(sep))}`; octets inside words: "
               f"{len(inner)}. {tokens} word tokens of {len(vocab)} types; {len(inventory)} morphemes; "
               f"{dec(F(multi, tokens))} of the tokens split into two or more.")
    prof = network(vocab, seg)
    first = {}
    for w in vocab:                                 # first occurrence, an order a relabelling keeps
        for m in seg[w]:
            first.setdefault(m, len(first))
    ids = sorted(prof, key=lambda m: (-mass[m], first[m]))[:top]
    pools, _ = P.pool(ids, prof, prof)        # one profile read on both hands: its shared mass with another's
    pools.sort(key=lambda g: -sum(mass[m] for m in g))
    member_of = {m: i for i, g in enumerate(pools) for m in g}

    def frame(f):
        side, x = f
        return ("…" + show(x)) if side == "L" else (show(x) + "…")
    rep.append("\n| Pool (interchangeable morphemes, most used first) | Morphemes | Mass | Place in the word | "
               "Commonest partners on the left | Commonest partners on the right |\n| --- | ---: | ---: | --- | --- | --- |")
    shown = 0
    for g in pools:
        if len(g) < 2:
            continue
        L = sum((collections.Counter({f: v for f, v in prof[m].items() if f[0] == "L"}) for m in g), collections.Counter())
        R = sum((collections.Counter({f: v for f, v in prof[m].items() if f[0] == "R"}) for m in g), collections.Counter())
        places = collections.Counter(place(pos[m]) for m in g).most_common(1)[0][0]
        mem = " · ".join(show(m) for m in sorted(g, key=lambda m: (-mass[m], m))[:10])
        rep.append(f"| `{mem}` | {len(g)} | {sum(mass[m] for m in g)} | {places} | " +
                   ", ".join(f"`{frame(f)}`" for f, _ in L.most_common(4)) + " | " +
                   ", ".join(f"`{frame(f)}`" for f, _ in R.most_common(4)) + " |")
        shown += 1
        if shown >= 16:
            break
    # signatures: the right frames each word-initial morpheme takes
    sig = collections.Counter()
    sig_members = collections.defaultdict(list)
    ends = collections.defaultdict(set)
    for w in vocab:
        parts = seg[w]
        ends[parts[0]].add(b"".join(parts[1:]) if len(parts) > 1 else b"$")
    for m in mass:
        if pos[m]["first"] + pos[m]["whole"] == 0:
            continue
        frame_set = tuple(sorted(show(f) if f != b"$" else "∅" for f in ends[m]))
        if len(frame_set) >= 2:
            sig[frame_set] += 1
            sig_members[frame_set].append(m)
    rep.append("\n| Signature (endings a beginning takes) | Beginnings that take exactly these | Examples |\n"
               "| --- | ---: | --- |")
    for s, c in sorted(sig.items(), key=lambda t: (-t[1], t[0]))[:10]:
        ex = " · ".join(show(m) for m in sorted(sig_members[s], key=lambda m: (-mass[m], m))[:6])
        rep.append(f"| {{{', '.join(s)}}} | {c} | `{ex}` |")
    # substitution closure: inside the pool against a pool of the same place
    heard = set(vocab)
    tried = hit = tried_out = hit_out = 0
    common = [w for w, _ in sorted(vocab.items(), key=lambda t: (-t[1], t[0]))[:3000]]
    for w in common:
        parts = seg[w]
        if len(parts) < 2:
            continue
        for j, m in enumerate(parts):
            if m not in member_of:
                continue
            g = pools[member_of[m]]
            same = [x for x in g if x != m]
            if not same:
                continue
            here = place(pos[m])
            other = next((h for h in pools[member_of[m] + 1:] + pools[:member_of[m]]
                          if len(h) > 1 and place(pos[h[0]]) == here), None)
            for x in same[:8]:
                tried += 1
                hit += b"".join(parts[:j] + (x,) + parts[j + 1:]) in heard
            for x in (other or [])[:min(8, len(same))]:
                tried_out += 1
                hit_out += b"".join(parts[:j] + (x,) + parts[j + 1:]) in heard
    rep.append(f"\nSubstitution: a morpheme replaced by another of its pool makes a word that is heard "
               f"{hit} times in {tried} ({dec(F(hit, tried)) if tried else '-'}); replaced by a morpheme of another "
               f"pool of the same place, {hit_out} in {tried_out} "
               f"({dec(F(hit_out, tried_out)) if tried_out else '-'}).")
    # factorization
    in_types = collections.Counter(m for w in vocab for m in set(seg[w]))
    recurring = {m for m in inventory if in_types[m] >= 2}
    fact = collections.Counter()
    examples = []
    for w, k in vocab.items():
        n = factorizations(w, recurring)
        fact[n] += k
        if n >= 2 and len(examples) < 8 and k >= 3 and len(w) >= 6:
            examples.append(w)
    rep.append(f"\nFactorization into recurring morphemes, by word tokens: none {dec(F(fact[0], tokens))}, exactly one "
               f"{dec(F(fact[1], tokens))}, two or more {dec(F(fact[2] + fact[3], tokens))}. Words with more than one: " +
               ", ".join(f"`{P.spell(w)}`" for w in examples) + ".")
    num[name] = {"separators": [P.glyph(b) for b in sorted(sep)], "tokens": tokens, "types": len(vocab),
                 "morphemes": len(inventory), "multi": str(F(multi, tokens)),
                 "pools": [[show(m) for m in g] for g in pools if len(g) > 1][:40],
                 "substitution": [hit, tried, hit_out, tried_out],
                 "factorization": {k: v for k, v in fact.items()}}
    return {"tokens": tokens, "types": len(vocab), "morphemes": len(inventory),
            "pool_sizes": sorted(len(g) for g in pools), "signatures": sorted(sig.values()),
            "lex": {m: mass[m] for m in inventory}}


def dec(x, places=3):
    return P.dec(x, places)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("out", type=Path)
    ap.add_argument("--data", type=Path, required=True)
    ap.add_argument("--octets", type=int, default=1 << 20)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    S = P.streams(args.data, args.octets)
    rep, num, summary = [f"# Morphemes as elements\n\nStreams of at most {args.octets} octets."], {}, {}
    for name in ("speech", "prose", "math", "python"):
        summary[name] = table(name, S[name], rep, num)
    # relabelling: the same counts under a fixed substitution of the octets
    sub = bytes(P.SIGMA[b] for b in S["speech"])
    shadow = table("speech, relabelled", sub, [], {})
    same = all(shadow[k] == summary["speech"][k] for k in ("tokens", "types", "morphemes", "pool_sizes", "signatures"))
    rep.append(f"\n## Relabelling\n\nUnder the substitution x ↦ 167x + 89 mod 256, the speech stream gives the same "
               f"word tokens, types, morphemes, pool sizes and signature sizes: {'yes' if same else 'no'}.")
    # shared morphemes between the English streams, letters folded to one case by the judge only
    fold = lambda m: bytes(b | 32 if 65 <= b <= 90 else b for b in m)
    rep.append("\n## Shared elements\n\nThe share of each row's morpheme tokens whose morpheme (letters folded to one "
               "case by the judge) is also a morpheme of the column's stream:\n\n| | speech | prose | math | python |\n"
               "| --- | ---: | ---: | ---: | ---: |")
    for a in ("speech", "prose", "math", "python"):
        row = []
        for b in ("speech", "prose", "math", "python"):
            mine = summary[a]["lex"]
            theirs = {fold(m) for m in summary[b]["lex"]}
            tot = sum(mine.values())
            row.append(dec(F(sum(v for m, v in mine.items() if fold(m) in theirs), tot)))
        rep.append(f"| {a} | " + " | ".join(row) + " |")
    num["relabelling_same"] = same
    (args.out / "report.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "numbers.json").write_text(json.dumps(num, indent=1, default=str), encoding="utf-8")
    print("\n".join(rep))


if __name__ == "__main__":
    main()
