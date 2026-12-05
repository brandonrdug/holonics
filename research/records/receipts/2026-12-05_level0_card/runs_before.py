import sys, re
# Per arm: for every text row of the persistence panel at every checkpoint, the characters she wrote before her first octet that is
# no text (past 0x7F, or a control but tab/newline/return). The WRITE line shows newline as ⏎ and tab as ⇥.
def run_len(s):
    n = 0
    for ch in s:
        if ch in "⏎⇥" or (0x20 <= ord(ch) < 0x7F):
            n += 1
        else:
            break
    return n
TEXT = ("books", "code", "logic", "science", "theory", "web", "wikidata", "acts")
for path in sys.argv[1:]:
    rows = []  # (checkpoint index, panel, run)
    seen = {}
    for line in open(path, encoding="utf-8", errors="replace"):
        if not line.startswith("WRITE persist:"):
            continue
        tag, rest = line[6:].split(" ", 1)
        if not rest.startswith("SHE WROTE "):
            continue
        txt = rest[len("SHE WROTE "):].rstrip("\n")
        slice_ = tag.split(":")[1]
        seen[tag] = seen.get(tag, 0) + 1
        if slice_ in TEXT:
            rows.append((seen[tag], tag, run_len(txt), len(txt)))
    by_ck = {}
    for ck, tag, r, L in rows:
        by_ck.setdefault(ck, []).append(r)
    print(path.split("/")[-1], " ".join(f"{ck*250}:{sum(v)/len(v):.0f}" for ck, v in sorted(by_ck.items())))
    last = max(by_ck)
    print("   last:", " ".join(f"{tag.split(':')[1]}={r}" for ck, tag, r, L in rows if ck == last))
    # mean over the last four checkpoints (laps 2000..2750), every row
    tail = [r for ck, tag, r, L in rows if ck >= last - 3]
    print(f"   laps 2000-2750 mean {sum(tail)/len(tail):.1f} over {len(tail)} writes; median {sorted(tail)[len(tail)//2]}")
