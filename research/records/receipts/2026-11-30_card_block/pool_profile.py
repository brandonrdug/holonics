"""A ruler over a profiled run's pool lines (FIELD_PROFILE_POOL, _POOLP, _POOLFREED, _SPLIT, FIELD_CARD, _BLOCK): the takes by what
served them, the allocations by whether the budget was passed at the take, by the take's line and by its size, and the octets
allocated and freed a section. Numbers only; it reads no text of a passage.

usage: python3 -I pool_profile.py PROFILE_LOG SECTIONS
"""
import collections
import sys

GIB = 2 ** 30
BANDS = (("under 1 MiB", 2 ** 20), ("1 to 16 MiB", 2 ** 24), ("16 to 64 MiB", 2 ** 26), ("64 to 256 MiB", 2 ** 28), ("256 MiB and over", None))


def band(octets):
    return next(name for name, top in BANDS if top is None or octets < top)


def words(line):
    return dict(w.split("=", 1) for w in line.split()[1:] if "=" in w)


def main(path, sections):
    hits = misses = frees = freed = longer = allocated = 0
    by_band = collections.defaultdict(lambda: [0, 0])
    by_line = collections.defaultdict(lambda: [0, 0, 0, 0])
    pressed = unpressed = 0
    freed_band = collections.Counter()
    extra = []
    for line in open(path):
        head = line.split(" ", 1)[0]
        if head == "FIELD_PROFILE_POOL":
            w = words(line)
            c, h, m, s = int(w["class_octets"]), int(w["hits"]), int(w["misses"]), int(w["served_longer"])
            hits, misses, longer = hits + h, misses + m, longer + s
            frees, freed, allocated = frees + int(w["frees"]), freed + int(w["freed_octets"]), allocated + m * c
            by_band[band(c)][0] += h + s
            by_band[band(c)][1] += m
        elif head == "FIELD_PROFILE_POOLP":
            w = words(line)
            n, c = int(w["allocations"]), int(w["class_octets"])
            if int(w["mean_over_budget"]) == 0:
                unpressed += n
            else:
                pressed += n
            slot = by_line[int(w["line"])]
            slot[0] += n
            slot[1] += n if int(w["mean_over_budget"]) == 0 else 0
            slot[2] += n * c
            slot[3] += n * int(w["mean_kept"])
        elif head == "FIELD_PROFILE_POOLFREED":
            w = words(line)
            freed_band[band(int(w["class_octets"]))] += int(w["frees"])
        elif head in ("FIELD_PROFILE_SPLIT", "FIELD_PROFILE_POOLPEAK", "FIELD_PROFILE_BLOCK") or line.startswith("FIELD_CARD "):
            extra.append(" ".join(f"{k}={v}" for k, v in words(line).items() if k != "card"))
    takes = hits + misses + longer
    print(f"sections {sections}")
    print(f"takes {takes} ({takes / sections:.0f} a section): a kept buffer of the class {hits}, a longer kept buffer {longer}, allocated {misses} ({misses / sections:.1f} a section)")
    print(f"frees {frees} ({frees / sections:.1f} a section); allocated {allocated / GIB:.1f} GiB ({allocated / GIB / sections:.2f} a section), freed {freed / GIB:.1f} GiB ({freed / GIB / sections:.2f} a section)")
    print(f"allocations at a take that passed the budget {pressed}, at one that did not {unpressed}")
    print("by size: served from kept, allocated, kept buffers freed")
    for name, _ in BANDS:
        print(f"  {name:17} {by_band[name][0]:7} {by_band[name][1]:6} {freed_band[name]:6}")
    print("by the take's line, the twelve that allocate most: allocations, of them under the budget, GiB allocated, mean GiB kept at the take")
    for line, (n, free, octets, kept) in sorted(by_line.items(), key=lambda kv: -kv[1][0])[:12]:
        print(f"  line {line:5} {n:5} {free:5} {octets / GIB:7.2f} {kept / max(n, 1) / GIB:6.2f}")
    for e in extra:
        print(e)


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]))
