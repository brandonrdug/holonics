"""A write keeps a part with the volume of the part's cell in the phase torus of her writer's clocks.

A ruler's receipt (python3 -I write_closure.py; standard library only). Nothing here reads her state: the faces are set by
hand, and the releases are (a) a draw from the face, (b) her writer's own release, each ring's digit taken where its clock's
phase falls on the face's mass (crates/hnn/src/level.rs, `Clocks`, `TURNS`, `Level::release`), (c) the face's top unit.

1. Bits add over a part and the keeping multiplies: under a draw a part of bits B is written whole in 2^-B of writes.
2. A panel's expected whole count is the sum of 2^-B over its parts; the mean of the bits gives a lower figure (Jensen).
3. Her clocks are rotations, so successive phases are tied: where the true digit stands still on the face, the misses of one
   clock come evenly, one every 1/eps places, and a part is kept in 1 - n eps of the streams, never once n eps passes about one.
   Where the true digit moves from place to place the clock release keeps what a draw keeps.
"""
import math

TURNS = [0xD1B54A32D192ED03, 0xABC98388FB8FAC02, 0x8CB92BA72F3D8DD7]
M64 = 1 << 64
STREAMS = 1920


def lcg(seed):
    x = seed
    while True:
        x = (x * 6364136223846793005 + 1442695040888963407) % M64
        yield (x >> 11) / float(1 << 53)


print("1. bits add, the keeping multiplies (a draw from the face, 200000 writes of each part)")
print("   places  bits a place  bits of the part  2^-bits   kept in writes")
rng = lcg(7)
for n, b in [(4, 0.25), (16, 0.0625), (28, 0.05), (47, 0.03), (47, 0.0213), (96, 0.03)]:
    p = 2.0 ** (-b)
    trials = 200000
    kept = 0
    for _ in range(trials):
        ok = True
        for _ in range(n):
            if next(rng) >= p:
                ok = False
                break
        kept += ok
    print(f"   {n:6d}  {b:12.4f}  {n*b:16.3f}  {2.0**(-n*b):7.4f}   {kept/trials:7.4f}")

print()
print("2. a panel of 176 parts: the whole count is the sum of 2^-bits, carried by the cheapest parts")
rng = lcg(11)
# bits of the parts: a few cheap, most dear (an illustration; her own figures are read on the card)
bits = sorted(0.3 + 14.0 * next(rng) ** 0.7 for _ in range(176))
mean = sum(bits) / len(bits)
whole = sum(2.0 ** (-b) for b in bits)
print(f"   mean bits of a part {mean:.2f}; 176 x 2^-mean = {176 * 2.0 ** (-mean):.3f}; sum of 2^-bits = {whole:.2f}")
under = [b for b in bits if b < 1.0]
print(f"   parts under one bit: {len(under)}; they carry {sum(2.0**(-b) for b in under):.2f} of the {whole:.2f}")
print(f"   the same parts with every part's bits lowered by 0.1: whole count {sum(2.0**(-(b-0.1)) for b in bits):.2f};")
moved = [b - 3.0 if b > 8 else b for b in bits]
print(f"   with only the dear parts (over 8 bits) lowered by 3: mean {sum(moved)/176:.2f}, whole count {sum(2.0**(-b) for b in moved):.2f}")

print()
print("3. her writer's clocks on a still digit: one ring, the true digit's mass 1 - eps at one place of the face")
print("   kept = share of the 1920 streams whose n successive phases all fall on the true digit")


def kept_clock(turn, eps, n, lo=0.37):
    # the miss interval [lo, lo + eps) of the phase circle; stream s starts at turn s + 1 and turns once a place
    a, b = int(lo * M64), int((lo + eps) * M64)
    k = 0
    for s in range(STREAMS):
        ph = ((s + 1) * turn) % M64
        ok = True
        for _ in range(n):
            ph = (ph + turn) % M64
            if a <= ph < b:
                ok = False
                break
        k += ok
    return k / STREAMS


for eps in (1 / 32, 1 / 64):
    print(f"   eps = 1/{round(1/eps)}")
    print("   places   draw (1-eps)^n   1 - n eps   clock 1   clock 2   clock 3")
    for n in (8, 16, 24, 32, 40, 48, 64, 96):
        row = [kept_clock(t, eps, n) for t in TURNS]
        print(f"   {n:6d}   {(1-eps)**n:14.3f}   {max(0.0, 1-n*eps):9.3f}   " + "   ".join(f"{r:7.3f}" for r in row))

print()
print("   the gaps between one clock's misses (three lengths at most, Steinhaus), eps = 1/32, over 100000 places")
for i, turn in enumerate(TURNS):
    a, b = int(0.37 * M64), int((0.37 + 1 / 32) * M64)
    ph, last, gaps = turn, None, {}
    for t in range(100000):
        ph = (ph + turn) % M64
        if a <= ph < b:
            if last is not None:
                gaps[t - last] = gaps.get(t - last, 0) + 1
            last = t
    print(f"   clock {i+1}: " + ", ".join(f"{g} places x {c}" for g, c in sorted(gaps.items())))

print()
print("4. the same clocks where the true digit moves: its place on the face set anew at every place of the part")
rng = lcg(23)
eps, trials = 1 / 32, 400
print("   places   draw (1-eps)^n   clock 3, mean over 400 parts")
for n in (16, 32, 48, 96):
    tot = 0.0
    for _ in range(trials):
        los = [next(rng) for _ in range(n)]
        k = 0
        for s in range(0, STREAMS, 8):
            ph = ((s + 1) * TURNS[2]) % M64
            ok = True
            for t in range(n):
                ph = (ph + TURNS[2]) % M64
                x = ph / M64
                if (x - los[t]) % 1.0 < eps:
                    ok = False
                    break
            k += ok
        tot += k / (STREAMS // 8)
    print(f"   {n:6d}   {(1-eps)**n:14.3f}   {tot/trials:10.3f}")
