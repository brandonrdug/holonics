"""Values in a fixed order, for the builders and checks that need many cases: nothing here is drawn.

Each range of n values keeps its own rotor, which turns by a stride s: the first whole number from ⌊n/φ⌋ up that is coprime to n, a
generator of the n residues, so a lap visits every value once and the values of a lap lie evenly spread (the three-gap theorem). The j-th ask
of a range of n gives (origin + j)·s mod n; a walk made with origin k starts every rotor k turns on, so the k-th record of a builder
can be made apart from the others and still be the same values. The stride is found by integer arithmetic alone.
`order(n, lap)` lays a whole lap out at once; lap k turns by a stride of its own, so the passes of a builder over one set read
it in different orders and no value is followed by the same value in two of them (until every generator has had a lap).

A record of several parts is one ask of the whole space, read as mixed-radix digits, the first part the most significant (`digits`):
a lap meets each combination of the parts once, and the first part moves by about n/φ of its range from one ask to the next, as a
range of its own would. Read least first, the parts would turn by s mod their radices' product, which can be a slow count (one
less at each ask, where s is one short of a multiple). Asked part by part, two rotors of one range would turn in step and pair
their values (the j-th of one always beside the j-th of the other).

`taken(i, share, of)` takes `share` of every `of` items in a row, spread evenly (the Euclidean rhythm, Bresenham's line): the i-th
is taken where ⌊(i + 1)·share / of⌋ passes ⌊i·share / of⌋, so a held share is a count over the items' own order, never a key.
`dealt(piles)` deals one item of each pile in turn, the piles in their order and each pile's items in theirs (a round robin), so a
prefix of the deal holds every pile alike.
"""
from itertools import zip_longest
from math import gcd, isqrt


def golden(m):
    """⌊m/φ⌋, φ the golden ratio, by integers alone: m/φ = (√(5m²) − m)/2."""
    return (isqrt(5 * m * m) - m) // 2


def stride(n, lap=0):
    """The generator of the n residues that lap `lap` turns by. Lap k looks from ⌊(k+1)·n/φ⌋ mod n up and round for the first
    generator no earlier lap took, so the laps' strides stand apart as the multiples of 1/φ do (the three-gap theorem again), two
    laps follow each value by different values, and once every generator has had a lap the first comes again. Lap 0 turns by the
    first generator from ⌊n/φ⌋ up."""
    took = set()
    for k in range(lap + 1):
        start, s = golden((k + 1) * n) % n, None
        for c in range(start, start + n):
            if gcd(c % n, n) == 1 and c % n not in took:
                s = c % n
                break
        if s is None:
            took.clear()
            return stride(n, lap - k)
        took.add(s)
    return s


class Walk:
    def __init__(self, origin=0):
        self.origin, self.turns, self.strides = origin, {}, {}

    def below(self, n):
        """The next value of the rotor of 0..n-1."""
        if n < 1:
            raise ValueError("a range holds a value")
        j = self.turns.get(n, 0)
        self.turns[n] = j + 1
        s = self.strides.get(n)
        if s is None:
            s = self.strides[n] = stride(n)
        return (self.origin + j) * s % n

    def between(self, low, high):
        """The next value of low..high-1."""
        return low + self.below(high - low)

    def among(self, seq):
        return seq[self.below(len(seq))]

    def bits(self, k):
        return self.below(1 << k)

    def digits(self, radices):
        """One ask of the product of the radices, its digits the most significant first."""
        n = 1
        for r in radices:
            n *= r
        k, out = self.below(n), []
        for r in radices:
            n //= r
            out.append(k // n)
            k %= n
        return out

    def order(self, n, lap=0):
        """0..n-1 laid out a stride apart (the lap-th stride): every value once."""
        s = stride(n, lap)
        return [j * s % n for j in range(n)]

    def ordered(self, seq, lap=0):
        return [seq[j] for j in self.order(len(seq), lap)]


def taken(i, share, of):
    """Whether the i-th item is among `share` of every `of`, spread evenly."""
    return (i + 1) * share // of > i * share // of


def dealt(piles):
    """One item of each pile in turn, while any pile holds one."""
    past = object()
    return [x for turn in zip_longest(*piles, fillvalue=past) for x in turn if x is not past]
