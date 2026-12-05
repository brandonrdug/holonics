# Where twenty-four comes from: four axes each crossed once, two pairs of directions, and the radix where every boost is a turn

[derived, proved and measured; a thread of December 5, after the numbers of an embedded surface on the fourfold] Status:
where the fixed numbers `24`, `6` and `12` of the fourfold come from as counts of counts, how translation keeps them and
dilation multiplies them, and how the same counts read in the radices `2`, `3`, `5`, `7` and `24`. Lean:
`HolonicsResearch/Geometry/AxesAndShells`. Receipt: `prime_shells.py` with its output, a sieve to ten million written from
scratch.

## 1. `24 = 4!` is four axes, each crossed once

On a product of four elliptic curves the polarization is the sum of the four axis classes, `Θ = a + b + c + d`, and each axis
class squares to zero: an axis is crossed once. Distributivity expands `Θ⁴` into `4⁴ = 256` words. Every word that crosses an
axis twice vanishes, and commutativity collapses the `24` orderings of the four crossings into one point:
`(a + b + c + d)⁴ = 24·abcd` (`four_axes_each_once`).

So `Θ⁴ = 4!` uses all three laws:

- distributivity, to expand;
- the vanishing square (a shell visited once);
- commutativity, to fold the orderings.

Every principally polarized fourfold deforms to such a product, and an intersection number does not move under deformation
(from training). So `24` holds on the general fourfold.

**The same count grouped as two pairs.** Group the axes as two pairs:

- `(a + b)² = 2ab` and `(a + b)³ = 0` (`pair_of_axes`);
- for `A³ = B³ = 0`, `(A + B)⁴ = 6·A²B²` (`two_pairs`);
- so `6·(2ab)·(2cd) = 24·abcd` (`two_pairs_is_four_axes`), and `C(4, 2)·2!·2! = 4!` (`choose_times_factorials`).

Associativity of the grouping is the factorization `C(4, 2)·2!·2!`. **The `6` of `[S]² = 6w²` is `C(4, 2)`**: the ways to split
four directions into the two a surface spans and the two its pushed copy spans. The `2!·2!` is absorbed by the minimal class
`Θ²/2!`.

## 2. Translation keeps the counts, dilation multiplies them

- **Translation.** It moves every point alike, so it keeps every intersection number: four translated thetas meet in `24`
  points wherever they sit.
- **Dilation.** Multiplication by `k` pulls `Θ` back to `k²Θ` (from training). It covers each point `k⁸` times
  (`dilation_shell`): eight real directions, each wrapped `k` times, a frequency raised to the dimension. For a prime `p`,
  the points of exact order `p` form a shell of `p⁸ − 1` (`prime_shell`).

Areas and volumes are invariant under the shift and scaled under the boost. That is the turn/boost split of the ring's moves,
on the fourfold.

## 3. Twenty-four is the radix where every boost is a turn

- **Every unit is its own inverse modulo `24`** (`every_unit_turns_at_24`). For `1 ≤ n ≤ 100`, this holds exactly when
  `n ∣ 24` (`radix_of_turns`). So every prime above three squares to `1` modulo `24` (`prime_square_color`).
- **Two and three are turn-only primes.** Their unit groups, modulo `8` and modulo `3`, are made of turns.
- **From five on, each prime brings a wheel** (`two_is_not_a_turn`). For a prime `p ≥ 5`, the dilation by `2` is not a turn,
  and the units modulo `p` form a wheel of `p − 1` colors whose generator is a boost of order `p − 1`.

Each prime is its own axis in this sense: a chart with its own colors.

## 4. The shells of the primes in radices 2, 3, 5, 7 and 24 (receipt)

The shells are `[b^x, b^(x+1))`, with primes to `10⁷`.

**Every shell past `2657` sits well inside the band the Riemann hypothesis allows.** Schoenfeld's band at the shell's end is
`√x·log x/(8π)`, valid from `2657`. The largest departure from `li` is about a fifth of it (radix 3, shell `[3⁸, 3⁹)`: `−12`
against `55`). At the top the share falls: radix 2, shell `[2²², 2²³)`: `−82` against `1837`.

**The deficit is the prime powers: counts of counts.** Primes fall below `li` in 30 of 32 shells with at least 100 primes. The
mean departure is `−18`, `−24`, `−38` and `−43` primes per shell in radices 2, 3, 5 and 7. Riemann's
`R(x) = Σ μ(n)/n·li(x^(1/n))` takes out the prime squares, cubes and higher powers, the primes counted again. Against `R`, 19
of 32 shells fall below, with mean departures `−1.2`, `−1.6`, `+2.4` and `−4.4`. What remains is the oscillation the zeros
carry.

**The colors fill evenly, with the non-square colors ahead.** This is the same squares again: a prime crossed twice lands on
a square color, so the primes alone lean away from the squares.

| radix | colors | non-square colors ahead |
|---|---|---|
| 3 | 2 | 7 of 11 shells (2 even, 2 behind) |
| 5 | 4 | 8 of 8 |
| 7 | 6 | 7 of 7 |
| 24 | 8 | every prime square lands on color 1, and color 1 holds the fewest primes (82,887 against 83,047 to 83,167) |

**Gaps do not see the radix.** The largest gap in a shell is `0.31` to `0.70` times `log²` of its end, in every radix. The
radix chooses the shells and the colors; the gaps belong to the primes.

## 5. What it gives

- **The fourfold's numbers.** The fixed numbers of an embedded surface (`Hodge/TwistChord`) are counts of orderings (`24`),
  of groupings (`6`) and of turns around a fan (`12`, Noether's, the record of the twist path). A radix that is not ten reads
  them directly.
- **The prime shells.** Primes in any radix's shells are `li` less the prime powers counted again, up to the zeros'
  oscillation. Each prime radix adds a wheel of colors, filled evenly except for the squares' lean.

## Limits

- `radix_of_turns` is checked for `n ≤ 100`; the full statement (`n ∣ 24` exactly) is standard and owned by
  `Mathematics/PartitionWheel` for the unit group of `24`.
- The shells reach `10⁷`. The color lead is counted, not tested against the Rubinstein–Sarnak densities.
- Deformation invariance and `[k]*Θ ≡ k²Θ` are cited from training.
