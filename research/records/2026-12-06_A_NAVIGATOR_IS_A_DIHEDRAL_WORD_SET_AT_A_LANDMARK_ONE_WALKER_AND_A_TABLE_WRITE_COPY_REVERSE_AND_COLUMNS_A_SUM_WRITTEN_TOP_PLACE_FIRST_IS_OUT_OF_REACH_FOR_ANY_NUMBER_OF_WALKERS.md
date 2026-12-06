# A navigator is a dihedral word set at a landmark: one walker and a table write copy, reverse and columns, and a sum written top place first is out of reach for any number of walkers

[derived; a thread of December 6, a side pass for the PC lead on its three asks about navigators on level 0] Status: answers
asks (1) to (3) of the lead's message. Lean: `HolonicsResearch/HNN/Navigators`. Receipt: `navigators.py` with its output.

A navigator `(t, a, d)`: when unit `t` arrives at place `p` it stands one place on from the last `a` before `p` (from `p`
itself when `a = t` and `d = −1`) and walks one place a tick. The unit it stands on at tick `q` is a source for the unit at
`q + 1`. `N(m, k)` is the class of streams whose next unit is a learned table of the units under `m` navigators and the last
`k` units written.

## 1. What one walker and a table write

- **Copy, reverse and column alignment** are in `N(1, 0)`: the walker reads the source in order (`d = +1` from the line's
  start), in reverse (`t = a`, `d = −1`), or the line above column by column (`t = a = newline`). The receipt simulates all
  three.
- **Bracket close** is in `N(1, k)` only when the brackets to close sit together. It is then reverse with the pair table
  `( ↦ )`. With matched material between them (`( [ ] [ ] … [ ] {`), the second closer's type sits behind a matched block of
  any length. A walker at one place a tick reaches it too late, and the landmark "last `(`" is not "last unmatched". It needs
  a held depth: a stack.
- **Anything that needs two input units a tick** (a sum, the XOR of two lines) needs two walkers. One walker reads one
  unit.

**Positional sum.**

- **Bottom place first** it is in `N(4, 1)` with no held carry. The carry out is one comparison: `1` exactly when the digit
  written is less than its column sum (`carry_is_one_comparison`). So the next digit is
  `(a_i + b_i + [y_(i−1) < a_(i−1) + b_(i−1)]) mod 10`. That uses walkers on `a_i`, `b_i`, `a_(i−1)`, `b_(i−1)` and the last
  unit (`bottom_first_sum_step`; 20,000 random sums, no error). Two walkers suffice if a contact keeps each walker's previous
  unit.
- **Top place first**, as the worlds unfold, it is in no `N(m, k)`. The carry into the top place is decided by the first
  column below whose sum is not nine. No set of fewer than all places determines it (`carry_top_unbounded`). The receipt
  builds two inputs on which all 288 navigators over the 12 units stand on the same unit at the first answer tick. It ends
  both operands with every digit twice, so every landmark is pinned. The sums begin `100…` and `999…`.
- **The geometry.** The carry runs upward, one place a tick at best. A top-first writer runs downward. They are opposite
  walkers and meet once, in the middle, so the carries for the upper half arrive after the writer has passed. Atlas
  `radix.silent-carry-smears-by-places-unwritten` is the measured face of this in her writes of December 2.
- **Ways through.**
  - Write the sum bottom place first.
  - Or write a scratch line, the bottom-first sum (`N(4, 1)`), and read it back with one reversing walker (`N(1, 0)`).

## 2. A navigator is a dihedral word set at a landmark

The read map is `q ↦ d q + b` (`read_compose`). Walking forward is the shift by one a tick, and walking back is the
dilation by `−1`. Together they form the infinite dihedral group; the landmark fixes the translation (`set_at_landmark`).
In `RingMoves` terms the forward walk is the shift, not the clock. The clock is the phase, and a navigator never uses it.
The back walk is the dilation by `−1`, the image of `−I` in the ring's Weil action, which carries Weil's sign.

**Composing two navigators.**

- Walkers in one direction compose to a shift. They keep a constant offset and meet always or never
  (`parallel_walkers_keep_their_offset`).
- Opposite walkers compose to a reflection. They meet at its fixed point, `2q = b₂ − b₁` (`opposite_walkers_meet_iff`).
  That fixed point is a place when the separation is even and an edge when it is odd.
- On a ring of `N` places the meeting is a switch with step two. It opens exactly once a lap when `N` is odd
  (`odd_ring_meets_once`); this is `switch_opens_once` with `a·b` replaced by step two on one ring.
- When `2 ∣ N` the pairs split by parity (`even_ring_splits_by_parity`); this is `switch_never_across_a_common_factor`
  with `g = 2`.
- On the delay rings' 512 places, 256 separations never share a place and 256 meet twice a lap. On 509 places every
  separation meets once (`ring_of_512`, receipt §4).
- **What this asks of the build.** If a meeting is to be a contact, give the rings an odd (prime) length, or count an
  edge crossing as a contact.

## 3. What a walker can save

**The bound.** A navigator saves at most the news its trigger's reach covers. At each covered place it saves at most the
spread of the unit it lands on there (`saving_capped`, from `I(U; Y | C) ≤ H(Y | C)` and `≤ H(U | C)`). Both caps are read
from counts:

- the places within reach after each arrival of `t` that are news peaks, with their news;
- the number `K` of distinct units the walk from `a` in direction `d` lands on at those peaks. Each peak gives at most
  `log K`.

A walk that lands on one unit at every covered peak saves nothing.

**The draw.**

- Draw `t` in proportion to the news its reach covers.
- Then draw `(a, d)` by the spread of what the walk lands on at those peaks.
- Found the navigator when the cap exceeds the table's upkeep.

The cap screens; it does not certify. Conditioning on the standing contacts can raise a saving as well as lower it.

**'=' used colloquially.** The cap reads where `=` actually precedes news, not what `=` means. Colloquial uses of `=` dilute
its covered news, and it then competes with other triggers on the count. No trigger has to assume formal equality.

## Limits

- `N(m, k)` takes navigators as defined in the lead's message, reset at each arrival of their trigger. Walkers that run at
  other speeds, or several copies of one navigator, were not treated.
- The bracket-close claim with matched material between the openers is argued, not proved in Lean.
- The founding cap is an upper bound only.
