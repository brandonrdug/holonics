# A formula pays the square of its cut contacts, depth adds under composition, and the tower's price per level has a limit that parity meets at twice its logarithm

[proved-standard, every statement in Lean; a thread of December 5, landmark 3 of the plan for the five statements] Status: steps
3b and 3c of landmark 3 in one Lean module (`HolonicsResearch/Computation/FormulaPrice`); gate 4 passed; no `sorry`, no axiom.
Step 3a (the game of Karchmer and Wigderson) is not built here. Step 3d is derived in §3 from sources read on December 5. §4
corrects one sentence of the plan.

## 1. What was asked and what stands

The plan for the five statements puts P against NP at formulas: the depth of `f` composed with `g` is near the sum of their depths
(Karchmer, Raz and Wigderson). Its candidate price is the regularized depth, the limit over `k` of the depth of `f` composed with
itself `k` times, divided by `k`. Landmark 3 asked first for the composition's upper half and the limit's existence (3b) and for
the first price, Khrapchenko's, with parity's `n²` (3c). Both stand, and the two meet: parity's limit price is at least
`2·log₂ n`, and for two inputs it equals the price, two.

A formula reads two-valued inputs through literals (`x_i = c`) joined by two-input conjunctions and disjunctions. Its leaves are
its price in reads, its depth the longest chain. A contact across the cut between a set `A` of accepted inputs and a set `B` of
rejected ones is a pair `(a, b) ∈ A × B` that one place tells apart.

## 2. The statements

| Step | Statement | Lean |
|---|---|---|
| 3c | `E(A, B)² ≤ L·|A|·|B|`: a literal holds at most one contact per input on either side; a conjunction splits the rejected side and a disjunction the accepted side, and the contacts add while the leaves add (Cauchy and Schwarz in whole numbers). | `lit_contacts_le`, `sq_add_le`, `khrapchenko` |
| 3c | Parity of `n ≥ 1` inputs: every odd input touches `n` even ones, the halves are equal, so `E = n·|A|` and the price is at least `n²` leaves, depth at least `2·log₂ n`. | `contacts_parity`, `card_odd_eq_card_even`, `parity_price`, `parity_depth` |
| 3b | Rewiring, turning around (De Morgan) and putting a formula in place of each literal keep depth, and a block composition of formulas has depth at most the sum. Every function of a nonempty finite set of inputs has a formula. The depth price (the least depth) of a composition is at most the sum of the prices. | `depth_map`, `eval_neg`, `depth_subst`, `depth_compose`, `exists_formula`, `depthPrice_compose` |
| 3b | The tower of `F`: `F` read on `k` levels of blocks, an input addressed by its row of `k` digits. The tower of height `k + l` is the tower of height `k` read on towers of height `l`; so the tower's price is subadditive, its price per level tends to a limit (Fekete's lemma, Mathlib), and the limit is at most the price of `F`. | `tower_add`, `towerPrice_subadditive`, `tendsto_limitPrice`, `limitPrice_le_depthPrice` |
| 3b with 3c | The tower of parity is parity of every input; each level pays Khrapchenko's price in full, `(n^k)² ≤ 2^price`; so parity's limit price is at least `2·log₂ n`. For two inputs the limit price and the price are both two. | `tower_parity`, `parity_tower_depth`, `parity_limitPrice`, `limitPrice_parity_two` |

The equality for two inputs is the composition conjecture in its smallest case: the floor (Khrapchenko's four contacts per pair
squared) and the ceiling (one turn of each literal, `(x₀ ∧ ¬x₁) ∨ (¬x₀ ∧ x₁)`) meet at depth two, and the tower neither gains nor
loses. (Corrected the same day on the Fable thread's read: the equality of the limit price and the price is not the conjecture
past two inputs. Parity of three inputs has price four and limit price `2·log₂ 3`; the conjecture is stated against the price with
a bounded loss. Parity's limit price is `2·log₂ n` at every `n`; the record of the fold past the ring, §3, holds both.)

## 3. Step 3d: the signed adversary bound gives the same floor for every function

Read at the source on December 5: Høyer, Lee and Špalek, *Negative weights make adversaries stronger* (arXiv quant-ph/0611054):
the signed bound `ADV±` keeps the old bound's properties, behaves well under composition, and its square bounds formula size from
below. Høyer, Lee and Špalek, *Tight adversary bounds for composite functions* (arXiv quant-ph/0509067): the positive bound of a
block composition is exactly the product when the inner functions are equal. Reichardt (arXiv 0907.1623): the signed bound is
nearly tight for quantum queries of every Boolean function.

The chain for the tower of `f`: `L(f^(k)) ≥ ADV±(f^(k))² ≥ ADV±(f)^(2k)`, and depth is at least `log₂` of the leaves, so the price
per level is at least `2·log₂ ADV±(f)` at every height, and so is the limit. The constant that a single level loses vanishes in the
limit; that is what the regularization buys. Parity has `ADV± = n`, and the Lean floor of §2 is this chain's instance with
Khrapchenko's price in place of the signed bound.

The front (3e) is stated the same way: the limit price of `f` against `2·log₂ ADV±(f)`. The signed bound is at most `n`, so it
cannot carry the limit past `2·log₂ n`; a random function of `m` inputs has depth near `m`. The tower separates P from shallow
circuits exactly when the limit price of the base function tracks its depth, not its adversary bound, for base functions whose
depth outgrows the logarithm of their size. The step after this one is the place where the two part: a function whose limit price
is strictly above twice the logarithm of its signed bound.

## 4. Correction to the plan

The plan says the positive adversary bound "is loose and does not compose" and that the sign is what makes a price compose. The
positive bound composes too: for a block composition with equal inner functions it is exactly the product (quant-ph/0509067). What
the sign buys is tightness: the signed bound equals quantum query complexity up to a constant, where the positive bound stops at the
certificate ceiling `√(C₀·C₁)` (Špalek and Szegedy, cited from training) and its square at the `n²` that blends cannot pass. So the sign does not make the price compose; it
makes the composed price true to the queries. For the limit price both bounds give a floor; only the signed one can be the queries'.

This turns one clause of the plan's second bet ("the price that proves it is signed and is a limit over a tower, which is why it
escapes the three known ceilings"). The signed bound is at most a constant times the count of inputs (it is quantum query
complexity up to a constant, and queries never exceed the inputs), so its square stays under the `n²` ceiling, tower or no tower:
on the tower's `N = m^k` inputs it gives depth `2·log₂ N` and no more. The limit over a tower survives as the candidate; the sign
does not lift it past the ceiling. The price that proves depth adds must read the tower where formula depth leaves the query bound,
which is the front of §3.

## 5. What it gives the level

A price that is subadditive along a tower has a price per level, and that number is the tower's, not any one level's. The level's
towers are built of one law repeated; a measured cost per level means something only where the costs compose this way.

## Owners

- Lean: `lean/HolonicsResearch/Computation/FormulaPrice.lean`.
- Atlas: `key.formula-pays-the-square-of-its-cut-contacts`, `key.depth-of-a-tower-has-a-limit-price`.
- Plan: landmark 3 of the plan for the five statements (December 5).
