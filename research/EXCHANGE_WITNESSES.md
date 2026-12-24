# What can be attributed to a pairing?

A receiver can predict language more cheaply while learning very little about which recording belongs to which transcript. The same ambiguity arises for a program and its next identifier, or two conversations with plausible replies. Use a fixed set of targets and ask each one under several possible donors. An intervention on the pairing should keep the target, available history, teaching state, evaluation horizon and initial remainders fixed.

[ExchangeWitness.lean](../lean/HolonicsResearch/HNN/ExchangeWitness.lean) extends [ClosedComparison](../lean/HolonicsResearch/HNN/ClosedComparison.lean). All its identities are finite. There is no assumption that the examples are statistically independent.

## A matched block

Let $C_{ij}$ be the total cost of target $i$ under donor $j$. Lower is better. The units can be integer code costs, the sum of word ranks, or a count of errors. Fix the scale of the test before comparing donors. For a permutation $p$ define

$$
G(p)=\sum_i(C_{i,p(i)}-C_{ii}).
$$

A positive value favors the intended matching. Adding any $u_i+v_j$ to the price table leaves the charge unchanged. This cancels an easy target and an attractive donor when each participates exactly once on both sides. A nonlinear benefit tied to a particular pair survives. A surviving contrast can reflect a nuisance such as duration, so construct the blocks with that possibility in mind.

Define the costs of swapping two donors and of rotating three donors in order.

$$
B_{ij}=C_{ij}+C_{ji}-C_{ii}-C_{jj},
\qquad
T_{ijk}=C_{ij}+C_{jk}+C_{ki}-C_{ii}-C_{jj}-C_{kk}.
$$

For $n>1$ the total excess cost against the mean of all other donors is

$$
\sum_i\left(\frac{\sum_{j\ne i}C_{ij}}{n-1}-C_{ii}\right)
=\frac{\sum_{ij} B_{ij}}{2(n-1)} .
$$

This is `exchange_total` after clearing denominators. The exact mean requires no random draws. For several blocks compute each numerator with its own donor count. Divide the sum of their excess costs by the total number of measured units for a per-unit report. Report blocks without alternatives separately. Keep correct and exchanged raw performance visible too.

## Why the direction matters

If each off-diagonal pair costs 0 in one direction and 2 in the other, and the diagonal costs 1, a directed ring can be completely invisible to individual swaps. The following three-target example gives zero for every $B$, but the two rotations cost $+3$ and $-3$.

$$
\begin{pmatrix}
1&2&0\\
0&1&2\\
2&0&1
\end{pmatrix}
$$

For any fixed anchor $o$, the directed residual

$$
R_{ij}=T_{ijo}-B_{io}=C_{ij}-C_{io}-C_{jj}+C_{jo}
$$

recovers every assignment charge by $G(p)=\sum_i R_{i,p(i)}$. Vanishing of this whole residual table is equivalent to additive separability. Bounds $|R_{ij}|\le b_i$ imply $|G(p)|\le\sum_i b_i$ simultaneously for every permutation. The two opposite rotations add to the sum of the three pair contrasts. The difference retains the orientation lost by that sum.

These are statements about a complete admissible block. If a donor is unavailable, do not silently price it as zero or infer a missing edge. Use smaller complete blocks or witnessed closed comparisons on the actual support. In particular, a scalar mean near zero cannot certify independence, and a positive mean alone cannot identify what feature of the pairing was exploited.

## Operational use

For acoustic spotting, hold the transcript and its measured vocabulary fixed, score each word under each admissible recording, and compare the matched and exchanged rank totals. Keep speakers and duration ranges within blocks. Report per-speaker differences alongside the pooled result. For code, exchange two equally long local identifiers in a prompt while retaining both possible continuations as targets. Their four costs distinguish a general preference for one spelling from a preference that moves with the local role. Check whether the correct full identifier is actually emitted. A cheaper matched path can still lose at the carried digit.
