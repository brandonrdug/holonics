# What a return can already tell us

Consider two live openings. Abel handed a key to Devan. Zoia handed a map to Devan. The next clause begins with Devan. A receiver can already answer *who starts the clause*. It may have to wait for the destination to decide *which opening is being resolved*. If the evidence also permits Devan to start an unrelated clause, that possibility belongs in the same set.

[ContinuationEvidence.lean](../lean/HolonicsResearch/HNN/ContinuationEvidence.lean) formalizes this distinction. It complements the [return quotient](../lean/HolonicsResearch/HNN/ReturnQuotient.lean) and [single admission along a path](../lean/HolonicsResearch/HNN/PathWitness.lean). The results are finite statements about the evidence compatible with an observation. Predicting the next observation requires an additional learning law.

## One observation, several possible completions

Let $S_i$ be the nonempty set of completions consistent with observation $i$. The weight $w_i$ is attached once to the observation. A completion may include an origin with its generation, actor, operation, destination, delay and exit. A release is an outcome. A cut that interrupts an observation can leave several outcomes possible.

For a question $H$ about completions define

$$
L(H)=\sum_i w_i[ S_i\subseteq H ],\qquad
U(H)=\sum_i w_i[ S_i\cap H\ne\varnothing ].
$$

Each attribution $x_i\in S_i$ gives a mass between $L(H)$ and $U(H)$. For a fixed question both bounds are attained if each observation can be attributed independently. A constraint linking two attributions can narrow this range. Extrema for different questions need not be simultaneously attainable.

Three useful consequences follow.

1. **Resolution.** Narrowing any $S_i$ can only raise the lower bound and lower the upper bound. The unresolved amount $U(H)-L(H)$ measures how much weight can still change sides for this question.
2. **Projection.** Asking $A$ of the projected sets $q(S_i)$ gives the same bounds as asking $q^{-1}(A)$ of the original sets. Two competing origins that agree on the actor can support that actor at full weight. Copying the observation to each origin would overstate the evidence.
3. **Conservation.** $L(H)+U(H^c)=\sum_i w_i$. Any proposed lower guarantee is valid for all feasible assignments exactly when $L(H)$ pays for it. Upper bounds across overlapping questions cannot be normalized into a joint distribution by addition.

This suggests a direct implementation. Freeze the competing origins and their observation clock at the decision. Price a shared prefix by summing the mass of its compatible **disjoint paths**. When the destination arrives, intersect the surviving set with that evidence. Deposit the observation once. If several origins survive, record the shared observation at the projection it certifies. A later refinement must replace or subdivide that deposit without increasing its total. Ambiguous ownership by itself gives no evidence for release.

## When do local rates form one law?

Suppose a comparison record is open for the same $N$ opportunities at every participating slot. The actor and side outcomes $n_j$ are exclusive and an outside outcome has count $o$. Then $\sum_j n_j+o=N$. Using the common denominator gives an exact partition. The hypothesis `hpart` in [Stage10Proofs](../lean/HolonicsResearch/HNN/Stage10Proofs.lean) expresses that premise.

A separately learned rate per slot need not obey it. If A is seen four times and then B four times, counting a slot only from its first success gives $4/8$ and $4/4$. These add to $3/2$. Renormalizing the rates yields odds of one to two even though the opportunities were balanced. A new slot can have an unknown earlier history. Recording earlier absences is justified only where eligibility was observed. Otherwise start a joint comparison at the next common exposure, or keep the older law as a distinct predictor. This rule applies at compaction and fallback boundaries too.

A cheap diagnostic for an implementation is to vary storage order, the timing of record creation and the insertion of an unrelated observer separately. Check the underlying opportunity totals, the probability actually quoted at the boundary, the issued interval, and the eventual terminal record. An adaptive predictor can legitimately change with the order of observations. The ledger must still identify which observations its rates describe.

## A conditional operator and an issued byte

With a normalized path measure $M$ on one frozen comparison, set $Z(p)=M(\{\omega:\omega\text{ extends }p\})$. Include termination as a disjoint extension. The next extension $b$ has relative mass $Z(pb)/Z(p)$ for $Z(p)>0$. Along a path these ratios telescope. A confidence learned for the actor need not be the conditional price of the operator. A missing or discarded operator belongs to the unresolved or escape budget whenever its opportunity was real.

A local proposal, the pressure granted by other participants, the resulting interval on the finite wave, and the carried digit are different observations. A correct high-confidence proposal may still lose the crossing. Freeze the quote before learning the target and keep the final interval and digit when diagnosing a failed transition. Compare paths by realized conditional prices and externally observed outcomes. A generated continuation supplies a hypothesis. Its appearance alone does not verify it.
