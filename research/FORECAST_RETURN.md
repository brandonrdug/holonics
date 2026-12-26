# When a new distinction earns its next use

A high price for merging two known populations gives a reason to **test** a split. Its value to a learner depends on whether it can recognize the relevant population in time and predict what that population will do. The two measurements can be far apart.

This note extends [GenerativeFlock](GENERATIVE_FLOCK.md), [adaptive bandwidth](ADAPTIVE_BANDWIDTH_CASCADE.md) and [return periods](RETURN_PERIODS.md). [TransferPrice.lean](../lean/HolonicsResearch/Aeon/Production/TransferPrice.lean) checks the finite identities. The two experiments are exterior diagnostics. They change no production state or learning rule.

## 1. A prospective price for division of labour

At a fixed context, let $a$ index the participating populations with weights $w_a$. Their actual next-event laws in the population being scored are $p_a$, with mean $m=\sum_a w_a p_a$. The learner has a common prediction $q$ and specialist predictions $s_a$ issued before the event. With positive finite support, define the advantage on observations from $r$ by

$$
G(r;q,s) = \sum_x r(x)\log\frac{s(x)}{q(x)}
         =D(r\Vert q)-D(r\Vert s).
$$

Averaging over the participating populations and using the flock identity gives

$$
\boxed{\sum_a w_a G(p_a;q,s_a)
= \operatorname{JSD}_w(p_a) + D(m\Vert q) - \sum_a w_a D(p_a\Vert s_a).}
$$

The first term is the distinction available to an observer given the population. The second is room for improvement from a poorly fitted common predictor. The last is the cost of getting the specialists wrong. The identity holds for the scoring population. Estimates fitted to those same observations optimistically remove that last term.

With a calibrated common law, creating a specialist earns a charge $F$ precisely if the divergence exceeds $F$ plus the expected specialist error (`earned_iff`). Use nats consistently in the identity or divide all terms by $\log 2$ for bits. Report memory, delay and energy separately until there is a justified conversion or a fixed resource constraint.

A further step is needed if the label $a$ is unavailable. For an observable cue $Z$ and output $Y$, the best idealized improvement from conditioning on $Z$ at context $H$ is $I(Y;Z\mid H)$. A source label observed by the evaluator can be much more informative than the cue available to the machine. A prediction must pay for the inference of that cue. Pair the same continuation with the correct history and every admissible exchanged history.

### Who supplied the evidence?

For a specialist share $w$, its proposed law $s$ and the mixture $q$, the posterior share is $w'=w s(x)/q(x)$. Under an externally supplied law $r$, the expected logarithmic growth of this share is $G(r;q,s)$. Under the mixture's own draws, $\mathbb E_q[w']=w$ and expected log growth is $-D(q\Vert s)\le0$. With common positive support equality requires $q=s$ (`self_credit` and `self_evidence`).

This distinguishes two kinds of update. Following a chosen prefix is necessary to finish the same commitment coherently. Treating the choice as new independent evidence for the competence of the chooser would train a different loop. Athena uses a carried digit. Applying the expectation result to a particular deterministic trajectory would require a distributional argument. The operational proposal is to keep posterior state for the open commitment and settle durable credit separately on witnessed events.

## 2. Inheritance with a fresh start

At a meaningful section let $P$ be the complete continuation law with the inherited state, $Q$ the law with a fresh state. Start with one half of the available predictive mass on each. After a prefix $x$, compare $P(x)$ and $Q(x)$ and use their posterior shares for the next emission. For any full continuation $y$ the resulting likelihood is exactly

$$
M(y)=\frac{P(y)+Q(y)}2,\qquad
-\log_2 M(y) \le \min\{-\log_2P(y),-\log_2 Q(y)\}+1.
$$

`path_mass` proves telescoping of the one-step forecasts. `conditional` and `one_bit` give the conditional update and whole-passage price. This protects the better complete route for **one section**. An additional equal split at every byte would introduce a new budget at every byte. There is no bound here on semantic accuracy, latency or storage.

Two implementation qualifications matter.

* An unnormalized tilt $P(y\mid x)H(xy)/H(x)$ sums to one iff $H(x)=\sum_y P(y\mid x)H(xy)$ (`tilt_normalized`). If the potential lacks this property, renormalization introduces an interior factor. The telescoping identity alone does not authorize skipping a spend, a pending reply, a digit remainder or a change of region.
* If the realized conditional probability is at least $k_t$ times the ideal one, with $0<k_t\le1$, the extra price is at most $\sum_t-\log_2 k_t$ (`rounded` gives the product inequality). A zero realized arc on a positive target destroys this finite certificate. Report support failures separately. In particular, latent flow and the interval actually issued are different receivers.

### What to do with a budget

The square-root allocation in [AdaptiveBandwidthCascade](../lean/HolonicsResearch/Aeon/Production/AdaptiveBandwidthCascade.lean) assumes a loss of the form $\sum I_t/r_t$. If a unit of service has price $c_t>0$ and $\sum c_t r_t=B$, substituting $u_t=c_t r_t$ yields

$$
r_t^* = \frac{B\sqrt{I_t/c_t}}{\sum_j\sqrt{I_j c_j}}.
$$

It is an offline optimum for that response curve. Estimate the actual reduction in future loss per extra unit of service before adopting the curve. The online [susceptibility](../src/simplex/simplex.c) is a fixed-point approximation to the variance of surprisal over one active distribution. The [microscope](../tools/microscope_calculus.py) also measures the variance of realized surprise across bytes from changing contexts. Even under calibration, the latter includes variation in the conditional means by the law of total variance. Neither statistic directly measures the usefulness of spending another unit of compute. Compare sparse and full evaluations from the same boundary with the same remainders.

Similarly a finite cascade bound requires one common lower-bounded potential and a drop of at least $\delta>0$ at each accepted event. A split rewarded for disagreement and a merge rewarded for freeing memory can otherwise reverse one another. Account for the successor's admissions and later correct predictions, the predecessor's displaced service, and the cost of the change over the same receiver interval. Reserve replenishment from subsequent external events in a separate account.

## 3. A check on actual text

[forecast_splits.py](forecast_splits.py) is a small count-based predictor and offline estimator. It uses the books, science, code, math and wiki rows of the public panel. Only these five sources participate in this experiment. The original instrument also omits the general web rows from its pooling calculation. The predictor has no access to Athena's parameters, a free-writing decoder or a private curriculum.

For each of 16 folds hide one whole continuation per source. The remaining 75 continuations determine all counts in the fold. The first measurement reproduces Instrument 3A's fitted divergence in millibits per byte on the full set, including the original frequency cutoffs. Its prospective counterpart uses those cutoffs on the training fold only. With pooled count $N$ and $d$ distinct next bytes, use $q_x=(N_x+d/256)/(N+d)$, falling back to uniform when absent. For local count $n$ and $k$ distinct exits use $s_x=(n_x+\lambda kq_x)/(n+\lambda k)$, falling back to $q$ when absent. This measurement supplies the source label at test time.

| Preceding bytes | Fitted divergence | Held gain at $\lambda=1$ | Held gain at $\lambda=4$ | Fitted divergence under rotated labels |
|---|---:|---:|---:|---:|
| 1 | 423.33 | +0.13 | +91.42 | 296.05–304.93 |
| 2 | 544.10 | −89.45 | +41.46 | 462.38–467.40 |

The four controls cyclically shift the source label by the row ordinal times 1, 2, 3 or 4 modulo five. Each ordinal remains balanced. They are structured controls, not independent samples or significance tests. These scores concern a small estimator. The important discrepancy is that the apparent advantage of the finer partition reverses out of fold, and depends on backoff.

For the inheritance experiment use all contexts, without the frequency cutoff. Supply the pooled predictor half the prior and divide the rest equally among five specialists offering $(s+q)/2$ with $\lambda=1$. Observe each prompt, update shares, then score the continuation one byte at a time. The scoring identity is also implemented as a ratio of sums of path weights. [The checks](check_transfer.py) compare the two computations. Prediction uses no label. An exchange replaces the donor's posterior only, keeping the target, prompt suffix used by the byte predictor and horizon fixed. The trained counts never change while a row is scored.

I fixed this rule and evaluated a **second** 80 passages using tables fitted on the original 80. [next_passages.py](next_passages.py) first reproduces the original prompts and continuations, then takes the next eligible passages, excluding any shared contiguous 32-byte string with the original panel or an earlier accepted row. This is a test of the exterior predictor. The new rows have no certification against an Athena training stream. Math rows are question continuations, never solutions.

| Savings vs the pooled predictor on 26,982 new bytes | Order 1 | Order 2 |
|---|---:|---:|
| Reset shares at every byte | +2.34 | −3.05 |
| Start fresh at the continuation and update | +80.01 | +43.07 |
| Inherit the correct prompt | +81.76 | +44.56 |
| Inherit another prompt from the same source | +78.82 | +41.66 |
| Inherit a prompt from a different source | +47.35 | +22.58 |
| Mix correct inheritance and fresh start | +83.03 | +45.59 |
| Mix same-source exchange and fresh start | +82.37 | +45.06 |
| Mix other-source exchange and fresh start | +78.32 | +41.74 |

Each exchanged price is averaged over all 15 other same-source donors or all 64 other-source donors before pooling. The order-1 and order-2 pooled predictors cost 4.43591 and 4.72438 bits per byte respectively. Compare savings within each column. More detailed local context did poorly with this amount of data.

The restart route buys robustness. It also shrinks the **within-source** matching advantage from 2.94 to 0.66 and from 2.90 to 0.53 millibits per byte. A price-only selection could prefer a more forgetful mechanism. Most of the improvement over resetting every byte comes from evidence gathered *during* the continuation. Correct inheritance beats the mean same-source exchange on 60 of 80 rows in each order before the equal split. That result measures passage specificity, which may be lexical or stylistic. It supplies no direct semantic or free-writing score.

Reproduction from the repository root uses the public panel, store directory and GSM8K question file as arguments.

```sh
python3 research/forecast_splits.py "$PANEL"
python3 research/next_passages.py "$PANEL" "$STORE" "$GSM" > next.tsv
python3 research/forecast_splits.py "$PANEL" --next next.tsv
python3 research/check_transfer.py
```

## 4. Test formation of a new relationship

The public direct and intervening templates in [the original packer](../tools/public_colab_pack.py) always request the first name of the prompt followed by a period. A reader that copies the first word and appends a period scores 32/32. The supplied verb also removes the decision of which action comes next.

[exchange_panel.py](exchange_panel.py) varies two assignments independently. The same recipient can have received a gift or bought something, and either of two donors can have supplied it. Each block uses the same bag of words, object assignment, queried actor and clause order. The school convention is to thank the giver or pay the seller. This is a test of a learned convention, not a claim that natural language requires just one verb.

For example, after `Ayla gave the book to Hana. Faye sold the lamp to Ivor. Hana `, price all four completions. Then swap the two donors, the two actions, or both. Repeat with the opposite clause order and ask about the other recipient. Other blocks change the names and objects. All names in an answer have equal length and different initial letters within their pair.

* The panel has 16 four-context blocks, 64 prompts and 256 forced targets. The four targets on a prompt must produce the same free prefix. The evaluated horizon is common to all four and the actor has been supplied.
* Count correct operation, participant after either operation, both together at a word boundary, and exact final period separately. Report near and far positions and fully correct quartets. The first-name control can score 32/64 participants, 16/64 exact and zero fully correct quartets.
* For each operation exchange, fix partner and reverse the operation. For each partner exchange, fix the correct operation and reverse the partner. Score the final period on the latter contrast separately. The two orientations cancel target-length charges. Compute the sign by exact width products before taking logs. A zero is a support observation. It is never an arbitrarily large finite gain.
* A success on this panel still needs a reading of freely initiated clauses and a transfer to a different construction. The control scheme deliberately leaves those open.

[paired_lessons.py](paired_lessons.py) provides two candidate course fragments. Each is 1,430,019 bytes for 12,288 records. The aligned arm preserves the assignments on every recurrence. The control arm gives each of the 3,072 prompts each of four destinations exactly once. Each pair of records has the same byte counts and word multiset. Each group of four preserves even the multiset of complete continuations. The shortest shared trailing prompt within a group is 21 bytes. Thus the relation cannot be determined from a short suffix or the unordered vocabulary. On the uniform table of those four prompts and returns, the aligned association carries two bits and the control zero. That statement conditions on the relation prompt, excluding stream position, the previous arithmetic and recurrence index. A sequential learner could exploit scheduling, so rerun with the pairing order rotated and test new actors.

The revised arithmetic stream advances the two operand axes independently of the relationship cycle. It covers 8,084 ordered addition pairs with 179 answers and 129 product pairs with 59 answers. It reserves both operand orders for the revised held set. The last duplicate product in the original panel becomes `12 * 13`. Do not compare the two panels as if they were identical.

```sh
python3 research/paired_lessons.py check
python3 research/exchange_panel.py check
python3 research/paired_lessons.py aligned > aligned.bin
python3 research/paired_lessons.py null > null.bin
python3 research/paired_lessons.py arithmetic-panel > arithmetic.tsv
python3 research/exchange_panel.py make > exchange.tsv
cat arithmetic.tsv exchange.tsv > protected.tsv
python3 tools/athena_screen.py protected.tsv aligned.bin
python3 tools/athena_screen.py protected.tsv null.bin
```

A fragment is **not** a complete course part. Interleave identical full record slots into matched public streams, preserve all records and panel boundaries and check the final assembled bytes across joins. Offset the remaining part with identical screened public material. Do not cut the lesson at a fixed byte count. Use the full exclusion set, including the long continuation panel, before any exposure. After a checkpoint exists, the reader uses the stock CLI in its own empty report directory.

```sh
build/athena ask "$STATE" exchange.tsv card gauge=exchange > ask.tsv 2> ask.err
python3 research/exchange_panel.py read ask.tsv ask.err
```

## 5. The next two decisions in C

**Where should the extra memory live?** Begin at bridge preparation (historically `src/holarchy/bridge.c`, unified into `src/holarchy/resonance.c`) and [the visitor](../src/simplex/simplex.c). The visitor already charges depth-two and deeper faces first and sends the remainder through stretches. It tags stretch callbacks with `v == NONE`. The bridge merges the contributions by unit before final weighting. Its posterior comparison of guided and base paths can survive within the word, but closes at a non-word symbol. A high agreement about *which word* can therefore obscure a disagreement about *what should follow it*.

First record ordered contribution, stretch contribution, rejected mass, actual issue interval and subsequent witnessed outcome at a sample of boundaries. Reconcile entry, rejected visits, admitted mass and leftover mass before interpreting any mixture. Then compare current behaviour with a shadow calculation retaining the two provenances separately until the next completed unit. Keep control of the lower-level budget, excluded ports and rounding residuals. Let both alternatives advance on the same observed prefix and compare the final outgoing laws **after** the other active constraints. Two separately renormalized intermediate votes need not be the final forecasting laws. Scope the experiment to one crossing, retire it on invalidation, and keep the inherited and fresh contributions separately measurable. Check whether an apparent win survives an exchange of the inherited assignment.

**When should an old structure make room?** If the ordered candidate is already missing, measure its loss across compaction before tuning a blend. Preserve the total physical byte cap including the supporting lower spellings, pending actor references, trie paths and scratch high-water mark. Simulate moving one batch of capacity between levels. Evaluate both the displaced predictions and the newly admitted successors on the next interval. Admission alone is insufficient. A new route earns further capacity when it creates predictive service that survives beyond the predecessor's lifetime.

Do not conflate action selection, partner resolution and punctuation. Causal transport (historically `src/holarchy/causal.c`, unified into `src/holarchy/resonance.c`) already tracks operator-specific destination end and exit counts. At the first differing separator trace whether that candidate was proposed, survived the operator boundary, retained an interval after downstream adjustments and received the carried digit. A transfer failure at one of those points calls for a different repair than an unobserved clause ending.

Promote a candidate only after the prospective price, within-source exchanges, free joint completions and displaced-service controls can be read together. A reduction in average code length with flattened prompt discrimination remains an interesting compression result. It leaves the coherence objective open.
