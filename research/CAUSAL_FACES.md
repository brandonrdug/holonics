# What must survive a crossing?

A candidate answer for a Holon is **the distribution of the next
observable boundary crossing, including where it lands, which way it
crosses, and how long until it does**. Learn this conditional on how
the boundary was entered. A duration, a winning exit, or a topic name
alone loses part of that information.

This is a proposal for what to measure. The [reader](../programs/face_read.c)
below tests one restricted consequence on Athena. The larger dynamics
are mathematical constructions, with their assumptions made explicit.

## A budget has two clocks

Let a face be a set of distinguishable continuations that look the
same at the present resolution. An entrance has an orientation and
an observed history $h$. In the interior a path may branch, dissipate
its available budget, return, or still be open when observation ends.
Let $K_h(b,j,t)$ be the mass of first exits through oriented face $b$
into state $j$ after $t$ ticks. Use a separate column for truly lost
mass. At a finite horizon book surviving mass separately. A right
censored visit supplies evidence for survival up to the cutoff and
no evidence of a particular terminal exit.

For complete paths $i$ with entrance weights $m_i$ and durations $d_i$,

$$
N(A)=\sum_{i\in A}m_i,\qquad
S_A(t)=\sum_{i\in A}m_i[\,t<d_i\,],\qquad
D_H(A)=\sum_{t=0}^{H-1}S_A(t)=\sum_{i\in A}m_i\min(H,d_i).
$$

At an entrance the measure is $N$. At a uniformly sampled occupied
tick it is $D$. The odds between two classes change by the ratio of
their conditional mean durations. Given that a particular visit has
already lasted $t$, condition on survival to that age. For completed
data the chance of ending on the next tick is
$(S(t)-S(t+1))/S(t)$ when $S(t)>0$. The same operation after separating
destinations gives competing exit probabilities. A tick under
observation and a finished visit are different sampling procedures.

Two passages lasting one and three ticks, or two lasting two ticks
each, both give two events and four occupied ticks. At age two, one
population has a survivor and the other has none. Even perfect knowledge
of both totals cannot answer the next question.
[The finite identities](../lean/HolonicsResearch/HNN/CausalOccupation.lean)
also prove a constraint on width-only laws. If the share of an $n$-cell
group depends only on $n$ and the common budget $W$, and merging any
two groups adds their shares, normalization forces $n/W$. Grouping
after rewarding widths nonlinearly can differ from rewarding after
grouping. To justify the preference, retain the extra observation or
declare why the resolution is physically distinguished.

In [the writer](../src/simplex/simplex.c), a width $f$ is the count
of cells available on a $W$-cell circle. Its ideal information length
is $-\ln(f/W)$ nats, or that quantity divided by $\ln 2$ in bits.
A large width gives a short code. The unit of a holding time is an
observed tick, which could be a letter, a beat, or a return of a lower
process. A conversion between these lengths needs a measured clock.

For more than one live exit, `durations()` computes

$$
V_i=\sum_{j\ne i}\max(f_i,f_j),\qquad M_i=f_i V_i.
$$

Sorting computes all these sums efficiently. Each maximum is the union
length of **nested** intervals starting at the same origin. Widths of
two and two can instead have union four when their origins differ.
The actual arcs issued on a circle are disjoint. Interpreting the
nested intervals as contact times requires a separate synchronization
argument. Splitting an unrelated exit can change even the odds of two
untouched exits. With widths $(4,2,2)$ the first-to-second ratio of
$M$ is $32/12$. Splitting the last exit into $(1,1)$ changes it to
$48/16$. There was no new observation about those first two exits.

The live program reserves support, deals the sensory band separately,
then can return spare text toward $f_i-1$ via `release_text()`.
Locale, corroboration, spelling, departure, sensory entrance and
bracket constraints act later. Returning all spare text there still
leaves the initial sensory budget and the later operations in force.

Three other decisions involve maxima. In [saying_step](../src/holarchy/holarchy.c)
the lower byte has already been issued when a unit closes. Immediately
before following that unit above, `simplex_most()` reads the largest
flow among the leading successors nominated by active contexts and
ground. It returns a magnitude. Another successor could win the sum
without leading any one context. With two levels the top keeps that
magnitude and makes no further cut. At the bottom, known text cuts
and the sensory clock precede the fallback that detects a halving.
The actual issuer locates the carried rank among cumulative endpoints
and refills it from saved digits. Its largest-drive fallback requires
that the high part and the stored digits are both exhausted.

## The potential belongs to a path

Suppose $P$ is a predictive law on continuations from a common past,
and $L$ is nonnegative evidence defined on their complete paths.
For a prefix $p$ write $H(p)=E_P[L\mid p]$. For every supported
extension and positive current $H$,

$$
 R(x\mid p)=\frac{H(px)}{H(p)}, \qquad
 Q(x\mid p)=P(x\mid p)R(x\mid p), \qquad
 \sum_x P(x\mid p)R(x\mid p)=1.
$$

Thus the sum of the log factors on a word is
$\ln H(p_{\rm end})-\ln H(p_{\rm start})$. Whatever evidence the
complete word earns, its letters divide that one change of potential.
A potential can be computed from the observable past by summing
possible futures. Using the realized future to choose the potential
would leak the answer.

This gives a precise check on a ratio of whole-unit forecasts.
Let $g$ be the **actual pushforward of the base law** to complete
units, including endings and escapes. To replace that marginal by
$q$ while keeping the base law inside each unit, use $L(u)=q(u)/g(u)$
on its support. If $q$ requires a unit with $g=0$, an earlier boundary
must first supply a route. If $g$ is a historical bag while the base
writer already incorporates parts of that history, the division has
no general replacement guarantee. The identity of the reference
measure matters more than the size of a cap.

As an example, give two spellings that begin alike and a third that
begins differently probabilities $(1/4,1/4,1/2)$. Suppose the desired
masses are $(3/8,1/8,1/2)$. Entrance into the common prefix earns
exactly zero nats. At their split the two factors are $3/2$ and $1/2$.
A forecast at the coarse face can be silent even when the forecast
across its internal cut is decisive. This is one precise meaning of
the difference between a steady background and an oriented response.

If $g$ is unavailable, one conservative experiment is to let **two
complete conditional policies compete**. Write $b=W-K,a=K$ for
initial evidence for the ordinary and alternative policies. At each
step let $P_t,Q_t$ be their current conditional probabilities on the
same past, and $B,A$ the two capitals before the observation. Predict

$$
 M_t(x)=\frac{B P_t(x)+A Q_t(x)}{B+A},\qquad
 (B,A)\gets(B P_t(x),A Q_t(x))\quad\text{only after observing }x.
$$

The posterior log odds add $\ln Q_t(x)-\ln P_t(x)$ nats. The share
is the sigmoid of those odds. A log likelihood ratio is a log Bayes
factor for these specified predictive hypotheses. A heuristic width
ratio needs its own calibration before it earns that interpretation.
No independence of successive letters is assumed. An observation from
the world can train the policies. A self-issued letter advances a
conditional path and provides no independent confirmation of its truth.

The ideal joint mass is $(b\prod P_t+a\prod Q_t)/W$. Against the base,
the extra cost is at most $-\ln(b/W)$ **once per admission** for $b>0$
and positive base mass. Two policies supporting only 00 and 11 give
zero to 01. Renewing equal shares at each step gives 01 a quarter.
This is a mechanism for splicing even if both policies are internally
perfect. Which spelling hypotheses to keep is a distinct question
from how much the whole upper policy should be trusted.

[PathWitness](../lean/HolonicsResearch/HNN/PathWitness.lean) proves
the telescope, bound, splice and finite delivery lemmas. In C, multiply
two unbounded counts by the observed widths. Their common denominator
cancels. For cumulative endpoints $L,U$, issue

$$
 E=\left\lfloor\frac{BL+AU}{B+A}\right\rfloor.
$$

Adjacent differences tile the budget and stay between the parent
widths. If the parents agree on a width it is preserved exactly,
even when their left endpoints differ. With $D=B+A$, write
$WA=kD+r$ and $(W-k)L+kU=vW+d$. Then $E\ge t$ exactly when

$$
 tWD+rL\le(vW+d)D+rU .
$$

The residual can move $v$ by at most one because $r<D$ and
$|U-L|\le W$. This is why the program uses the two crossings with
different equality conventions. Discarding the first remainder can
move a later boundary. The ideal telescope does not automatically
apply to rounded output. The [price reader](../tools/face_report.py)
independently divides the full products, charges delivered widths
with the project's finite octet price, and compares exact products
for each passage's sign. The reference price includes a reserve even
at zero. A joint zero ends the attempted passage.

## An internal clock can reverse a decision twice

For return paths of mass $w_i$ and delay $\tau_i$ define

$$
 Z_b(s)=\sum_{i\to b} w_i e^{-s\tau_i}, \qquad
 \partial_s\ln\frac{Z_A(s)}{Z_B(s)}
   =\langle\tau\rangle_{B,s}-\langle\tau\rangle_{A,s}.
$$

At zero pressure, $Z$ counts mass and $-Z'$ counts exposure. Adding
the same delay to every path cancels from the odds. At positive
pressure, a short path can compete with a large population of delayed
ones. Two exits have share $\sigma(\ln Z_A-\ln Z_B)$. Here $s$ prices
a tick in nats. A budget or a return measurement would have to
determine that price in a learner. No temperature was fitted below.

The next derivative makes the pressure measurable. For positive
path mass,

$$
 \partial_s\langle\tau\rangle_{b,s} =
 -\langle(\tau-\langle\tau\rangle_{b,s})^2\rangle_{b,s}.
$$

The mean delay changes most where delays are dispersed. Two exits
with equal mean delays can still have unequal curvature. Return to
the one-and-three versus two-and-two example. Its delay polynomials
are $z+z^3$ and $2z^2$. At $z=1$ both give two arrivals and derivative
four. At $z=i$ the first vanishes and the second gives $-2$. On a
four-beat clock the two arrivals in the first group are opposite
in phase. The other pair reinforces. This is an exact calculation
on the same nonnegative data. The complex reading is a signed phase
measurement, and only the real nonnegative weights allocate cells.
The response and quadrature identities are checked in ReturnPressure.

With $z=e^{-s}$, take $Z_A=3z+8z^3$ and $Z_B=10z^2$. Their difference
is $z(2z-1)(4z-3)$. The preference runs A, B, A as $z$ rises from
zero to one. A single fixed logit slope misses the intermediate
regime. [ReturnPressure](../lean/HolonicsResearch/HNN/ReturnPressure.lean)
verifies the slope and both changes of direction. These are smooth
finite crossovers. A singular phase transition needs a specified limit
or a hard change of admissible support. Opening the first witnessed
exit changes that support even when its current mass is small.

For discrete delays, the coefficients of $Z(z)$ are directly
countable. Alternative paths add. Successive passages multiply,
convolving their delays, provided the intermediate state contains
the needed memory. With separate boundary and interior blocks the
first-return operator has the form

$$
 F(z)=D(z)+A(z)\left(\sum_{n\ge0}C(z)^n\right)B(z).
$$

Here $D$ exits directly, $A$ enters, $C$ stays inside and $B$ exits.
For strictly positive interior delays a finite horizon needs only
finitely many coefficients. The inverse $(I-C)^{-1}$ represents the
series where it converges. Preserve open mass at the cutoff. A cavity
that never returns is a different outcome from a very late return.
Normalizing over completed exits alone can hide either one.

## Direction, dissipation and the state worth keeping

Given a nonnegative transport matrix $T$, suppose positive left and
right vectors satisfy $\ell T=\lambda\ell$, $Tr=\lambda r$,
$\ell r=1$ with $\lambda>0$. At returns define

$$
 P_{ij}=T_{ij}r_j/(\lambda r_i),\quad
 \pi_i=\ell_i r_i,\quad J_{ij}=\ell_i T_{ij}r_j/\lambda .
$$

The right vector values what can still be reached. The left one
weights arrivals. Their product is invariant under the matching
diagonal change of scale. Both marginals of $J$ equal $\pi$.
The oriented flux $J-J^\top$ has zero divergence. For positive mean
holding times $d_i$, the occupied weights are
$\rho_i=\pi_i d_i/\sum\pi d$. For the rate operator
$Lu(i)=\sum_j P_{ij}(u_j-u_i)/d_i$ the exact identity is

$$
 -2\sum_i\rho_i u_i Lu(i)
 =\frac{\sum_{ij}J_{ij}(u_j-u_i)^2}{\sum_i\pi_i d_i}.
$$

Only the symmetric flux contributes on the right. Reverse a
three-state directed cycle with equal weights. The squared cost is
unchanged and every current reverses. A scalar friction measurement
alone cannot tell the order of a phrase. On a cycle with positive
forward and reverse edges, the sum of $\ln(P_{ij}/P_{ji})$ cancels all
right-vector potentials. A nonzero residue around a loop cannot be
explained by a single state potential. This is the relevant distinction
between a gradient and a circulation. [FaceCurrents](../lean/HolonicsResearch/HNN/FaceCurrents.lean)
checks the conditional construction, balance, scale change and
quadratic identity. The rate operator summarizes mean rates. To
predict residual time in a general waiting process retain the age
and return distribution. No assumption that Athena is stationary,
has a full eigenbasis or implements a fluid equation is required.

A practical criterion for compression follows. Two entrance histories
can share a predictive state if their conditional first-return laws
agree for **every allowed intervention**, with future states grouped
by the same equivalence. Then a finite sequence of crossings agrees
by induction. If laws disagree at any destination or delay, a boundary
observer can distinguish them. A weaker equality of event totals can
hide a slow mode. A weaker equality of total occupancy can hide a
change of direction. The full internal microstate can be discarded
only relative to specified observations and interventions.
[ReturnQuotient](../lean/HolonicsResearch/HNN/ReturnQuotient.lean)
proves the equivalence for finite scripts and arbitrary terminal
observations on a given partition. It also proves the change of
measure above when the requested law has no mass outside the base.
For a sharp example, take one fast and one slow return, one left and
one right landing. Exchange their destinations. Both marginal laws
agree exactly. A detector for a fast left return distinguishes the
two states at once. With an action among the labels this is a
controlled test. Passive counts alone do not identify responses to
untried actions.

This also describes a bit field. At radix $b$, nested congruence
classes modulo $b^k$ reveal successive low digits. Two strings agreeing
for $k$ digits share an ancestor and the common-prefix distance is
$b^{-k}$ at their first separation. In the prime case this is the
usual low-digit $p$-adic distance. For a written high-digit prefix,
reverse the convention explicitly. The partition tree, the Euclidean
length of a coding interval, and the time spent in a cylinder are
different structures on the same events. Equal one-digit counts
allow both a repeating 01 and a repeating 0011. Their two-digit
laws already differ. None of the identities requires a normal source
of digits, an equidistribution assumption on a transcendental, or
an algebraic independence conjecture. A claim of mixing would require
a measure, an evolution and a quantitative return test at each scale.

## Learning when to preserve a distinction

Define two policies on the **same completed episode**, with the same
observed history and censoring rule. $P_i$ releases the distinction
at entry. $Q_i$ keeps it across the passage. In the spelling trial
$Q_i$ can itself be the whole policy limited by $K/W$. Suppose the
unknown propensity to retain is $\theta$. A decision about retention
is drawn in the model of the path, once per episode. Computation sums
over both possibilities. The observed outcome need never be labeled
with its supposed cause.

For $n$ complete observed episodes, let $A_{n,k}$ sum the likelihoods
of all assignments retaining exactly $k$ of them. An assignment uses
the corresponding $P_i$ or $Q_i$ mass of each actual episode. Its
policies can use past observations. They must have specified their
probabilities before seeing each next outcome, with no hidden change
of their subsequent predictions depending on an unrecorded assignment.
If the latter matters, the count alone is insufficient.

Use equal prior mass for the $n+1$ counts, then equal mass within
each count. This is one explicit modeling choice. It is consistent
when an observation is added. Each particular assignment has weight
$k!(n-k)!/(n+1)!$. Its two children divide this in the proportions
$(n+1-k):(k+1)$. The two terms in the recurrence are the two actual
ways to reach the next count.

$$
\begin{aligned}
 R_{n,k}&=k!(n-k)!\,A_{n,k}, & R_{0,0}&=1, \\
 R_{n+1,k}&=(n+1-k)P_{n+1}R_{n,k}+kQ_{n+1}R_{n,k-1},\\
 \hat\theta_n&=\frac{\sum_k(k+1)R_{n,k}}{(n+2)\sum_k R_{n,k}} .
\end{aligned}
$$

Omit out-of-range terms. The next gate follows by adding the children.
Common denominators in the incoming widths can again be removed.
If the two policies agree throughout, the count prior stays uniform.
Evidence for either can reduce or increase preservation. A decline
does not by itself erase the old spelling from the graph.

With $c_k=A_{n,k}/\binom nk$, a fixed share has joint likelihood

$$
 L_\theta=\sum_k\binom nk\theta^k(1-\theta)^{n-k}c_k,
 \qquad L_*=\frac{1}{n+1}\sum_k c_k.
$$

The first expression is an average of nonnegative terms and is
bounded by their sum. Hence $\ln L_\theta-\ln L_*\le\ln(n+1)$ on
positive paths, for **every** constant $\theta$, including the
best one in hindsight. [AdmissionCounts](../lean/HolonicsResearch/HNN/AdmissionCounts.lean)
checks prior consistency, the interior update, the summed gate and
the bound in nats. This compares ideal path probabilities. It gives
no free guarantee against a changing oracle, or after rounding,
forgetting bins or selecting the episodes using future evidence.

This is an exact reference law for a finite passage class. Retaining
all $n+1$ bins costs growing memory and linear work per update even
before accounting for the length of the products. A coarse version
must price the evidence it merges. It should earn that compression
on subsequent observed returns. The p36 experiment below used the
admission fixed in advance. No retention parameters were trained on
the answer panel.

The same reasoning suggests a location for a higher level. For a
clause, two paths can share most words yet disagree about who owes
a response to whom. Split by the still-open relation and ask what
closes it, where, and after how much intervening material. Aggregate
intervening spelling choices as interior paths. A release cancels
this distinction only if the subsequent return law can no longer
justify carrying it. A single externally observed closure can teach
many lower choices, but it enters the account for that relation once.


## A restricted trial in C

Read an already saved, two-level Athena. The first letter of a new
word must have been issued normally and the preceding separator must
actually have closed into level one. This deliberately leaves the
first-letter problem open. At that moment visit every payment of
the upper Simplex's active contexts of depth greater than one, after
earlier lenders. Single-unit contexts, stretches, ground, unmatched
initials and unusable spellings leave their shares with the writer.
There is no scan of the entire vocabulary. Two contexts paying the
same spelling both contribute. The sum of admitted cells is $K$.
It is a share of contextual support, **not** a fitted probability
that the alternative policy is correct.

Keep those offers until the unit changes, the prefix loses every path
or a joint zero is encountered. On each step compare endings and
continuations together. A terminal spelling pays toward eligible
separators in proportion to their current spare widths. Only live
text cells above the one-cell reserve can move. Reallocate them
with one carried division. Keep every protected width and return
to the writer when no allocation is possible. This constructs an
alternative next-byte policy from a limited set of paths. Eligibility,
reserves and fallbacks make it different from a literal projection
of the whole upper distribution.

The reference reader measures the full issued partition including all
later constraints. The free reader spends the actual carried remainder
once on its own partition, then follows its own letter in all organs.
The reference contributes only the output length in a free trial.
Each row starts in a separate process. The training executable has no
new modes. All seven readings use the same initial checkpoint.

| Reading | Intervention |
|---|---|
| issued | Original choice |
| retain | Set the text release share to zero |
| release | Return all spare text toward incoming flow |
| reset | Renew the same $K/W$ before every letter of an admission |
| path | Carry the posterior within the word |
| time-path | Weight each offer by its length at admission, with the same grant |
| both | Full text release followed by the path experiment |

The time control counts remaining decisions at admission, including a
terminal decision. It tests a specific length bias. It does not
estimate a survival law. Posterior weights advance after each
observation. All long-path products and the endpoint correction
use exact arithmetic. There is no change to training and no forced
unit closure.

Given a state, the original checkpoint report, its complete input
panel and the first curriculum part, these commands reproduce the
readings. Run on private storage under the usual host allocation.
The first file selects the very rows with archived price receipts.

```bash
make build/face_read
build/face_read check
awk '/^gauge choices=/{sub(/^gauge choices=/,"");print $1}' "$report/ask.err" > priced
awk -F '\t' 'NR==FNR {k[$1]=1; next} $1 in k' priced "$panel" > selected.tsv
build/face_read "$state" selected.tsv > rows
python3 tools/face_report.py "$report" rows
build/face_read "$state" "$panel" issued retain release reset path time-path both > free
python3 tools/face_writes.py "$first" "$report" free
```

## December 22 reading on p36

This is a development panel. No new hearing was performed. The
initial reference was the two-level state after 4,831,838,208 input
octets at 7d999cdcf. The first experiment has two relevant baselines.
The prescribed passage gauge forks a fresh child for each price.
Free writing in the archived panel reused two workers across questions.

### A prior question could change the next answer

A fresh process and a reused worker produced identical long writes
only 37 times in 224 before the repair. The native question function,
run on the two original static strides, reproduced the archived
224 raw writes and the displayed 1,678 short answers. Run fresh on
each long row it instead reproduced all 224 baseline writes from
the experimental reader. Thus the discrepancy was present without
the experimental projection. Repeating the same first prose prompt
twice, then after a different question, gave three different openings
in one native worker.

The prompt is observed at the first locale vote. Only at the first
unit closure does [lend_said](../src/holarchy/holarchy.c) copy the
prompt into the writing buffer. An absolute cursor initialized on
the earlier vote could use the **previous question's** offset. Even
a clean initial zero could charge the copied prompt a second time.
[The repair](../src/holarchy/locale.c) counts completed reply units
relative to the current prompt boundary and clears the old boundary
on reset and on returning to hearing.

Replaying both schedules then gave **224 identical pairs**. All three
repetitions agreed on the whole 2,993-byte answer. Under the two
reused workers 239 short displays changed. Arithmetic stayed 832/832,
quotients 8/8, word problems 6/6, clauses 384/384, longer dependencies
16/65 and bindings 46/61. Bracket closure was 152/240 in both, with
seven gains and seven losses. Exact open-prefix completions went from
3 to 4. Equal totals can hide different answers.

The other missing origin was in [the hold](../src/hold/hold.c).
For two equal batches on 16 lanes with window 16, continuous retirement
kept 128 units from each batch. Reload after clipping reduced the
second share to 64 at length 32 or 48 at length 40. The new header
retains the actual count before clipping. Both controls now reproduce
128/128 including order, and a three-part Athena hearing with a bounded
window checks identical saved bytes and 96 subsequent decisions.
[The migration contract](../README.md#using-an-instance) describes the
unknown first origin on older states. This repairs the bookkeeping.
It does not prove unbiased sampling by the thinning algorithm.

### What the path does

The original trace matched the archived incoming flow and issued
width at every one of 110,683 positions on 220 passages. Four
references encountered zero incoming mass. One occurred inside an
admission, which ends there. Protected exits retain their widths
and no extra support is opened. The following comparisons distinguish
the original experiment from repeating it after the cursor repair.
Prices are bits per reference byte, including the measurement reserve.
Wins compare exact products with each column's own baseline.

| Reading | Original price | Wins /220 | Repaired price | Wins /220 |
|---|---:|---:|---:|---:|
| Issued | 2.14240 | — | 2.14389 | — |
| Retain | 2.49719 | 2 | 2.49509 | 2 |
| Release | 2.06434 | 217 | 2.06195 | 217 |
| Pure upper proposal | 2.83478 | 0 | 2.83606 | 0 |
| Reset | 2.11644 | 218 | 2.11804 | 219 |
| Path | 2.11022 | 216 | 2.11192 | 216 |
| Time-path | 2.10983 | 216 | 2.11154 | 216 |
| Both | 2.03770 | 219 | 2.03561 | 219 |

The carried and reset alternatives agree at every one
of the 15,423 admissions. Their whole difference appears on the
46,459 later covered positions, where carrying the evidence saved
14.836 millibits per covered byte before the repair. It won 152 of
220 whole passages against resetting. Length bias gave a much smaller
change of 0.388 millibits per byte over the event mixture. Taking
the raw alternative as the sole policy lost on every passage.
The possible information is useful in combination with the lower
forecast and unreliable as a replacement.

On this panel, *unmarked* means no literal training overlap was
marked by the 32-byte comparison in the checkpoint's full report.
This qualifies the overlap claim. No independence or novelty of the
underlying ideas follows.

On the repaired run all incoming flows, episode identifiers,
ages, initial payments and path counts matched the original trace.
Native clamping agreed with the recomputed base at every position
on each build. The repair changed 68,751 base widths. Its price alone
rose by 1.487 millibits per byte, with 98 wins, 37 ties and 85 losses.
The control changes the forecasts. It does not guarantee a price gain.

The combined proposal saved 108.284 millibits per byte after the
repair, about 0.07506 nats. The only loss in either comparison was
wiki:4. On the 99 unmarked passages (50,305 bytes) it reduced
2.25398 to 2.13833 bits per byte, with 99 wins. Relative to full
release it saved another 26.343 millibits per byte and won 215/220.
Carrying the proposed share beat renewing it on 150/220 and saved
14.586 millibits per later covered byte. The observation establishes
a price effect at supplied prefixes. The case for preferring a
time-weighted proposal remains weak.

### Free writing and the decision

In the original seven-way test the largest-drive fallback fired
zero times on 1,258,229 long-form byte decisions. No output byte
below eight occurred. Each condition used the same 224 prompts,
179,747 issued bytes and its own evolving prefix. The source check
covers only 88 of these rows. It classifies trigrams in the three
thirds of the reference length. This is a check on broad source
identity. It cannot decide whether an answer keeps a promise or
refers to the right participant.

| Reading | Correct thirds /264 | All three /88 | Changes /176 | Parsed Python lines | Nearer dialogue /8 |
|---|---:|---:|---:|---:|---:|
| Original archive, reused workers | 142 | 26 | 76 | 10/106 | 5 |
| Original, fresh | 134 | 25 | 78 | 13/124 | 4 |
| Retain | 137 | 25 | 84 | 10/68 | 2 |
| Release | 131 | 27 | 80 | 8/130 | 5 |
| Reset | 131 | 30 | 70 | 10/109 | 3 |
| Path | 132 | 28 | 75 | 17/120 | 2 |
| Time-path | 126 | 24 | 74 | 6/107 | 6 |
| Both | 135 | 30 | 75 | 16/119 | 6 |
| Repaired, fresh or reused | 136 | 25 | 76 | 9/111 | 2 |
| Repaired plus both | 126 | 28 | 73 | 9/121 | 3 |

On the repaired baseline, fewer jumps coexisted with ten fewer correct
thirds. A passage can stay consistently in the wrong source. In the
combined run the longest constant byte run dropped from 165 to 59.
Both had zero bytes below eight. The improvement in texture does
not settle the question of what was said.

In the seven original fresh short arms all 832 arithmetic answers,
8 quotients, 6 word problems and 384 clause answers remained correct.
Here the arms use the original writer before the cursor repair.

| Reading | Longer /65 | Bindings /61 | Names /48 | Bracket closures /240 |
|---|---:|---:|---:|---:|
| Issued | 16 | 46 | 27 | 153 |
| Retain | 16 | 46 | 27 | 155 |
| Release | 14 | 45 | 26 | 134 |
| Reset | 16 | 46 | 28 | 150 |
| Path | 16 | 46 | 28 | 149 |
| Time-path | 16 | 46 | 28 | 152 |
| Both | 15 | 44 | 24 | 144 |

Only 772 of the original fresh short answers matched the reused
worker's complete answer bytes. A correct prefix can be followed
by a different continuation. On the repaired baseline the short
results reported above use two workers. The repaired follow-up
repeats the supplied comparisons and the combined long proposal.
It does not rerun all seven short arms.

The short-arm replay took 21m33s elapsed using four concurrent
children and one parent. It accumulated 49m16s system CPU time
against 23m22s user time. It makes 11,746 fresh processes against
one loaded checkpoint. The sparse visitor avoids materializing all
1,696,366 upper ports per letter. Snapshot isolation still has a
large cost. Test exact equivalence before reusing workers across
experimental readings.

The original combined policy could begin a valid import and then
mix documentation and invented identifiers. A duck problem switched
to candies and a function definition. The license continuation broke
off into unrelated syntax. A few more well-formed stretches fail the
test of maintaining the same subject through a return.

**Keep the two origin repairs. Keep the projection experimental.**
Lower cost is evidence about prediction at the given prefixes.
This comparison does not justify removing all duration effects,
capping the locale, speaking only from the upper level, or crediting
the changes with a solution to discourse. The release experiment
also leaves the initial band split intact.

The original pilot used a read visitor which refreshed scratch.
The committed visitor uses private scratch and reads absent tubes
as zero. The initial long baseline matched fresh native issue
byte for byte. Treat the repeated study as a check on the repaired
build. No images or sound were regraded here. No previously saved
instance was rewritten.

### What to try next

1. Require a question to give the same answer alone, after a different
   prompt, and on another worker. Check the ordered populations,
   unfinished episodes, remaining rank and answers across a reload.
   A prompt enters once, and each reply closure is charged once.
2. Keep the spelling reader external. Compare execution against
   retention at one larger boundary in real text. For example,
   a named transfer opens a relation between agent, object and
   recipient. Use matched prompts with only the two roles exchanged.
   Price which participant is named on return, whether the thread
   ended, and the intervening length. Preserve the same lower writing
   and the same initial remainder in both arms. A topic detector alone
   cannot distinguish the exchange.
3. Learn admission from previously completed, externally observed
   episodes in training order. Keep an arm that erases the relation
   at the same boundary and an arm that knows the marginal delays
   without their destinations. Test on new documents and withheld
   speakers. A successful return should move when roles exchange,
   survive irrelevant material and close when it has been discharged.
   Charge any new state for its memory and price. Keep a record of
   unanswered and censored episodes.
4. Advance to another trained scale only after the comparison survives
   the writing checks, a direct read of the continuations, short
   controls, sensory checks and stop/resume equality. A good price
   under supplied prefixes is insufficient to promote a writer.

The existing [cut bound](../lean/HolonicsResearch/HNN/Homeostasis.lean)
constrains sustainable flux. [Context equivalence](../lean/HolonicsResearch/HNN/MyhillDyck.lean)
suggests how to test a proposed quotient, and the
[pruning lemmas](../lean/HolonicsResearch/HNN/MatroidPruning.lean)
can rule out repairs under explicit extension hypotheses. Good
independent proof tasks include identifying the hypotheses under which
a deletion is irreversible and bounding the error of merging adjacent
retention counts. The empirical question is whether those hypotheses
hold for the actual update and exposure schedule.
