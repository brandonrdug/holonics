# What can cross a change of instrument?

A receiver has learned on a chart X. A second instrument reports Y. It may
observe more channels or fewer, run early or late, or make two distinctions
coincide. Which of the original comparisons can it still make?

The [exposure and cohort experiments](CROSSINGS.md) asked whether to retain
a distinction on the next opportunity. This experiment gives a preceding
question an exact answer in a restricted setting. What distinguishes two
configurations **at all**, given the encounters the receiver has witnessed?
The instruments here are linear. The learner gets occasional paired
measurements. It receives neither the coefficients of the instrument nor
labels for calibration.

For example, suppose the measurements so far are

    Y       X
    4       1 3
    4       3 1

After the first observation the simplest linear reading of 8 was (2,6).
After the second, neither original cell is individually identifiable.
The sum still is. An observation can increase the available evidence
while reducing what the receiver is entitled to claim.

## A relation and its two boundaries

[Relation](../src/transport/relation.c) holds the rational span R of
the pairs (y,x). Let

    D = {y | some x has (y,x) in R}
    K = {x | (0,x) is in R}.

For y outside D the machine declines to say. For y in D it knows **one
class of outputs** x + K. A covector f on X gives the same value on
every compatible pair at a given input exactly when f vanishes on K.
A normalised count, a name and a thresholded decision are later readings.
A guarantee about f need not extend to those.

Reversing the roles also gives a kernel on D. Factoring out the two losses
gives an isomorphism of the surviving spaces. For two relations R then S,
a hidden displacement at the far boundary has precisely the form

    K(S ∘ R) = {z | some h in K(R) has (h,z) in S}.

Thus even the propagation of a lost distinction depends on which intermediate
states are reachable. Composition is associative. These statements hold for
the linear span. Intersecting one particular fibre with a positivity cone or
with the whole lattice can restrict it further.

### Reading an ordered passage

Let β be a bilinear reading of two ordered turns, for example the oriented
area in a pair of channels. The sum over all ordered pairs in any passage
survives exactly when

    β(h,x) = β(x,h) = 0

for every hidden h and every supported x on the output chart. Necessity
already appears on passages of length two. Sufficiency follows by adding
the contributions across a temporal cut. Read (0,1) then (1,0), or the
two in reverse. A sensor that adds the channels hears 1,1 both ways.
Even the original two channel totals coincide. The original directed
area changes sign. The test is stronger than preserving totals.

[Relation.lean](../lean/HolonicsResearch/HNN/Relation.lean) formalises
the fibre, the two kernels, composition, the dual test, arbitrary passages
and the area counterexample. The underlying
[ordered contact](../lean/HolonicsResearch/HNN/OrderedContact.lean) crosses
a cut with its two masses and their exterior product.

### What the machine actually keeps

Write the pivot rows as uᵢ, with uᵢ at pivot pⱼ equal to d if i=j and zero
otherwise. The common d is positive. For a paired arrival h compute

    z = d h − Σ h[pᵢ] uᵢ.

A zero residual costs no new row. Otherwise take the first occupied place p,
reading Y before X. Orient z so that e = z[p] is positive. The new row is z.
The old rows become (e uᵢ − uᵢ[p] z) / d. The new unit is e. This is
fraction-free elimination. Every division in the update is checked. Rows
whose pivots lie in X are exactly a basis of K. It is possible for a pivot
in Y to arrive after several in X.

A query on Y reduces (y,0). The residual on Y tests support. Its negative
on X gives a representative divided by d. Reducing (0,x) gives the **same**
representative on X for an original observation. This section sets the
pivots of K to zero. Those zeroes specify a convention for choosing a representative.
A second section minimises the squared amplitude of the representative in
the supplied chart. Start with the identity P. For each loss direction v
let w be an integral representative of P v. Apply

    P ← P − w wᵀ / ⟨w,w⟩.

The matrix is kept over a common denominator. The tests check symmetry,
idempotence, trace and action on the entire independently computed kernel.
Lean proves the projection step and uniqueness of the normal representative
by the orthogonal energy identity. The two sections choose the same class.
The geometry of the later learner can distinguish their representatives.

[Counts and pairs](../src/number/number.h) widen with the values. On closing,
cancel a common factor and compile a register read when possible. The public
port release accepts only nonnegative whole results that fit. The exact
read remains available for fractions, negative directions and values beyond
a register. The state has at most dim Y + dim X rows. There is no constant
bound on the number of places in a coefficient.

## A radix that the receiver was never given

One test instrument reads yᵢ = w xᵢ + xᵢ₊₁ around a cycle of n channels.
Define a fold starting at zero by Fᵢ₊₁ = yᵢ − w Fᵢ. The original recurrence
unrolls to

    Fₙ = (1 − (−w)ⁿ) x₀.

For periodic integral y, **one divisibility test is necessary and sufficient**
for an integral periodic lift. When the factor is zero the fold must vanish.
This is the theorem `compatible` in Relation.lean. A lift here can have either
orientation. Nonnegative physical cells impose a further condition.

At w = 1 there is exactly one invisible alternating mode when n is even.
Odd n preserves the signal over the rationals but can still demand halves.
At w = 2 the factor has magnitude 2ⁿ−1 or 2ⁿ+1, the two closures in the number
library. On the 28-channel paired data the pivot scale reached 194 binary
places. Cancellation left 28. Applying the same learner to unit observations
recovers the denominator 268,435,455. The tests also exercise a decimal
cycle whose closing factor exceeds a single register. No formula for the
instrument occurs in the fit.

A rationally possible impulse may still fail a whole release. Erasing
its low places or choosing another radix before testing closure can change
what is admitted. This is independent of any assertion about normality of
an infinite digit sequence.

## Evidence that survives the loss of one receipt

The least span containing all observations takes even an isolated contrary
measurement literally. It can therefore turn a single fault into a permanent
loss. The `witnessed` option asks for the subspace

    U = ⋂ᵢ span{vⱼ | j ≠ i},     vⱼ = (yⱼ,xⱼ).

Index **occurrences**. A repeated observation can support the first one.
Deleting an occurrence from a dependent row leaves the independent basis
intact. Deleting a basis member leaves the coordinate hyperplane together
with all the additional rows. That member can be recovered precisely when
one of the additional rows has a nonzero coefficient there.

The [streaming calculation](../src/transport/relation.c) gives each new
independent pair a unit coordinate in a second relation. A dependent pair
then has a unique expansion in those coordinates. Release the as yet
unconfirmed basis members it uses. Pending independent pairs occupy at most
one basis. Retain the coordinate map as the basis grows. A receipt that
introduces new directions does not corroborate itself.

[Corroboration.lean](../lean/HolonicsResearch/HNN/Corroboration.lean) proves
that this bank is exactly the intersection, first in basis coordinates
and then through an arbitrary injective linear map into physical space.
It also proves the following guarantee. Suppose one admitted observation is
arbitrary, every other one belongs to S, and the others still span S after
any one of them is removed. Then U = S. For the upper bound, omit the faulty
observation. For the lower bound, the good observations remaining after any
omission still suffice. Two matching faults can corroborate each other.
The guarantee is about **admitted observations**, conditional on alignment.
It gives no bound on the damage one fault can do to a different upstream
decision.

## Which events belong together?

In the [alignment experiment](../src/transport/alignment.c) both series
are observed at the same external ticks. The receiver has no marker that
an event is new and receives no paired index. At time t let h be bitlength(t).
Try delays zero through h−1 in both directions as they become available.
Positive lag j pairs current Y with X from j ticks ago. Negative lag does
the converse. Neither uses a future observation.

A candidate keeps a joint relation and the rank of X alone. Its common
dimension is rank(X) − dim K. A new independent pair can enlarge the
domain or expose a loss. It cannot confirm itself. A dependent observation
with a **nonzero shared component** confirms the current reading. A new
loss clears past confirmations and adds one refutation. A delay may speak
when confirmations exceed refutations by more than

    2 (bitlength(t) + bitlength(1 + |j|)).

Choose the unique highest common dimension among those that may speak.
A tie stays silent. This fee is a heuristic for timing. The likelihood
bound for the separate exposure account does not apply here.

The timing relation carries past mistakes. It may have spent thousands of
ticks pairing the wrong events before its delay became appropriate. A
separate spatial relation receives pairs only after they have lived through
a sustained alignment. Each selected pair waits for h² places, with h
evaluated as the queue advances. Losing the selection discards the queue.
The search starts a new generation if all shared dimensions vanish after
registration, or a refuted clock cannot recover through an interval.
The established spatial relation persists. A query reports no correspondence
without an eligible delay. This separation assumes that the spatial
relationship can outlive its timing. A change of the sensor itself may
invalidate that assumption.

This is one concrete use of two time scales. An epoch is an interval on
which a time assignment can be checked. A longer history accumulates the
spatial information that survived several such checks. The clocks have no
fixed wall duration. A very late alignment, a nonstationary sensor or
irreducible ambiguity can still leave a question unanswered.

## Experiments

Run the following from a built checkout. The recording and image directories
are the same as in [the original path experiments](TRANSPORT.md).

```sh
python3 tools/gesture_panel.py "$RECORDINGS" "$MNIST" > "$WORK/joint.paths"
python3 tools/relation_panel.py build/transport "$WORK/joint.paths"
python3 tools/relation_panel.py build/transport "$WORK/joint.paths" ink
python3 tools/relation_panel.py build/transport "$WORK/joint.paths" clock
```

### A new instrument learned on another family of examples

The [harness](../tools/relation_panel.py) supplies simultaneous views of the
first 2,500 training images, stripped of labels. Each has 16 rows of 28
channels. The new chart then reads speech. The original classifier learns
from 2,500 labelled recordings and answers the 500 from one held speaker.
Repeat for all six. The reverse experiment calibrates with 3,000 unlabelled
recordings, teaches the original 2,500 images and asks the first 500 test
images. Labels never enter calibration. The public channel laws are
fixtures of this test. There is no paired speech-image example.

* **Weighted** reports 2xᵢ + xᵢ₊₁. **Mirrored** reports the same values
  from the opposite mounting order.
* **Cycle** reports xᵢ + xᵢ₊₁ around the circle.
* **Pairs** reports the sum over each disjoint pair of neighbouring cells.

The native scores were 2,556 speech and 438 ink. Direct asks that native fit
on the new coordinates, duplicating each sum in the pairs case to fit the
old width. Common projects native teaching inputs and reads new test inputs
in the pivot section. Same sensor teaches and tests entirely in the new
chart. All three use the same margin rule. The last column counts identical
choices with the original native decisions, including original mistakes.

| Task | Instrument | Lost dimensions | Direct | Common | Same sensor | Common agrees with native |
|---|---|---:|---:|---:|---:|---:|
| Speech | Weighted | 0 | 2,575 | 2,556 | 2,534 | 3,000 / 3,000 |
| Speech | Mirrored | 0 | 559 | 2,556 | 2,534 | 3,000 / 3,000 |
| Speech | Cycle | 1 | 2,538 | 2,487 | 2,529 | 2,626 / 3,000 |
| Speech | Pairs | 14 | 2,487 | 2,532 | 2,507 | 2,742 / 3,000 |
| Ink | Weighted | 0 | 440 | 438 | 440 | 500 / 500 |
| Ink | Mirrored | 0 | 176 | 438 | 440 | 500 / 500 |
| Ink | Cycle | 1 | 438 | 440 | 439 | 495 / 500 |
| Ink | Pairs | 14 | 443 | 442 | 443 | 490 / 500 |

The raw impulse is recovered in both lossless cases. The original answers
are exactly restored, including in the case where accepting the changed
instrument directly scored better. A fixed misalignment of one row in
calibration wiped out all common dimensions in each of the eight trials.
At row 9,844 in the image calibration, Cycle had input rank 27 with no
known loss. At row 21,157 its input rank was still 27, and the first loss
became observable. Apparent uniqueness can last a long time on a sparse
set of stimuli.

### The same information with two geometries

In the following control give both sections the same denominator before
releasing to a path. Split signed responses into the two halves of a pair.
Cycle requires both halves. Pairs uses nonnegative responses throughout.
Both representations make predictions before hearing every teaching label.
The normal section earns authority if it saves more errors on disagreements
than the binary width of the decisive count. The original
[Evidence](../src/transport/transport.h) rule also lapses during a long
absence of decisive comparisons. No held answer enters the selection.

| Task | Instrument | Pivot | Normal | Chosen | Normal selected | Choices changed |
|---|---|---:|---:|---:|---:|---:|
| Speech | Cycle | 2,487 | 2,543 | 2,543 | 6 of 6 | 336 |
| Speech | Pairs | 2,532 | 2,509 | 2,510 | 5 of 6 | 186 |
| Ink | Cycle | 440 | 439 | 440 | 0 of 1 | 1 |
| Ink | Pairs | 442 | 441 | 442 | 0 of 1 | 7 |

The normal section helps the cycle reader. It can spread a deficit over all
the channels instead of concentrating dependence on the first. It loses
on paired sums, despite earning a grant in five speech fits. The result is
a counterexample to assuming that the locally preferred section will
transfer to a new speaker.

### Changing delay with partial instruments

In the clock run Y is the mirrored weighted sensor. On the 40,000 calibration
rows take a delay of +3 for 10,000 rows, then −4 through 15,000, then +7.
Before applying the instrument, silence coordinates whose zero-based index
modulo three equals the current interval index. No single interval contains
a complete reading. Only the simultaneous sequences go to the learner.
The final 48,000 speech rows are untouched until query time.

| Row | Selected delay | Common dimensions at this delay | Accumulated input rank | Accumulated loss |
|---:|---:|---:|---:|---:|
| 10,000 | +3 | 18 | 18 | 0 |
| 10,100 | −4 | 7 | 18 | 0 |
| 15,000 | −4 | 7 | 26 | 0 |
| 15,200 | silent | 0 | 26 | 0 |
| 15,800 | +7 | 16 | 26 | 0 |
| 22,500 | +7 | 19 | 28 | 0 |
| 40,000 | +7 | 19 | 28 | 0 |

Each of the 1,344,000 speech cells was recovered. These are the same
recordings as above. The check compares every coordinate. It is a test
of chart transport on a reused speech sample.
With delay +35 outside this search's range the receiver declined registration.

Add one to the new instrument's channel 17 at row 25,001. The ordinary
spatial span acquires one hidden dimension. Its chosen representative
equals the original on 29,813 of 48,000 rows. Requiring corroboration
restores all 48,000. Repeat the same fault at 28,001 as well and the
witnessed span too has one hidden dimension, with 29,813 equal. This
experiment is exact, deliberately constructed, and does not show general
denoising or recovery of arbitrary nonlinear sensory laws.

Two failures shaped the clock. On an earlier changing-delay run, keeping
7,555 old confirmations after their basis shrank to a single shared direction
caused the old delay to miss the entire middle interval. On the masked
run, importing the whole history of a newly winning delay carried its
earlier false pairings into the spatial span. Only 270 of 48,000 output
representatives still equalled the original. These are the reasons for
resetting the permission to speak and for the separate admission queue.

## Small checks

```sh
build/transport relation <<'END'
1 2
hear 4 1 3
preserves 1 0 0 0
hear 4 3 1
preserves 1 0 0 0
preserves 1 0 1 0
normal
seal
read 9
project 4 5
END
```

The first line gives the two chart widths. `hear` takes Y then X.
`preserves` takes the positive and negative parts of a covector in adjacent
pairs. Its three answers here are 1, 0 and 1. `normal` returns the two
rows of the orthogonal projector, each with denominator two and numerators
1,1. `read` and `project` agree at (0,9) in the pivot section. A leading
denominator of zero means no supported reading. `rank` prints input rank,
lost dimension and width of the internal scale.

`transport align` uses the same chart widths. Its `hear` takes the readings
at a common external tick. `clock` reports the timing counters and ranks.
`read` asks the accumulated spatial relation and `local` asks the selected
delay's own trial relation. `seal` requires an earned unique delay. Add
`witnessed` to either command to require single-deletion support. The
[small controls](../tools/test_transport.py) compare with independent
rational batch elimination, explicit deletion of each row, a repeated
query, reversed order, large pivots and a stream on which every tested
delay is equally plausible.
