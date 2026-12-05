# Nothing leaks to nothing, a coupling runs between levels as a swing, and two receivers hold the lcm and share the gcd

[derived, proved and measured; a thread of December 5, answering three asks of the recomposition lead] Status: three
derivations on the lead's information reading: (a) a conservation law under coupling, to replace the stores' halving; (b) a
unit as a crossing with a mass, with renormalization as the map between levels; (c) what a receiver of a given fold holds,
and how two receivers' holdings relate.
Lean: `HolonicsResearch/HNN/CrossingsAndFolds`. Receipt: `folds.py` with its output.

Neighbours: `Geometry/RingContact` (a fold reads a mode whole or not at all; coprime switches), `Foundation/Standing`
(`standing.rotation-never-extinct`: a lossless transport redistributes a difference and never removes it),
`HNN/LeakingStore`, `HNN/NestedEvidence` (a joint counted twice), `Geometry/Crystallographic` and
`Geometry/ConicsInLattices` (the three swings; the logarithm is a boost's time).

## (a) Nothing leaks to nothing

**On counts.** Give every site a parent. Each site keeps `c − l` and its parent receives `l`. The total over all sites is
unchanged for every choice of leaks `l ≤ c` (`leak_to_parent_keeps_the_total`). Halving is one case: a site keeps
`⌊c/2⌋` and passes `c − ⌊c/2⌋` up, and nothing is lost to rounding (`halving_passes_half_up`).

**On modes.** A skew coupling does no work, `Σᵢⱼ xᵢKᵢⱼxⱼ = 0` (`skew_does_no_work`). Give each mode a damping `dᵢ ≥ 0` and
route the absorbed power `2Σ dᵢxᵢ²` into a receiving store `e`. Then the rate of `Σ xᵢ² + e` is zero
(`absorbed_power_drives_the_receiver`). What a mode absorbs (its `Re A`, its heat) is exactly what the receiver gains.

**What the receipt shows, and the one condition it adds.** A tower of five sites (three leaves, one pair, one top) takes 1,080
units of arrivals over 40 ticks.
- With the rest passed up, it holds all 1,080; plain halving holds 27.
- Of those 1,080, the top holds 1,018.

Passing up without a way back piles the charge at the top. A medium that transports must close: the top's charge has to drive
something below it (a rate, a pump, the next arrivals) for the flow to be a cycle and not a sink. This is the closure gap of
the engine's guide in one number.

## (b) A unit is a crossing with a mass, and a coupling runs between levels as a swing

**The mass.** What a crossing carries upward that its parts did not predict is
`log p(joint)/(p(one)·p(other))`, the pointwise mutual information of the two readings. Its mean is their mutual
information. A coarser fold can only lower it (data processing). The receipt checks this on 8,000 random states and four fold
pairs, with no violation.

**The map between levels.** A coupling read at one level and again at the next changes by a step. In the inverse-coupling
chart, the step is the action of a `2 × 2` matrix, and the three swings are the three kinds of running:

| Swing | Step | After `k` levels of ratio `b` | Name in field theory |
|---|---|---|---|
| boost | `g ↦ bʸ g` | `(bᵏ)ʸ g`, a power of the scale (`relevant_runs_as_a_power`) | relevant (`y > 0`) or irrelevant (`y < 0`) |
| shear | `g ↦ g/(1 − βg)`, the action of `[[1, 0], [−β, 1]]` | `1/g` moved by `kβ = β log(bᵏ)/log b` (`marginal_step_is_a_shear`, `marginal_runs_by_the_log_of_scale`) | marginal: logarithmic running, a pole at `k = 1/(βg₀)` |
| turn | a step of finite order | returns after its order of levels | a limit cycle: discrete scale invariance (Efimov; from training) |

The receipt runs the shear exactly: `g₀ = 1/2`, `β = 1/10` gives `1/g = 2, 19/10, 9/5, 17/10, …`, a fall of `1/10` a level,
and the pole sits at level `20`.

So a unit has no invariant length. What stays the same from level to level is the exponent `y`, or the shear's `β`: a
property of the shape. The logarithm in marginal running is the shear counted in levels, and that is the same logarithm as
the boost's time under a hyperbola (`Geometry/ConicsInLattices`).

A coupling is "non-renormalizable" when it is irrelevant read upward, so it grows read downward. That is a failure only with
no finest level. A tower with a finest grain reads it at that grain, where it is finite.

## (c) What a receiver holds, and what two receivers share

A receiver that reads a ring mod `a` holds the state's quotient by `a`. Two receivers, mod `a` and mod `b`:

- **together** they hold the state mod `lcm(a, b)` (`joint_reading_is_lcm`), and the pairs they can see number exactly
  `lcm(a, b)` of the `ab` (`joint_states_number_lcm`);
- **each** holds the state mod `gcd(a, b)` (`shared_reading_is_gcd`);
- **on a uniform state** they hold `log a` and `log b`, together `log lcm`, and share
  `log a + log b − log lcm = log gcd` nats (`holdings_add_like_quotients`). Coprime rings share nothing.

On any state, the shared part is at least the gcd reading's entropy. The receipt checks this for five pairs over 2,000
random states each, all at or above it, and equal on the uniform state. Coprime rings on a non-uniform state still share
something, through the state's own correlations (at least `0.165` nats over the draws for `5, 7`). That is the crossing's
mass of (b), not a common factor.

## What this gives the build

- (a): replace the stores' halving by a leak to a parent, and give the top a path back down. The total is then an invariant
  the engine can check every lap.
- (b): read a unit's mass as the crossing's mutual information, in the level above's own unit. Classify each coupling between
  levels by its swing: boost (power), shear (logarithm), turn (cycle).
- (c): a level's information is a set of quotients, one per receiver. The two numbers to read between two rings are
  `log lcm` (held together) and `log gcd` (shared).

## Limits

- The data-processing step of (b) and the bound "shared ≥ gcd reading" of (c) on non-uniform states are standard (from
  training) and measured here, not proved in Lean. The Lean holds the uniform identity and the quotient structure, which hold
  for every state.
- The turn row of (b) cites Efimov's discrete scale invariance from training. The integer case closes by the twelfth step
  (`Geometry/ConicsInLattices`).
