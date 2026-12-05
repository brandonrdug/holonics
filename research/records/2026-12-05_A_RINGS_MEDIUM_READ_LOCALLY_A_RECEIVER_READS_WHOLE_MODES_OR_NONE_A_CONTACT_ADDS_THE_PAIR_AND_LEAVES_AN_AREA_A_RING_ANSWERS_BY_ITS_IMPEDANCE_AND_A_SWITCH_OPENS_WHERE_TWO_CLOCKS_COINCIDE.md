# A ring's medium read locally: a receiver reads whole modes or none, a contact adds the pair and leaves an area, a ring answers by its impedance, and a switch opens where two clocks coincide

[derived and proved; a thread of December 5, written to the level-0 lead's five asks for a medium built on the ring records of
this day] Status: five statements the level can use, each with its Lean and the read at a saved state that tests it. Lean:
`HolonicsResearch/Geometry/RingContact`, beside `ShiftClock`, `RingMoves`, `RingGroup`, `RingFold`, `RingGauge` and
`HNN/NestedEvidence`. Nothing here is run.

A ring's state is a function on its sites. Every move acts about the state's own origin: the word `W(s, c)` (shift by `s`, clock
`c` read at the shift's midpoint), the dilation by a unit, Fourier's turn. No site is looked up by position and no table is
addressed by content. A sum is a shift driven by a source and a product a dilation driven by a source (the record of the
three engines, §7).

## 1. A receiver reads whole modes or none

A receiver that cannot tell apart the points of a subgroup `K` reads a state `f` by its fold, `(Pf)(x) = Σ_(t∈K) f(x + t)`.

- **A mode `ψ` folds to `|K|·ψ` when it is constant on `K`, and to zero otherwise** (`fold_mode`). The receiver's precision is a
  subgroup, not a tolerance, and the cut is clean. A mode below the receiver's resolution cancels around its fibre: it is not
  approximated, it is absent, heat to that receiver.
- The fold follows every shift (`fold_shift`) and every clock whose character is constant on `K` (`fold_clock`).
- On a ring of `n = m·d` sites read at `m`, `K` is the multiples of `m`, and the modes the receiver sees are the multiples of
  `d`.
- A curve, the orbit of a state under a move, is seen at that receiver through those modes alone. Its series in the ring's
  modes is finite, and the receiver keeps the terms its subgroup resolves.

**The law of the face.** A face reads each ring through a fold. What a face can read of a ring is fixed by the subgroup it
cannot resolve, so two faces of different resolution read the same state as two quotients of one series.

**Read at a saved state.** For each ring, the spectrum of its state along a held row. A fold of resolution `m` puts power only
on multiples of `n/m`. A content-addressed table has no such constraint, and the power it places elsewhere measures what it
recites.

## 2. A contact adds the pair and leaves an area

- **Gluing.** `W(s, c)·W(s′, c′) = ψ(h(c s′ − c′ s))·W(s + s′, c + c′)` (`weyl_comp`). What crosses a contact is the pair: the
  shift (a displacement) and the clock (a momentum) add. What is left at the joint is the phase of half the area
  `c s′ − c′ s`: the part of the meeting that neither side carries alone.
- **Annihilation.** A word meets its opposite and nothing is left (`weyl_cancel`). Opposite phases cancel over a whole cycle: a
  mode that is not constant sums to zero around the ring (`cycle_cancels`).
- **Fusion.** Two modes multiplied at a site are the mode of the summed momentum (`modes_fuse`). A product at a site convolves
  the spectra.
- **Fission.** A state splits into its modes by Fourier's turn, and the modes rejoin it (`ShiftClock.fourierBar_fourier`).
- **A contact with no privileged position.** A contact that commutes with every shift carries each mode to a multiple of
  itself (`RingFold.convolve_mode`). It conserves momentum and changes only each mode's gain and turn.

**Read at a saved state.** At a product contact, the spectrum of the product against the convolution of the two sources'
spectra: momentum adds if the contact is a product. At two composed words, the residual phase against `ψ(h(c s′ − c′ s))`.

## 3. A ring answers a drive by its impedance

Take one mode of a ring. In the frame of a drive of one unit a tick, it carries itself by `μ` a tick: its turn against the
drive times its leak.

- **Response.** It settles at `A = 1/(1 − μ)`, the balance `A = μA + 1` (`response_balance`). The response is a boost
  (`|A|`) times a turn (`arg A`), both the ring's own.
- **Gain.** For `‖μ‖ = ρ < 1`, `|A| ≤ 1/(1 − ρ)` (`response_gain_le`), reached at zero detuning
  (`response_gain_at_resonance`). The ring answers most where its mode turns with the drive.
- **Polarity.** `Im A = Im μ/|1 − μ|²` (`response_polarity`): the response leads or lags by the sign of the detuning.
- **Dissipation.** `Re A > 0` (`response_absorbs`): the ring absorbs, and its upkeep is that heat.
- **A delay is not a primitive.** It is the response of gain one, no absorption and a phase linear in the rate: a lossless line,
  a special impedance.

**Which ring answers.** A stream with period `p` drives the frequencies `k/p`. A ring of `n` sites has modes at `j/n`, and the
two meet on `gcd(n, p)` modes (`RingFold.shared_modes`). Coprime lengths share only the constant
(`RingFold.coprime_rings_share_one_mode`). So the ring that answers a passage is found by the factors its length shares with
the passage's periods, at the gain its leak allows, not by command.

**Read at a saved state.** For passages with a known repeat (indentation, repeated lines, dialogue turns), each ring's response
gain and phase per mode. The guess: gain peaks on rings whose lengths share factors with the repeat, and the phase sign follows
the detuning.

## 4. A switch opens where two clocks coincide

Two worldlines step one site a tick on rings of `a` and `b` sites. An edge between site `x` of the first and site `y` of the
second exists at the ticks where both stand there.

- **Coprime lengths.** It opens at exactly one tick of every `a·b` (`switch_opens_once`). For the rings of five, seven and nine
  sites, every pair of sites opens once a product period (`five_seven_nine_switch_once`).
- **A common factor `g`.** The edge opens only if `x ≡ y` modulo `g` (`switch_never_across_a_common_factor`), so the switches
  split into `g` classes that never exchange.

Music reads the same way: two tones of periods `a` and `b` come back into phase once every `lcm(a, b)`, and a consonance is
a short common period. So a switch is an edge that time provides. Its period is the product of the lengths, and an edge that coprime clocks never
open does not exist. A clock is itself such a switch against the stream that drives it. Capacitance and inductance, a charge
building until a path opens, are the same object with an impedance (§3) setting when it opens.

**Read at a saved state.** For each pair of rings, the number of ticks over one product period at which both stand at each pair
of sites. A stream that steps both rings freely gives every pair once. Where her stream holds a pair open more often, or never
opens it, that departure is the structure it carries.

## 5. The joints

The double count at the joints (`HNN/NestedEvidence`) reads at a saved state as follows. At each place, for each standing
contact, take the contacts above it whose reference is not above it (`forest_upset_weight`) and the siblings that share its
reference. The calibrating exponent is one over the mean multiplicity (`calibrating_exponent`). The exponents near `0.3` read
as evidence counted about three times. Counting numbers in place of one reference per contact would move the exponents toward
one where the joints are standing; siblings whose join is not standing keep their `1/m`.

## What these replace

- A table addressed by content becomes a fold over a subgroup (§1).
- A delay set by hand becomes a ring's own impedance (§3).
- A key or a lock is not a privileged object. It is a coincidence of clocks that opens an edge (§4), and a shared mode that
  makes a ring answer (§3).
- What a return carries becomes the pair, with the area left at the joint (§2).

## Limits

- Everything here is abelian and finite. A contact between rings that do not commute is not stated.
- The response is for one mode under a steady drive; transients, and modes coupled by a contact, are not stated.
- The switch counts assume worldlines stepping one site a tick.
- Which of these the level should build first is the lead's call. The reads named here are its to run.
