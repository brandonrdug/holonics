# A propagation closes where its loops close; confusion is a heat two receivers keep; friction charged by the turn ends it in a choice; and grokking is the deposit that closes the squares

December 1, 2026, from 20:51 UTC. Formal thread. Lean `HolonicsResearch/Foundation/Closure.lean`; receipts
[`receipts/2026-12-01_closure/`](receipts/2026-12-01_closure/README.md) (synthetic only); atlas
`receiver.two-receivers-meet-keep-heat`, `swing.self-hearing-round-turns`, `release.dwell-halts-on-own-contraction`,
`deposition.heat-cooled-by-deposit`, `holonomy.flat-table-fixed-by-axes`, `receipt.square-defect-reads-grokking`.

## 0. The lens and the question

**Brandon's lens of 20:50 UTC** (read in his own message, told here in the agent's words). The line works, and yet she does not
generalize the way a grokking learner does. She plainly holds what `copy`, `reverse` and `sum([…])` mean, so the failures read as
confusion and incoherence, not incompetence. He asked whether the physics is still split somewhere, whether the per-place reading
(bits or nats a place) and the gradient's analog are part of it, and whether the old ideas of confusion and frustration apply. He
pointed at search, navigation, electromagnetic coherence, lightning's leaders and conduits, and closure and conservation of faces.
On closure, the picture is a propagation that rides the sparsely crossed knots until something is satisfied, in time and not at
once, and whether she has the autonomy to spend more time or space on a task. He asked where his own thinking should go.

**The lead's question** (its record of the day, §6.8; through the coordinator at 20:52Z). Every place takes four ticks and one draw.
At the copies' stop band her face (the mix's habit) and her fovea (the source's run) disagree by 1 to 4 bits a place. A planned
dwell propagates again where the disagreement stands over its spread, and halts when a round no longer changes the face. Two laws
of November 13 bind it: a place hearing itself flips each pass, and recursion helps only where the deposit runs through it. The
question: what closes when the two receivers keep disagreeing? That decides whether a dwell ends in a choice or a loop.

The law below was sent to the lead at 20:57Z, before the Lean and the reads. Two refinements went after the reads (§3, §4).

## 1. One law: closure is Kirchhoff on the complex

A propagation ends when two things hold, each within the store's own spread:

- **Conservation at every site.** What arrives at a site leaves it or is stored there (Kirchhoff's current law). Nothing is
  pending. A place's face is such a site: its density over the symbols is one partition, and what one symbol gains the others give.
- **Holonomy around every loop.** Every loop the propagation threads closes, so the transports compose round it (Kirchhoff's
  voltage law). Where they close, every exact effort (a gradient) closes too (`complex.exact-closed-iff-flat`), and a transport that
  composes round every triangle is a coboundary (`holonomy.composes-iff-coboundary`).

Hodge's split says what each part of a residual does. The exact part is a gradient. Relaxing it pays its potential, at rates the
circuit sets, so closure takes time (an RC transient) and never comes at once. The harmonic part is a circulation round a loop
whose holonomy is not one. No relaxation removes it, because there is no potential to descend. An LC loop with no resistance rings
for ever.

The disciplines are charts of this one law (`docs/atlas/CHARTS.md`).

- **The Bombe.** It propagates current through the menu of contacts and stops where loop closure holds. It is the cleanest chart of
  search as closure, and it is the tree's own (`pursuit.channel-menu`, `key.menu-loop-closure`).
- **Lightning.** A stepped leader is a search. It branches toward the steepest field (the dielectric breakdown model of Niemeyer,
  Pietronero and Wiesmann, 1984, has growth weighted by `|∇φ|^η`, with `η` acting as a temperature). It commits nothing until one
  branch meets a streamer and closes the circuit. Then the return stroke runs that closed path, a path paid for once conducts
  afterwards, and the branches that never closed fade.
- **Belief propagation.** On a tree, two sweeps close every node (`chain.tree-two-sweeps`). On a loop it is paid at its cut. On a
  frustrated loop the messages oscillate, and damping closes them (Murphy, Weiss and Jordan, 1999).
- **Search.** A local search propagates until every constraint is satisfied (WalkSAT). Where none can be, its restarts and noise
  are a heat.

This is the navigation half of the slogan. Search is propagation until loops close, and the landmark is where the paths converge.

## 2. Two receivers that disagree meet at one place and keep a heat there

Take one place and two receivers, the face `F` (habit) and the fovea `V` (evidence). In log faces centred over the symbols, they
are two sources wired in parallel, each behind a conductance equal to the inverse of its own spread, `w_F` and `w_V`.

- **The meet.** The currents balance at the place exactly at `m = (w_F L_F + w_V L_V)/(w_F + w_V)`. This is Millman's theorem
  (`meet_balances`). In densities it is the precision-weighted product of the two faces, normalized by its partition.
- **The heat.** At the meet the place holds heat `w_F w_V/(w_F + w_V)·(L_F − L_V)²` (`heat_at_meet`). That is the least heat any
  place can hold (`meet_least_heat`), and it is zero only where the two agree (`heat_stands_iff`). In the circuit, a current
  `(V₁ − V₂)/(r₁ + r₂)` circulates between the two sources and dissipates for as long as they disagree.

**Confusion is this heat.** She holds both receivers. Neither is incompetent, and the place cannot satisfy both. In physics that is
frustration: no configuration satisfies every bond, and the ground state carries residual energy. The odd ring is the tree's chart
(`contact.odd-alternation`), and a spin glass is the extended one. In a brain it is the conflict signal: Botvinick and colleagues
(2001) read it in the anterior cingulate, and after a conflict the next act slows. The heat is what raises her dwell.

No motion of the place lowers the heat at the meet (`heat_splits`: any other place holds that heat plus its distance from the meet).
**So no dwell closes a frustration by propagating. The dwell can only reach the meet, and only a deposit lowers the heat** (§5).

## 3. A place that hears itself turns, and only friction charged by the turn closes it

The November 13 finding, a place hearing itself flips each pass, is a half-turn. Feed the place's own news back with weight one, and
in centred log faces its news is minus its face, so a round is `x ↦ m − x`.

- The round flips the residual about its fixed point (`hearing_itself_flips`) and returns it in two rounds (`flip_period_two`).
- Its consecutive moves are exactly opposite (`flip_moves_reverse`).
- A turn keeps the norm (`turn_keeps_norm`), so no count of undamped rounds closes it.

Read over 200 drawn places: the undamped halt fired at none, and the amplitude stood at its first value to rounding (guess A, hit).
Neither halt of §6.8 can fire on such a place. Its face changes every round, and its disagreement never falls.

A round damped by `γ` scales the norm by `(1 − ηγ)² + η²` (`friction_round`; `motion.game-turn-friction`: only friction deposits a
turn). The damping is a store, a heat, and what charges it decides whether it closes.

- **Charged by the size of the move (a miss).** The step was `1/(1 + heat)` of the move, and the halt read the step. Every place
  halted, but none within 0.01 nats of its fixed point, and 44.5% stood more than 1 nat from it (guess A, damped clause, miss). A
  hot place stops wherever it stands. That is a frozen confusion, not a choice. The heat grew with the distance it should have
  closed, and the halt read the damped step in place of the round's own move.
- **Charged by the turn (A′, hit).** The heat was charged by the reversal between consecutive moves, `max(0, −cos)` of their angle,
  leaking a tenth a round, and the halt read the round's own move. Every place halted at its fixed point within two rounds. A full
  reversal charges the heat to one, the step becomes half the move, and half the move lands on the fixed point
  (`half_step_closes_flip`).

**So the dwell ends in a choice by friction, and the friction is charged by the turn, the circulating current, never by the
disagreement's size.** The place settles at the meet and is drawn there. If the heat drains first, it releases at the meet with that
heat as its temperature. A temperature is a store's state here and is never set by hand. This is the heat the release's own flux
charges and leaks (`release.halt-marginal-value`).

## 4. Her own time and space per act

**Time.** A residual that contracts by `ρ` a round falls from `r₀` under `g` once `k log(1/ρ) ≥ log(r₀/g)` (`rounds_to_close`).
The count belongs to the place: its own residual and its own contraction set it, and a fixed four truncates exactly the hard places.

The halt has to read that contraction. Where each change is `ρ` times the last, a change `c` leaves `c ρ/(1 − ρ)` still to go
(`remaining_after_change`), so a halt on the change alone stops short by `1/(1 − ρ)`.

| Read over 200 drawn places, contractions 0.60 to 0.90 | Halt on the change (guess B) | Halt scaled by her own `ρ̂` (guess B′) |
|---|---|---|
| Distance from the meet at the halt, largest | 0.086 nats | 0.0099 nats |
| Places within 0.001 nats of the meet | none (miss) | not asked |
| Places within the spread, 0.01 nats | not asked | all 200 (hit) |
| Heat at the halt against `w_F w_V/(w_F + w_V)·ΔL²` | up to 4.2% off (miss) | within 0.17% (hit) |
| Rounds taken | not asked | 30 at the median, 67 at most |

Under B′, `ρ̂` is the ratio of the place's last two changes, and the halt fires when `change·ρ̂/(1 − ρ̂)` falls under the spread.
Every place took far more than four rounds.

**Space.** The reach a place takes is the leader's: it extends where the residual's gradient is steepest and commits nothing until
a path closes. The movable fovea of the play record (§5 there) is this reach, placed by coincidence and released by its own news.

## 5. What closes for good is a deposit, and grokking is the deposit that closes the squares

In the writer the heat at the meet stands. Only a change of the stores lowers it. Moving both stores toward the meet by `ε` keeps the
meet where it was (`deposit_keeps_meet`), narrows their gap to `1 − ε` of itself (`deposit_narrows_gap`), and so lowers the heat by
`(1 − ε)²` a pass (`deposit_cools`). Read over 200 places at `ε = 0.1`: the heat fell by 0.81 a pass to rounding, and under a
hundredth of its start in 22 passes (guess C, hit).

In training, then, **the standing heat is the covector to both stores**. The habit's store moves toward the meet, and the fovea's
gain is read against it. That fills the loop with the relation that makes habit and evidence agree. It is the record of
November 13's second law, that recursion helps only where the deposit runs through it, read as a mechanism. The return stroke
deposits only along a dwell that closed, and a branch that never closed fades.

**Grokking is this closing seen on a table** (Power and colleagues, 2022). A table is flat where every square closes, meaning the
square defect `f(a+1, b+1) − f(a+1, b) − f(a, b+1) + f(a, b)` is zero.

- A table that is a sum of a row part and a column part is flat (`separable_is_flat`).
- A flat table is such a sum (`flat_is_separable`).
- So two flat tables that agree on their axes agree everywhere (`flat_tables_agree`): `2n − 1` cells fix `n²`. Generalization is
  that count.

A memorized table holds every square open, while a grokked one has closed them. The representations that grokking learners form
are parallelograms: Liu and colleagues (2022) read `E(a) + E(b) = E(c) + E(d)` wherever `a + b = c + d`, and a closed parallelogram
is a closed square. The progress measures of Nanda and colleagues (2023) find a clean-up phase driven by weight decay, which is a
store's leak: friction.

Read on a synthetic table: 23 by 23 cells with an additive law, 35% of the cells shown, a learner with an additive part and a loud
bilinear part (spread 1), full-batch descent at 0.05 for 30,000 steps.

| Step | Shown loss | Unshown error | Square defect on her own outputs |
|---:|---:|---:|---:|
| 0 | 26.46 | 29.6 | 25.26 |
| 300 | 0.0099 | 14.95 | 8.67 |
| 1,000 | 0.0023 | 7.40 | 4.00 |
| 3,000 | 0.0043 | 1.51 | 0.55 |
| 10,000 | 0.0067 | 0.104 | 0.011 |
| 30,000 | 0.0073 | 0.0236 | 0.0009 |

This is the run with a leak of 0.0003 a step (guess D′, hit).

- After step 300 the shown loss held within 0.68 decades, rising a little under the leak, while the unshown error fell 633 times.
- The square defect, read on her own outputs over every cell with no answer, tracked the unshown error at a correlation of logs of
  0.9986.
- With no leak the unshown error never moved (20.6 at the end against 20.6 at step 300; guess D, no-friction clause, hit).

The first friction arm, a leak of 0.003 a step, held the shown loss at its own floor (0.17 at best, against a start of 26.5), so it
never entered the phase guess D named (miss). That arm closed its squares too (defect `2·10⁻³²`, unshown error 0.39). The leak was
loud enough to bias the additive part, and the guess's test of a falling shown loss could not see it.

## 6. The measure, and the gap in the covector

**Per-place nats under the reference sees the exact part only.** Each place is scored on the reference's path, so a place's cost is
a local potential. Whether her acts compose round a loop is not a per-place quantity. A field can code every place cheaply and still
hold its squares open: that is a memorized table.

**A free run compounds.** With a hold `a` at every item and no re-anchoring, a run survives past item `k` with `a^k` and has expected
length `a/(1 − a)` (`expected_run`). A run that ends near its eighth item would hold each item at `8/9` (`run_of_eight`). Her stop is
not that: the lead's §6.7 read it as the mix's habit at one band. So the reading that sees it is the heat by item at the stop band,
read beside the nats.

**Coherence is read on her own writes, with no reference.** These are the squares her acts should close:

- `copy∘reverse` against `reverse∘copy`;
- `reverse∘reverse` against the input;
- `sum(a ++ b)` against `sum a + sum b`;
- `copy(copy x)` against `copy x`;
- the length of a copy against the length of its source.

Each square's defect is a reading of what her semantics hold together, and the table above shows such a defect tracking
generalization while the per-place code stands still.

**The covector's gap.** Under the reference's path, a comparison reaches her only where the reference stood. Her drift on her own
path receives none. This is exposure bias: scheduled sampling (Bengio and colleagues, 2015) and DAgger (Ross, Gordon and Bagnell,
2011) answer it by comparing on the learner's own path. In the tree's terms, play's comparison of her own draft at the world's answer
is the covector that reaches her drift (`receipt.world-answers-own-act`), and the dwell's heat deposited where she wrote is its
local form.

## 7. What follows for the machine

Sent to the lead at 20:57Z and after the reads. These are tests; the card work is the lead's.

1. **The meet.** A dwelling place moves toward `(w_F L_F + w_V L_V)/(w_F + w_V)`, each receiver weighed by the inverse of its own
   standing spread.
2. **The heat, charged by the turn.** The heat is charged by the reversal of the place's consecutive moves and leaks. The step is the
   move over one plus the heat. The halt reads the round's own move.
3. **The halt reads her own contraction.** The dwell stops when `change·ρ̂/(1 − ρ̂)` falls under the face's spread, `ρ̂` read from
   the last two changes. No round count is declared.
4. **The deposit runs through the dwell in training.** The heat at a closed dwell is the covector to the habit's store, and the
   return stroke deposits only along dwells that closed.
5. **A panel of squares on her own writes.** It is read beside the nats, the loudness and the writes.

**Fixed guess for the lead's arm** (fixed 20:57Z, before any read): the dwell in the writer alone leaves the free copies' stop at
item 8. With its heat deposited to the habit in training, the stop moves past item 13.

## 8. Where Brandon's thinking helps most

The derivation needs his eye on **what her loops are**, meaning which pairs of acts should give the same result either way round.
Each such pair is a square she must close, and her coherence is read by those squares. The list in §6 is a start, drawn from the
copy, reverse and sum worlds. The squares of a language (a paraphrase, an agreement of number and tense across a sentence) and of
code (two orders of independent statements) are the next charts.

## 9. What this could repeat

- **A count handed in** (four ticks, a declared depth). Every round count here is her own, read from her contraction.
- **A temperature set by hand** (the temperature rule of November 13). The heat is a store charged by the turn and leaking, and the
  first arm's freeze (§3) is what a heat charged by the wrong flux does.
- **A code alone as progress** (rule 6 of a line's lap). The squares are read on her writes, beside the code.
- **A design in the programming language.** Each term is stated on the objects: a site, a loop, a store, a pair.

## 10. Receipts

[`receipts/2026-12-01_closure/`](receipts/2026-12-01_closure/README.md): `GUESSES.md` (fixed 20:58:52Z, and the re-derived arms at
21:01Z before they were written), `checks.py`, `checks.out` and the README scoring each guess. Lean: `Foundation/Closure.lean`,
22 theorems on three definitions, no `sorry`.
