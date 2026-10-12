# The held comparison returns through its live columns (October 12)

**Issues.** #73 (the HNN), #62 (formal obligations), #63. **Grade.** [definition; agent-inferred] for the
joins and the condensed return; [proved-derived] for the ceilings, from proved owners named at each step.
The owner map and the acceptance are Codex's (mailbox, `next-library-mechanism-20261012`); this record
gives the law each pin implements.

## 1. The seam

The native continuing contact consumer (`hnn::physical::contact`, `communicate_contact`) runs the producing
Word once, with the held variation's columns advancing in its live tick:
- `HeldContactVariation::run_with_station_response` → `run_live` → `holon::variation::TickColumns`;
- the column law `J_(t+1) = T_t J_t + b_t(d)`.

Its comparison `Word::compare_contacts_held` (`hnn::word::variation`) still reads the Word's passage
backwards:
- `Word::pull_back_full` returns a `WordReturn`, whose `transits` hold the per-tick `r̄, u, w, ω`;
- `reference::compose_contact` reads them for the factor pullback `C̄, K̄, D̄` and for the metric;
- the opening covector `μ_open` gives the carried term `⟨μ_open, χ⟩` and the opening dual bound.

The forward station response already transposes onto the same total (`ContactStationResponse::check_pullback`,
checked natively at every held comparison). The remaining tape on this consumer is therefore:
- the within-Word factor pullback;
- the metric's covector ceiling and opening dual;
- the per-tick `WordReturn` the comparison exposes.

## 2. Pin 1: the within-Word return is the forward response from zero columns

Codex's split, exact by linearity at the fixed producing point:

```text
U_0 = 0,       U_(t+1) = T_t U_t + b_t        (the current Word's own forcing)
J_0 = χ_open,  J_(t+1) = T_t J_t + b_t        (the held total)
V = J − U:     V_0 = χ_open,  V_(t+1) = T_t V_t
A(J)ᵀ g = A(U)ᵀ g + A(V)ᵀ g = within_word + ⟨μ_open, χ_open⟩
```

`HeldContactVariation::begin` at an opening has zero columns: the module's declared fixed prospective initial
configuration. Its station response `A(U)`, transposed onto the comparison's covector `g`, is the within-Word
return.

**Measured (pin 1).** On the gain fixture (one unsigned complex contact, twelve raw C/K/D coordinates, a
pumped resonator on each ring):
- the cases are the Rest opening, then the first Word's carry received under no absorption (held momentum)
  and under complete absorption;
- each case runs under every nonempty compared partition, `[T,F]`, `[F,T]` and `[T,T]`;
- `A(U)ᵀ g` equals `compose_contact`'s `C̄/K̄/D̄` at every coordinate, as exact rationals;
- 9 to 12 of the 12 entries are nonzero in every case (the test is
  `zero_columns_return_the_within_word_factor_pullback_entry_by_entry`).

Scope:
- Equality at the factor coordinates does not recover a form covector on a rank-deficient factor.
- Signed stiffness and surface storage stay refused, as `begin` refuses them.

## 3. The metric at the live producing cut

`ReachedContactMetric` reads three terms:
- **within-Word energy** `e_a`: the sum over the channel window's ticks of `|w − ω|²`, `|u + ½hω|²` and
  `|ω|²`;
- **covector ceiling** `c_a`: `max_t |r̄_t|_∞` over the window;
- **opening dual bound** `d`: the scaled `ℓ1` norm of `μ_open`.

The certified step reads `FactorStep { energy: e_a + column_power, covector: c_a + d }` (`ηc ≤ 1`; module
header of `hnn::constitution`, "The factor families' certified step").

**The energy is a forward sum.** `u, w, ω` are the tick's own executed primal state and midpoint
(`ExecutedTick::contact_states`, `contact_midpoints`, the same values the transit records). The window is
`Diamond::channel_window`, decided from the phases and the opening's support, which are known at the opening.
The live run accumulates the three sums, one per contact and family. They equal the reverse reading exactly:
the same terms, in the same order.

**The covector ceiling is the transposed loaded gain.** On this consumer the certified step already reads the
loaded finite gain (`word::finite_gain`, `LoadedSpanReading::gain`):

```text
κ²_a = ‖R‖₂² · Σ_w w² · 13/(4h²) · Σ_j Σ_(τ<T_j) Π_(τ<k<T_j) γ_k
```

`κ²_a` bounds the stacked map `F_a` from contact `a`'s right-hand-side stream `(q_τ)` to the compared stations'
logits:

```text
Σ_j ‖Σ_τ Φ_jτ q_τ‖² ≤ κ²_a Σ_τ ‖q_τ‖²      (station_tick_gain, with span_transport_compose per span)
```

`r̄_τ` is the adjoint of `q_τ`. The reverse law solves `m ζ = q` and `m ⪰ 1` (`contracting_resolvent`), so
`(r̄_τ)_τ = F_aᵀ g`. By the adjoint bound (`adjoint_gram_certificate_bound`; composed below as
`adjoint_stream_gain`):

```text
max_τ |r̄_τ|²_∞ ≤ max_τ ‖r̄_τ‖² ≤ Σ_τ ‖r̄_τ‖² = ‖F_aᵀ g‖² ≤ κ²_a ‖g‖²
c′_a = root_ceiling(κ²_a ‖g‖²) ≥ c_a
```

`‖g‖²` is the covector's exact squared length over the compared stations. `‖R‖₂` is the producing receiving
map's certified spectral norm, `ceiling(spectral_norm(R))`, as the deposit reads it.

**The opening dual is read forward, not bounded (pin 2a′).** A first version bounded it by the transposed
opening gain (`d′ = ⌈√(n‖R‖²Σw²Σ_jΠ_(k<T_j)γ_k‖g‖²)⌉`). On the held fixture that ceiling stood
104158514126209640172075/19915806052122099712 times the reverse value, in `[2^12, 2^13)`. The continuing
test then landed 4 factor families over three publications, against 6 under the reverse metric. That was a
sound bound that weakened useful deposition: a failed improvement, and the next loop's subject.

The opening costate is linear in the opening state, so it is read exactly:
- An opening-state population `O`, one unit column per coordinate of the Word's opening (`O_0 = e_i`), is
  advanced by the Word's own signed tick with no material forcing (`O_(t+1) = T_t O_t`). It runs in the same
  live tick as `J` and is read at the same stations.
- `μ_open = A(O)ᵀg`, coordinate by coordinate, and `d = Σ_k |s_k μ_open,k|` with the wave chart's dual scales
  (1 on storage and arrivals, `hG` and `G` on contact displacement and rate, `hY` and `Y` on loaded ones).
- On the fixture `d` equals the reverse value, 37986385444874/15733084942575. The gain test checks the costate
  entry by entry against the reverse law at the received opening with pumped resonators.

The same population gives the split. `V = J − U` obeys `V_0 = J_open` and `V_(t+1) = T_t V_t`, and the map is
linear, so the delayed return is `carried_i = ⟨μ_open, J_open,i⟩`. The within-Word return is `total −
carried`. `O` (`n` columns) therefore replaces the current-only population `U` (`P` columns). With `O`, the
continuing test lands 6 factor families over three publications, as under the reverse metric.

**What still changes.** Only the covector scale of each contact's solved right-hand side is a ceiling
(`c′_a ≥ c_a`; on the fixture 2458871979795/2550136832 times the reverse maximum, in `[2^9, 2^10)`). The step
read on it can only be smaller than the reverse metric's. The fixture's landings did not move. The acceptance
reports the landed material on the fixtures and no equality of the update. No authored metric enters: every
factor is an existing certified reading of the producing cut, or an exact reading of the run.

## 4. The condensed return, and its custody (pin 2a)

`HeldContactComparison` loses `pullback: WordReturn` (per-tick histories) and `opening: ChangeCovector`. It keeps:
- the coordinates;
- the ratio;
- `within_word`, `carried` and `total`;
- the reading;
- the metric, with the stream ceiling's inputs `stream_gain` (`κ²_a`) and `covector_squared` (`‖g‖²`);
- the action and the private reaction.

**The current/delayed split is a live reading, not a test artefact.**
- The run advances two populations in the same live tick: the held `J` (retained), and the opening state's `O`
  (transient, released with the run).
- `total = A(J)ᵀg`, `carried_i = ⟨A(O)ᵀg, J_open,i⟩` and `within_word = total − carried`, exactly.
- At 2a the second population was a current-only `U` (`P` columns). From 2a′ it is `O` (`n` columns), which
  also reads the opening dual.
- Both populations' column-ticks are counted against the declared budget, and so are both response matrices'
  extents and bits. The held fixtures declare `(P + n)` per tick: 2·3·(12+28) = 240 and 5·3·(12+28) = 600
  column-ticks, and the landing tangent 3·(108+40) = 444. The held extent is 12·40 = 480 ratios. Old receipts
  keep their one-population and 2a scopes.

**Custody.** The run issues a `HeldRun`:
- It is neither `Clone` nor constructible outside its module. Its response is readable, not writable.
- It binds by identity to the Word's source moment (the `Arc` the Word opened on, `Weak::ptr_eq`) and to the
  held opening columns it ran from, as well as to commit, current and clock.
- From pin 2a′ it also binds the complete producing constitution, including the raw factor chart and
  receiving map: equal Gram operands from `F` and `−F`, or a receiving-map-only change, are refused.
- `Word::compare_contacts_held` consumes it, and refuses a run of another Word or another held opening.
- The exported `ContactStationResponse` is a reading of the run and confers nothing. An edited copy cannot reach
  the private `ContactCut` reaction.
- `ContactStationResponse::check_pullback` stays a test control. In production the total is the response's own
  pullback, so the check would compare it with itself.

**The independent reverse controls are test-only.**
- `Word::held_reverse_reading` (`cfg(test)`) gives `μ_open`, the per-contact reverse energies and maxima, and
  the scaled dual through the reverse sweep. The native held test checks the live energies equal, the stream
  ceiling at least, the read dual equal, and `carried = ⟨μ_open, J_open⟩` with its two-Word chain.
- The gain test checks `A(O)ᵀg` against the reverse opening costate entry by entry, and `A(J)ᵀg − ⟨μ_open,
  J_open⟩` against `compose_contact`.

The deposit, the `ContactCut` binding, `continue_deposited`, `publish_reception_with_variation` and the rebase
are unchanged consumers of the same `total`, metric and reach.

## 5. What pin 2a removes, and what stays

**Removed from the held-contact consumer:**
- the reverse sweep: `pull_back_full` and `compose_contact`;
- the per-tick `WordReturn` it exposed;
- the reverse opening covector, with its `same_shape` check and `opening_dual_bound`, both deleted.

**The producer's primal record stays this consumer's tape**, and pin 2b removes it:
- The Word still keeps its `Passage` (storage, arrivals, states, anchors, midpoints, rates), its balances and
  its fields per tick.
- The consumer reads the station anchors from that record (`word.anchor(crossing, …)`, `contact_receiving`).
- Pin 2a removes one reverse-return path. It does not make the native contact producer free of primal history.

**Pin 2b** reads the station faces in the live tick and runs this path on a Word that keeps a tick count and
running balances but no `Passage`. Every Word reader that needs the record refuses there instead of
fabricating it. The acceptance is exact equality of the station reads, balances, carry and publication with
the recording Word.

**Still on their present owners, with their scope stated:**
- `Word::pull_back_full` and `reference::compose_contact` for every other consumer: the reference deposit,
  `port::pull_back` and the World port return;
- the ring parts;
- the source, pair and moment pullbacks;
- `E`, `R` and transport.

The HNN is not tape-free.

**Cost law.**
- One execution, with `P + n` columns of `N` exact state slots (`J` retained, `O` transient; `n` is the
  opening's coordinate count, so `N = n`), advanced at `O((P + n) · cost(T_t))` per tick, against the tape's `T`
  ticks of transits.
- The station matrices are `rows × P` and `rows × n`.
- `VariationBudget.column_ticks` and the matrix extent and bits are declared before the run and refused when
  exceeded, never truncated.
- The [allocation-order child](receipts/2026-10-12-return-columns/alloc_order/README.md) at `2855bfebb`
  counts the opening coordinates and checks the existing matrix extent and column-tick admission before
  constructing its unit-column population. Its 38 affected tests and 77-doctest gate pass; the admitted
  numerical relation is unchanged. This ordering correction does not turn those counters into a bound
  on intermediate exact bits or total heap use.

**What the update is.**
- At 2a′ the window energies and the opening dual are exact, and only `c′_a ≥ c_a` is a ceiling (§3).
- The acceptance reports the material that actually landed on the fixtures, admitted or refused by the
  certificate: 6 factor families over three publications, as under the reverse metric.
- It reports no equality of the update with the reverse metric, and no finite decrease of the historical
  comparison.

## 6. Formal counterpart

- `adjoint_stream_gain` (Lean, `Holon/Deposition`, next to `adjoint_gram_certificate_bound`): if a stacked map
  over stations and ticks has gain `κ ≥ 0` and `r` is its adjoint stream at `c`, then
  `Σ_τ ‖r_τ‖² ≤ κ Σ_j ‖c_j‖²`.
- The proof is Cauchy–Schwarz on the pairing `⟨F r, c⟩ = Σ ‖r_τ‖²`. It instantiates the stream ceiling `c′_a`.
  The opening dual is read exactly (§3), so it needs no bound.
- The exact owner and actual Framework consumer at `aec581e99` passed the sole validator with standard
  axioms only. The [accepted formal scope](2026-10-12_ADJOINT_STREAM_GAIN_ACCEPTED_AT_ITS_ACTUAL_FRAMEWORK_CONSUMER.md)
  and durable archive preserve the original capacity-interrupted consumer read separately. This conditional
  theorem does not grade the Rust publication or remove the primal Passage.
