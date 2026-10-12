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

**The opening dual is the transposed opening response.** `μ_open = Σ_j G_jᵀ g_j`, with `G_j` the map from the
opening state, in the wave chart, to station `j`'s logits:

```text
‖G_j x‖² ≤ ‖R‖₂² · Σ_w w² · Π_(k<T_j) γ_k · ‖x‖²            (span_transport_compose)
‖μ_open‖₂² ≤ (Σ_j ‖R‖₂² Σ_w w² Π_(k<T_j) γ_k) ‖g‖²          (adjoint_stream_gain, one tick)
d = Σ |μ̃_open| ≤ √n ‖μ̃_open‖₂,   d′ = root_ceiling(n · that sum · ‖g‖²) ≥ d
```

Here `μ̃_open` is `μ_open` in the dual of the wave chart, which is the chart `opening_dual_bound` already
scales by `hG`, `G`, `hY` and `Y`. `n` is the number of the opening's state coordinates
(`VariationReading::state_coordinates`).

**What changes.** `c′_a ≥ c_a` and `d′ ≥ d`, so the certified step can only shrink: the finite update differs
even though the gradient is identical. Pin 2's acceptance is not equality of the update. It is the ceilings
checked above the reverse values on the fixtures, and the deposit read through its own certificate at its
consumer, admitted or refused by it. No authored metric enters: every factor is an existing certified reading
of the producing cut.

## 4. The condensed return, and its custody (pin 2a)

`HeldContactComparison` loses `pullback: WordReturn` (per-tick histories) and `opening: ChangeCovector`. It keeps:
- the coordinates;
- the ratio;
- `within_word`, `carried` and `total`;
- the reading;
- the metric, with the ceilings' inputs: `stream_gain` (`κ²_a`), `opening_gain`, `covector_squared` (`‖g‖²`)
  and `opening_coordinates` (`n`);
- the action and the private reaction.

**The current/delayed split is a live reading, not a test artefact** (Codex's construction).
- The run advances two populations in the same live tick by the same column law: the held `J` (retained) and a
  current-only `U`, from zero columns at this opening and released with the run.
- `within_word = A(U)ᵀg`, `total = A(J)ᵀg` and `carried = total − within_word`, exactly.
- Both populations' column-ticks are counted against the declared budget, and so are both response matrices'
  extents and bits. Declared workloads double: the held fixtures' 72, 180 and 324 column-ticks become 144, 360
  and 648. Old receipts keep their one-population scope.

**Custody.** The run issues a `HeldRun`:
- It is neither `Clone` nor constructible outside its module. Its response is readable, not writable.
- It binds by identity to the Word's source moment (the `Arc` the Word opened on, `Weak::ptr_eq`) and to the
  held opening columns it ran from, as well as to commit, current and clock.
- `Word::compare_contacts_held` consumes it, and refuses a run of another Word or another held opening.
- The exported `ContactStationResponse` is a reading of the run and confers nothing. An edited copy cannot reach
  the private `ContactCut` reaction.
- `ContactStationResponse::check_pullback` stays a test control. In production the total is the response's own
  pullback, so the check would compare it with itself.

**The independent reverse controls are test-only.**
- `Word::held_opening_dual` (`cfg(test)`) gives `μ_open` through the reverse sweep, for the native held test's
  `carried = ⟨μ_open, J_open⟩` and its two-Word chain.
- The gain test checks `A(U)ᵀg` and `A(J)ᵀg − A(U)ᵀg` against `compose_contact` and the reverse pairing.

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
- One execution, with `2P` columns of `N` exact state slots (`J` retained, `U` transient), advanced at
  `O(2P · cost(T_t))` per tick, against the tape's `T` ticks of transits.
- The station matrices are two of `rows × P`.
- `VariationBudget.column_ticks` and the matrix extent and bits are declared before the run and refused when
  exceeded, never truncated.

**What the update is.** `c′_a ≥ c_a` and `d′ ≥ d`, so the certified step is taken on a changed, more conservative
normalization. Pin 2a's acceptance reports the step and the material that actually landed on the fixtures,
admitted or refused by the certificate. It reports no equality of the update with the reverse metric, and no
finite decrease of the historical comparison.

## 6. Formal counterpart

- `adjoint_stream_gain` (Lean, `Holon/Deposition`, next to `adjoint_gram_certificate_bound`): if a stacked map
  over stations and ticks has gain `κ ≥ 0` and `r` is its adjoint stream at `c`, then
  `Σ_τ ‖r_τ‖² ≤ κ Σ_j ‖c_j‖²`.
- The one-tick case gives the opening dual. The proof is Cauchy–Schwarz on the pairing `⟨F r, c⟩ = Σ ‖r_τ‖²`.
- Until it is checked at the sole validator, it is named in #62.
