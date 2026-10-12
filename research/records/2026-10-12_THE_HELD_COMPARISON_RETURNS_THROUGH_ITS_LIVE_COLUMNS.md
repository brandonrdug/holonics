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

## 4. The condensed return

`HeldContactComparison` loses `pullback: WordReturn` (per-tick histories) and `opening: ChangeCovector`. It
keeps:
- the coordinates;
- the ratio;
- `total = A(J)ᵀ g`;
- the reading;
- the metric with its ceilings' inputs (`κ²_a`, the opening sum, `‖g‖²`, `n`);
- the action and the reaction.

`within_word` and `carried` are a reading of the split, not an input of the deposit, which descends `−total`.
Natively only `J` is advanced (one population, `P` columns), and the split is checked in tests with the two
populations `U` and `J`. The deposit, the `ContactCut` binding, `continue_deposited`,
`publish_reception_with_variation` and the rebase are unchanged consumers of the same `total`, metric and
reach.

## 5. What pin 2 removes, and what stays

**Removed from the held-contact consumer:**
- `pull_back_full`;
- `compose_contact`;
- `same_shape(&opening, …)`, replaced by the run's own opening equality;
- `opening_dual_bound`'s reverse input.

**Still on their present owners, with their scope stated:**
- `Word::pull_back_full` and `reference::compose_contact` for every other consumer: the reference deposit,
  `port::pull_back` and the World port return;
- the ring parts: passive, contrast, slices and factor steps;
- the source, pair and moment pullbacks;
- `E`, `R` and transport;
- opening and delayed returns beyond this consumer.

The HNN is not tape-free after pin 2. The tape leaves one consumer, the native continuing contact return.

**Cost law.** One execution. `P` columns of `N` exact state slots, advanced at `O(P · cost(T_t))` per tick,
against the tape's `T` ticks of transits. `VariationBudget.column_ticks` and the station matrix extent are
declared before the run and refused when exceeded, never truncated.

## 6. Formal counterpart

- `adjoint_stream_gain` (Lean, `Holon/Deposition`, next to `adjoint_gram_certificate_bound`): if a stacked map
  over stations and ticks has gain `κ ≥ 0` and `r` is its adjoint stream at `c`, then
  `Σ_τ ‖r_τ‖² ≤ κ Σ_j ‖c_j‖²`.
- The one-tick case gives the opening dual. The proof is Cauchy–Schwarz on the pairing `⟨F r, c⟩ = Σ ‖r_τ‖²`.
- Until it is checked at the sole validator, it is named in #62.
