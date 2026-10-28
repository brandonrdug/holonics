# A learned boundary object that chooses how to look again

This independent numerical experiment was built on October 28, 2026 in response to Brandon's
explicit request to act autonomously outside the repository's usual operator constraints.
It uses ordinary floating-point scientific computation. It does not alter the HNN implementation.

The concrete claim is that a compact response learned solely from boundary interactions can
(1) retain hidden timing that a settled scalar face loses, (2) produce new consequences within a
finite effort budget, and (3) choose a better observation when the medium changes. The source
matrices, hidden states, dimensions, bridge weights and spectra never enter the learner.

The first experiment's acceptance conditions were fixed in `experiment.py` before its first
execution. The delayed-action and probe-design comparisons are subsequent exploratory tests.
All results are from synthetic reciprocal linear media, with additive white sensor noise.
The numerical methods are classical state-space identification, least-effort control and
D-optimal experimental design; the contribution here is a concrete joint test of the research
mechanism, not a claim to have invented those methods.

## Result

| Reading | Measured result |
|---|---:|
| Physical media | 4 two-coordinate media; 12 networks of 16 cells |
| Inferred modes, two-coordinate cases | 2, selected from data in every case |
| Inferred modes, sixteen-cell cases | 3 or 4 at the tested grain |
| Prediction on drives absent from fitting, worst NRMSE | 0.4011% |
| Prediction on drives absent from fitting, median NRMSE | 0.1050% |
| One-mode comparator with exact static response, median NRMSE | 13.1587% |
| One-mode Hankel comparator, median NRMSE | 26.7838% |
| Static comparator with exact static response, median NRMSE | 305.8558% |
| Slow-rate error in the four minimal media, maximum | 0.4210% |
| Delayed target feasibility decisions | 64/64 correct: 54 reachable, 10 unreachable |
| Delayed endpoint error against the attainable target, maximum | 0.2344% |
| Input after the halfway release | Exactly zero in all 64 cases |
| Allowed integrated quadratic effort | 1, respected up to floating arithmetic roundoff |
| Changed bridge, frozen prediction NRMSE | 40.7930% |
| Changed bridge, prediction after new boundary probes | 0.1540% |

NRMSE is root-mean-square prediction error divided by the true output's RMS. It is a reading
of the whole specified test trace, not classification accuracy. The learned 3–4-mode network
realizations retain what these receivers resolve over these horizons; they are not claimed to
reproduce all sixteen physical states or every possible future receiver.

The initial control test allowed actuation through the terminal sample. The stronger test in
`consequence.py` requires actuation to stop halfway, limits its total effort to 1, and asks for
an endpoint of 0.05. When that endpoint is unavailable, the controller returns the greatest
predicted attainable endpoint at the budget. It is judged against the environment's actual
attainable boundary. Thus '64/64' means all feasibility decisions were correct, not that all
64 requests were met. The ten infeasible requests are explicitly kept in `consequence.json`.

One actual run from the saved two-mode model, time step 0.5:

```text
requested face at time 2:       0.05
actuator stops at time 1
applied drive:                  [0.3928484834, 0.9119392514, 0, 0]
used effort:                   0.4929815646 out of 1
predicted terminal face:        0.05
actual terminal face:           0.0500015231
```

## The equal-effort observation loop

With 5% sensor noise, the initial impulse/Hankel observer did not resolve the slow mode even
at the longest tested probe duration. That is the measured boundary of this observer and its
selection rule, not an impossibility theorem about the information in all possible probes.

A second, shared response fitter compared two probe shapes at identical effort, sample count,
repeat count and instrument noise. Sustained probing beat the impulse in all 24 paired noise
trials: median subsequent prediction error 4.0006% versus 15.4939%. It met the stricter joint
requirement of prediction error below 5% AND slow-rate error below 10% in 8/24 trials, versus
0/24 for the impulse.

The final test made probe choice an operation of the model itself:

1. Load the previously learned two-mode response. No actual medium parameters enter the designer.
2. Construct a small vocabulary of equal-effort temporal drives: impulse, sustained drive,
   charge/release, bipolar, and mixtures of a pulse with a held or released drive.
3. Compute each candidate's local parameter-sensitivity matrix from the learned response.
4. Select the largest log determinant of its Fisher information. The common instrument-noise
   scale cancels from this ranking.
5. Change the actual hidden medium while preserving the same static face, and observe it through
   the selected probe. Refit from these noisy returns using the same fitter as the impulse control.
6. Predict a separate driving signal without fitting to it.

The selected probe was `pulse_and_release_0.35`: a sharp pulse, a smaller maintained drive,
and a release halfway through. Both protocols spent total effort **4** over eight trials.
Its local predicted information log-determinant gain was **6.6141** over the impulse.

| After the hidden medium changed | Result |
|---|---:|
| Frozen prior, prediction NRMSE | 12.0891% |
| Equal-effort impulse, median prediction NRMSE | 38.9847% |
| Chosen probe, median prediction NRMSE | 2.9210% |
| Chosen probe wins against paired impulse | 32/32 |
| Chosen probe improves on frozen prior | 32/32 |
| Chosen probe prediction NRMSE below 5% | 28/32 |
| Joint prediction-and-slow-rate requirement | 13/32, versus 0/32 for impulse |

The last row matters: prediction improved reliably in this comparison while fine parameter
identification remained noisy. Choosing two modes in all 32 fits does not mean their rates were
all recovered within 10%. The complete trials are retained, including the failures.

This test supplies a working chain:

```text
boundary interaction → learned dynamical state → chosen probe
→ changed-medium interaction → revised state → predicted/actionable consequence.
```

## What was learned

The minimal physical family is

```text
ẋ = −L_ε x + e₁u,       y=e₁ᵀx,
L_ε = [[2,−ε],[−ε,ε²]].
```

It is passive: `xᵀL_εx=y²+(y−εz)²`. Every member has the same static response, 1, while the
slow rate tends to `ε²/2`. The tested parameters are 0.2, 0.4, 0.8 and 1.6.

The larger media have two eight-cell rings with additional internal contacts, one bridge of
weight 0.015, 0.04, 0.1 or 0.3, heterogeneous capacities, and one connection to an exterior
reference. Three independent random geometries are used. The learner sees one boundary input
and one collocated output; neither their graph nor its dimension is an input to identification.

Each identification uses eight noisy pulse trials, four for fitting and four for independent
model-order selection. The observation interval contains 1024 samples at step 0.5. Test drives
contain 2048 samples and include new pulses, random held inputs and a chirp. Noise standard
deviation is 0.05% of peak impulse output in the primary experiment.

The primary learner forms a Hankel matrix of the observed response, obtains a stable reciprocal
realization, and chooses the smallest order whose validation error is within one measured
variance-of-the-mean of the best candidate. It considers up to twelve modes. The high-noise
probe comparison instead fits one- or two-mode positive exponential responses to each known
input waveform, with the same multistart least-squares method and independent-validation BIC
selection for both designs. The two-mode capacity for that exploratory comparison comes from
the preceding clean-data observation, not from the new medium's matrix.

Input-effort units are the declared quadratic control units. No claim is made that the numeric
budget is one joule, or that a linear dissipative network is the whole parametron ecology.

## Run and use the model

Observed runtime environment: Python 3.13.12, NumPy 2.5.4, Matplotlib 3.11.2, SciPy 1.18.1.
Each recorded numerical run took approximately one to five seconds, excluding environment setup.
One JSON-serialization exception in the first probe-design attempt was corrected without changing
the numerical method. No training job
or external dataset is required.

From this directory:

```bash
uv run --with numpy==2.5.4 --with matplotlib==3.11.2 python experiment.py
uv run --with numpy==2.5.4 --with matplotlib==3.11.2 python consequence.py
uv run --with numpy==2.5.4 --with matplotlib==3.11.2 --with scipy==1.18.1 python probe_design.py
uv run --with numpy==2.5.4 --with matplotlib==3.11.2 --with scipy==1.18.1 python active_probe.py
```

A saved learned model operates without the source medium:

```bash
uv run --with numpy==2.5.4 python use_model.py results/learned_model.json \
  --target .05 --time 2 --release 1 --effort 1
```

`--drive input.json` predicts the return to a JSON array of input samples. `--out file.json`
writes the response or the selected control. `results/relearned_model.json` is the first
chosen-probe realization after the material change, selected by trial index, not by test score.

Files:

- `experiment.py`: environments, noisy boundary acquisition, learned realization, comparisons.
- `consequence.py`: delayed, effort-capped actions and the observation/noise frontier.
- `probe_design.py`: equal-effort temporal-shape comparison.
- `active_probe.py`: probe selection from the retained learned model, then re-learning.
- `use_model.py`: standalone prediction and bounded action through a saved model.
- `THEORY.md`: exact statements underlying identification, control and probe selection.
- `results/*.json`: configuration, fitted parameters, all cases and all recorded failures.
- `results/summary.csv`: compact table of learned ranks, rates and prediction errors.
- `results/*.png`, `results/*.pdf`: figures and exportable versions.

## Research decision

This result earns further work on a dynamical experimentalist: a compact retained response that
selects interventions, updates from returned consequences, and acts within physical budgets.
The determinant's immediate practical role is choosing informative contacts/probes at equal
resource expenditure. The experiment does not yet grow its physical contact graph or learn a
nonlinear parametron medium; those are distinguishable extensions of this running loop, not
premises smuggled into its reported result.


The subsequent [scaling and composition study](SCALING.md) now joins up to 1,024 learned regions
without global retraining: 16,384 physical state coordinates become 3,841 retained coordinates,
with 0.0618% whole-output NRMSE and a measured 1.93× CPU speedup at that size. It also selects and
executes a new contact from the learned regional responses. `composition.py` is the executing
join, and `scaling.py` records its resource behavior and contact-selection outcome.
