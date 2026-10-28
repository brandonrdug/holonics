# Scaling the learned organization of computation

October 28, 2026. This extends the independent boundary-learning laboratory from isolated
identification/action to an executing composition and a choice of physical contact. It treats
scaling as a change in retained dimension, participation and connections, rather than only an
increase in a fixed model's size.

## Measured composition

Twelve previously learned local responses are reused in new grid arrangements. Each comes from
a sixteen-cell physical medium and retains three or four coordinates at the tested grain.
The composed whole is never retrained. The reference uses every physical interior coordinate
and the same declared sampled interconnect as the learned system.

| Coupled regions | Reference state | Learned state | Whole-output NRMSE | Reference / learned CPU time |
|---:|---:|---:|---:|---:|
| 4 | 64 | 16 | 0.0783% | 1.03 |
| 16 | 256 | 61 | 0.0713% | 0.83 |
| 64 | 1,024 | 241 | 0.0686% | 1.06 |
| 256 | 4,096 | 961 | 0.0610% | 1.56 |
| 1,024 | 16,384 | 3,841 | 0.0618% | 1.93 |

These are single-host CPU timings for 512 joined steps, medians of three warm runs, with the BLAS
thread count set to one. The workload supplies a fixed density of independent exterior inputs.
At the largest size the reference took 0.07750 s and the learned composition 0.04017 s.
Construction/factorization times are reported separately in `results/scaling.json`.

The local state reduction is 4.27× and the stored local operator coefficient reduction is about
13.24× at the largest size. End-to-end speedup is smaller because the contact system remains.
Of the learned system's 0.04017 s, about 0.02310 s (57.5%) was spent at the contact solve and
scatter, and 0.01635 s on local propagation/update. Both systems factor the same sparse port
pattern (37,334 factor nonzeros). Small cases are dominated by overhead; the learned system is
slower at 16 regions. This is a measured shift of the bottleneck from interior state to joining
it, not a universal performance law.

The 1,024 regions reuse twelve known types. The result tests composition into unfamiliar larger
arrangements, not identification of 1,024 independent unknown constitutions. The tested class is
linear and reciprocal. The library primitive records the numerical time step and contact law
rather than claiming its discrete composition is the exact flow of a continuously coupled ODE.

## The executing join

A region exposes its state and sampled input/output law:

```text
x_i+ = A_i x_i + b_i u_i,
y_i = c_i x_i+.
```

The contact network supplies `u=f−K y`, with `K` a weighted graph Laplacian. Put
`v_i=c_i A_i x_i`, `D_i=c_i b_i>0`. The coupled step is

```text
(I+D K)y = v+D f,
u = f−K y,
x_i+ = A_i x_i+b_i u_i.
```

`RegionalSystem.advance` implements these equations. It first propagates each interior, solves
only at the ports, and returns the reached input to each interior. It keeps no dense global
state-transition matrix. The port solve uses the positive symmetric chart
`I+√D K√D`. Changing the learned state dimension of a constituent does not change the role of
its boundary in this composition.

For the learned reciprocal realization `c_i=b_iᵀ`, `A_i=A_iᵀ` and `0<A_i<I`, its storage
`V_i=‖x_i‖²/2` obeys exactly

```text
V_i+−V_i = u_i y_i − ½ x_iᵀ(I−A_i²)x_i − ½ u_i²‖b_i‖².
```

Summing and using the contact law gives

```text
Σ ΔV_i + Σ local dissipation + yᵀK y = fᵀy.
```

The full sampled local medium has the corresponding positive storage metric (in its eigenbasis,
`Q_j=λ_j/(1−exp(−dt λ_j))`), with `Q b=cᵀ`. This is a genuine composing return of the chosen
sampled laws. The learned and full state coordinates need not coincide.

## Composition error has a consuming equation

Let `G` be the block-diagonal transfer of the actual regions, `G_hat` the learned transfers,
and let the same contact operator `K` join them. Their closed responses are

```text
T=(I+G K)⁻¹G,
T_hat=(I+G_hat K)⁻¹G_hat.
```

Multiplying on the left and right gives the exact identity

```text
T_hat−T = (I+G_hat K)⁻¹ (G_hat−G) (I+K G)⁻¹.
```

This states when local approximation is useful to the whole: its error passes through the
actual feedback responses. An isolated model's small error does not automatically bound every
newly joined receiver, but an actual composition can measure and refine the relevant directions.
Adding a new interior observation also changes the receiving family; the old one-port reduction
then owes that new reading. The experiment keeps the previously learned port family and changes
its exterior couplings.

## The learned whole chooses a new contact

In a separate 64-region arrangement, two adjacent blocks initially have one weak connection at
the top. Seven further nearest-neighbor contacts are possible across their shared boundary.
Each candidate has the same conductance charge, 0.15. A source and a target are placed on
opposite sides. The planner sees the learned regional responses and the possible port joins.
It does not see the sixteen-cell source matrices.

The learned zero-frequency operator is `M=diag(1/G_i(0))+K`. For an edge incidence `h`, weight
`w`, source `f` and target receiver `r`, the predicted transfer increment is

```text
Δ(rᵀM⁻¹f) = −w (rᵀM⁻¹h)(hᵀM⁻¹f) / (1+w hᵀM⁻¹h).
```

The planner ranks candidates by this expression. Its selected contact, row 7, was also best when
all seven actual physical joins were evaluated through 2,048 steps. The realized target response
was 0.0264515, versus 0.00468621 for the median equally costly candidate: **5.64×**.
The initial weakly connected arrangement returned 0.0000206581. That latter comparison includes
added material; the equal-cost comparison is the evidence about placement.

This is one geometric test case, not a broad contact-discovery benchmark. It implements an actual
change in the executing interconnect, beyond merely choosing an observation. Its current ranking
is zero-frequency; short-deadline objectives require the continuing response and its clock.

## The scaling variables

For this implementation a useful work model is

```text
per-step work ≈ Σ_active regions O(r_i²)
              + work of reached contacts and their solve
              + work of changing the retained organization.
```

The learning system can change `r_i`, the active region family, the contact graph and how often
each needs to act. Discovery and maintenance also cost work. Large raw input or physical state
need not force every internal detail to participate in every receiving action. A new task can
also expose modes the previous family did not need. The scaling object is this evolving
organization and its resource frontier, not one globally fixed parameter count.

The measured case shows two pieces of that argument: local learned reduction survives a larger
composition, and the same retained responses can select a more effective contact placement.
The next research emphasis follows from the measured bottleneck: interface organization and
regional refinement must scale along with the local state. Simply increasing the number of
regions would retain the port cost that now dominates the compressed interiors.

## Long-term scientific applications

| Application | What the shared machinery would carry | Useful consequence to pursue |
|---|---|---|
| Autonomous experimental science | Instrument responses, uncertainty-bearing modes, interventions and changed constitutions | Choose which experiment changes the useful model most per unit of time/effort, then consume that change in a new prediction/action |
| Multiscale multiphysics | Regional constitutive models, contact fluxes, retained slow modes and moving grains | Reuse and couple local knowledge while refining where the larger system exposes new behavior |
| Materials and devices | Phase/impedance response, pumping, dissipation and controllable contacts | Co-design a device's physical organization and the policy that uses it |
| Robotics and distributed action | Bodies with local clocks, contact constraints and attained consequences | Transfer learned local dynamics into a new arrangement and act through its actual coupled response |
| Mathematical research | Families of constructions, invariants, obstructions, navigators and received statements | Locate and compose reusable constructions and counterexamples; return them to the appropriate mathematical receiver |

These are directions for one common runtime, not measured capabilities of this linear notebook.
The long-term library should make a region's state, operations, clock, port maps and retained
fibre executable, so integrating it does not depend on an agent holding the entire research
history in its context. The whole should calculate the consequence of joining or changing a
constituent and expose the resulting residual at the receiver that matters.

## Positioning

Turing's learning-machine proposal and Shannon's chess/search programme are useful historical
precedents for making the organization of inference and learning part of the machine. Existing
software such as PyPHS and research on compositional port-Hamiltonian neural models also cover
important parts of this territory. The research claim to develop for Holonics is the common
learnable, changing object across representation, reception, action, material and scientific
applications, with its whole-system consequences measured. Priority or unique completeness is
not established by the present experiment.

Primary/comparator sources:
- [Turing, 1950](https://www.cse.msu.edu/~cse841/papers/Turing.html).
- [Shannon, 1950](https://archive.computerhistory.org/projects/chess/related_materials/text/2-0%20and%202-1.Programming_a_computer_for_playing_chess.shannon/2-0%20and%202-1.Programming_a_computer_for_playing_chess.shannon.062303002.pdf).
- [PyPHS](https://github.com/pyphs/pyphs).
- [Compositional learning with port-Hamiltonian neural networks](https://arxiv.org/abs/2212.00893).

## Run

```bash
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 uv run \
  --with numpy==2.5.4 --with scipy==1.18.1 --with matplotlib==3.11.2 python scaling.py
```

`composition.py` is the reusable join; `scaling.py` is its consumer and benchmark.
`results/scaling.json` preserves all sizes, timings, prediction errors and candidate-contact
outcomes. The PNG and PDF are generated from those results. No global model is trained here.
