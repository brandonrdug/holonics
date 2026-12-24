# Return periods, dissipation and the price of an intermediate visit

**What does a Holon have to retain?** For a specified comparison between two possible histories, retain enough to reconstruct the likelihood ratio. For a subsequent intervention, also retain enough to predict how the receiver responds to it. The first requirement admits an exact, economical test. The second can fail even if the first holds.

The example here is a returning disturbance. A path can close before the receiving site has recovered. A later arrival can have lost the spatial contrast by which it would have been recognized. A third possibility is easy to overlook. The disturbance reaches the receiver and the receiver measures a quantity on which the disturbance has zero projection. These produce similar failures at an output port and call for different interventions.

## 1. A measurement of preservation

Consider one observed class of possible paths, with positive weights $p_i,q_i$ under two laws on common support. Define $P=\sum p_i$, $Q=\sum q_i$ and $r=P/Q$. The directional information that disappears on merging this class is

$$
\mathcal H=\sum_i p_i\log(p_i/q_i)-P\log r
=\sum_i\left[p_i\log\frac{p_i}{r q_i}-(p_i-r q_i)\right]\ge0.
$$

The bracket is nonnegative separately for every path. **The merge is lossless for this comparison exactly when every $p_i=r q_i$.** [ReturnScales](../lean/HolonicsResearch/Aeon/Production/ReturnScales.lean) proves `hidden_split`, `hidden_nonneg` and `preserved_iff` without requiring that a cell carry unit mass. Summing over cells gives the loss of relative entropy for probability laws. Where support differs, distinguish impossibility from censoring before taking logs. Do not smooth a missing observation into a possible path.

For a path and its reversal the log ratio is the sum of edge log ratios around the circuit, as in [PathReversal](../lean/Holonics/Aeon/Production/PathReversal.lean). A potential difference telescopes. On a rectangular periodic grid a curl-free edge field then leaves only two periods, $h_\phi,h_\theta$. To see this, subtract the constant increments that reproduce those periods and integrate the remainder from a basepoint. Elementary square detours and either periodic generator change the integral by zero, so the resulting potential is single-valued. Hence

$$
\log(p_\gamma/q_\gamma)=q h_\phi + p h_\theta
$$

for a path winding $q$ times around one axis and $p$ times around the other. With a local departure from this law add the circulation of the residual field along the path. A single altered bond contributes $\delta c$, with $c$ its signed crossing count. This represents the residual using a sparse choice of edges. An orthogonal Hodge decomposition would require an inner product and can spread the same contribution over many edges.

**A finite test.** Run `python3 -B research/return_cycles.py` with assertions enabled. The [program](return_cycles.py) enumerates first returns by exact integer propagation on a heterogeneous $5\times4$ torus through tick 20. Each step has denominator 32. Symmetric conductances vary by edge. East/west odds are 2 and north/south odds are 3. Waiting consumes the remaining weight. Starting at the origin, absorb on the first positive-time revisit, including a wait at the origin. Retain the lift in the cover. Reversal preserves the no-earlier-hit condition.

| Observable | Detailed nonempty cells | After pooling | Pooled cells losing directional evidence |
|---|---:|---:|---:|
| Time and winding → winding | 298 | 39 | 0 |
| Time and winding → time | 298 | 20 | 17 |
| After changing one contact, time and winding → winding | 298 | 39 | 38 |
| After the change, time, winding and signed contact → winding and signed contact | 812 | 113 | 0 |

The first law gives $2^{5q}3^{4p}$ on every path. Its first four example odds are $32,81,2592,32/81$ for $(1,0),(0,1),(1,1),(1,-1)$. With an extra unit on the origin's east exit, paid from waiting, the $(1,0)$ odds become $48$ at tick 5 and $6941/146$ at tick 7. Time now carries evidence even after the winding is known. That edge can be crossed outward only on departure and inward only on arrival, so $c\in\{-1,0,1\}$. Measuring it restores the exact ratio $2^{5q}3^{4p}(3/2)^c$ for every duration. The program reconstructs the old marginal from the refined counts and checks all 113 ratios are distinct. Every sufficient deterministic summary on this support needs at least 113 values. A local change of one rate has changed the minimal state for a global comparison.

The last two rows compare different refinements. The count 38 detects variation **across times** in already pooled path odds. It is a lower bound on the number of winding cells that lose microscopic evidence. The label $c$ is computed from steps, independently of the measured odds. On a different section even one contact may need an unbounded counter.

**How expensive is the loss?** Condition on a first hit by tick 20, including zero winding. With the altered contact the information against reversal is 0.2268829 bits per hit. Winding alone retains 0.2255347, winding plus time retains 0.2255408 and winding plus the contact retains all 0.2268829. Time alone retains zero because every reversed path takes the same time. Thus 38 failing cells correspond to only **0.594%** of the total directional information. The exact minimal record and an economical record can differ. Charge the added memory and test whether the lost distinction matters at a consequential exit. The script uses exact masses and cross-products for equality, evaluating logarithms numerically only for display.

For renewal, distinguish a first hit $F_t(w)$ from a visit $V_t(w)$. With $V_0(0)=1$, the program checks $V_t(w)=\sum_{s=1}^t\sum_z F_s(z)V_{t-s}(w-z)$ in both drives. At tick 10 the $(2,0)$ visit has weight $147456/32^{10}$ and zero first-hit weight. Every such path already returned at tick 5.

## 2. What a thermal return counts

[Neon's one-orbit calculation](ZETA_CONSTITUTIVE_UNIFICATION.md) keeps the factor $m$ in the curvature of a repeated cycle. For several alternative excursions that return to **the same renewed state**, we can also isolate two sources of fluctuation. Take $K=\sum_i g_i e^{-\beta E_i}<1$ with positive $g_i$ and finitely many choices. Write $\mu,\sigma^2$ for mean and variance of $E$ under the normalized excursion weights. For arbitrary concatenations including the empty one, $\mathcal Z=1/(1-K)$. Direct differentiation gives

$$
\frac{d^2}{d\beta^2}\log\mathcal Z
=\underbrace{\frac{K}{1-K}\sigma^2}_{\text{variation within an excursion}}
+\underbrace{\frac{K}{(1-K)^2}\mu^2}_{\text{variation in how many excursions occur}}.
$$

`renewal_curvature` proves the second derivative. The coefficients are the mean and variance of the geometrically distributed excursion count. There can be no variation between individual prices and enormous curvature from repeated visits alone. Two equal weights approaching $1/2$ already suffice to approach the pole. Multiplying only their individual orbit factors would miss primitive words such as $AB$. If the receiver changes on return, keep a kernel on receiver states. Multiplying independent scalar factors then needs a justification.

Three senses of “primitive” should stay distinct. A first excursion is indivisible at the chosen section. A primitive periodic word is not a power of a shorter word. A primitive spatial winding has coprime coordinates. A prime integer enters a particular arithmetic model through unique factorization. None of the first three demands prime coordinate values.

For finite canonical weights $S=\beta\langle E\rangle+\log Z=H(p)+\langle\log g\rangle$. At a fixed nonzero two-level gap $\Delta$ with equal multiplicities, ordinary Fisher information peaks at $\beta=0$. Sensitivity to a *proportional* change of inverse temperature has a different maximum,

$$
I_\beta=\frac{\Delta^2}{4\cosh^2 x},\qquad
I_{\log\beta}=\beta^2 I_\beta=\frac{x^2}{\cosh^2 x},\qquad
x=\beta|\Delta|/2,\qquad x\tanh x=1\ \text{at the peak}.
$$

`raw_peak`, `log_scale` and `capacity_peak` prove the distinction and uniqueness. Numerically $\beta|\Delta|\simeq2.39936$. This gives a reason to test multiple scales when gaps differ. It determines neither a unique architecture nor a Zipf law. Constant heat capacity suffices for the discrete length bound to be tight. In the continuous Cauchy–Schwarz argument equality requires constancy almost everywhere on a nontrivial scale interval. A fixed finite spectrum has analytic capacity tending to zero at $\beta=0$, precluding an exact positive plateau on any open interval.

Concentration of occupancy, divergence of the renewal count and survival of a few spatial modes are different measurements. A finite positive Gibbs sum is smooth. A renewal pole needs unbounded repetitions. A claim of thermodynamic condensation needs a specified population constraint and limiting family.

## 3. A torus selects its own transverse scales

On a magnetic surface the toroidal direction goes around the long way and the poloidal direction loops around the cross-section. In a [tokamak](https://www.ipp.mpg.de/1766212/tokamak), plasma current supplies an important part of the field that gives the lines their twist. A [stellarator](https://www.ipp.mpg.de/14779/stellarator) can impose twist through external coil geometry. This suggests two interventions. Hold the medium fixed and change a circulating drive, or change the medium that guides a fixed drive. A feedback loop may realize both at once. In particular, induction supplies an electromotive force around a circuit when its linked flux changes, even when local charge balance is unchanged. [Faraday's law](https://math.mit.edu/~djk/18_022/chapter12/section05.html) states the fixed-loop relation $\oint E\cdot dl=-d\Phi/dt$.

Use an ideal flat periodic rectangle of lengths $U,V$, area $A=UV$. Use $w=(q,p)$ for signed turns and $p/q$ for poloidal turns per toroidal turn when $q\ne0$. This $q$ counts turns. In plasma terminology the safety factor is a ratio. On an actual toroidal device the metric varies and there is also radial transport between surfaces. The following model deliberately omits that radial problem, magnetic islands, changing equilibrium and turbulent transport.

A primitive $w$ gives a displacement $d=(qU,pV)$ of length $L$. Bézout's identity rules out closure at a proper fraction of the straight traversal. A Fourier label $(i,j)$ is constant along the line iff $qi+pj=0$, hence $(i,j)=n(-p,q)$. These are precisely the transverse labels. In cycles per physical length,

$$
k=(-p/U,q/V),\qquad A^2|k|^2=L^2,\qquad d_\perp=1/|k|=A/L .
$$

A long primitive line threads the same area more densely. Now solve the constant-coefficient advection and heat equation with velocity $v\hat d$ and diffusion tensor $\kappa_\parallel\hat d\hat d^\top+\kappa_\perp(I-\hat d\hat d^\top)$. This is the simplest version of [anisotropic conduction](https://arxiv.org/abs/1505.05383). Applying the operator to $\exp(2\pi i n k\cdot x)$ kills drift and parallel diffusion. The contrast is stationary along the line. A moving probe following the line samples the contrast after $T=L/v$. The log attenuation of amplitude is

$$
H_n=4\pi^2\kappa_\perp n^2 |k|^2T
=\frac{4\pi^2\kappa_\perp n^2 L^3}{v A^2}.
$$

**Two powers come from the spacing of adjacent turns, one from time.** Mean heat is conserved on the torus. The amplitude decays by $e^{-H_n}$ and its squared magnitude by $e^{-2H_n}$. Repeating one trip $m$ times costs $mH_n$ at fixed frequency. Doubling the harmonic costs $4H_n$. Replacing a primitive winding by an unreduced multiple in the cubic formula would confuse the two operations.

Let a prepared receiver become ready after $\tau>0$. Take $B=\log(a_{\rm in}/a_{\rm min})\ge0$ as its amplitude budget, with positive input and threshold. A passive contrast can be read on return iff

$$
v\tau\le L,\qquad 4\pi^2\kappa_\perp n^2L^3\le BvA^2.
$$

**Some speed works iff** $4\pi^2\kappa_\perp n^2 L^2\tau\le BA^2$. The fastest admissible return is at $v=L/\tau$. Thus impedance matching at a lossless interface can coexist with an empty return window. Neon's equal scaling of permittivity and permeability changes the travel clock at fixed impedance. It moves the receiver through this window only if the moving probe shares that speed and the other parameters stay fixed.

For $\kappa_\perp>0$ and a ready receiver, the count of nonconstant real sine and cosine components that pass separately at this input amplitude is

$$
2\left\lfloor\sqrt{\frac{Bv A^2}{4\pi^2\kappa_\perp L^3}}\right\rfloor .
$$

This is a conditional count for one direction. It gives no power budget for exciting all components together. With $U=V=v=B=1$, $4\pi^2\kappa_\perp=0.01$ and $\tau=2.5$, the primitive $(2,1)$ arrives too early, $(3,2)$ carries one sine/cosine pair, and $(5,3)$ loses even the fundamental. All three are closed.

The integer lattice and its reciprocal give the crystal connection. Adjacent directions of determinant one produce another primitive direction by addition. Iterating that addition gives a Fibonacci sequence of pitches, yet at fixed area the loss eventually grows like the cube of the length. A hierarchy of directions alone cannot maintain fine detail. Under a spatial rescaling $s$ and temporal rescaling $r$, preserve the loss by taking $v'=sv/r$, $\kappa'=s^2\kappa/r$ and scale recovery by $r$. With $r=s^z$ this means $\kappa'=s^{2-z}\kappa$. A claim of fractal organization needs actual scaling across a range of resolutions, including how many branches survive. The geometric identities, multiplier reduction, speed test and scaling law are checked in [ToroidalReturn](../lean/HolonicsResearch/Physics/ToroidalReturn.lean). The PDE and interpretation are model assumptions and pencil calculations.

## 4. Solve et Coagula as a priced choice

For a prescribed time $t$ the Gaussian transport action for displacement $d$, constant drift $u$ and positive definite diffusivity $D$ is

$$
\mathcal A(d,t)=\tfrac{1}{4t}(d-ut)^\top D^{-1}(d-ut)
=\tfrac14(a/t+bt-2h)
$$

where $a=d^\top D^{-1}d$, $b=u^\top D^{-1}u$ and $h=d^\top D^{-1}u$. For $a,b>0$ the minimizing time is $s=\sqrt{a/b}$ and the excess is $b(t-s)^2/(4t)$. The two-dimensional density has a prefactor $1/(4\pi t\sqrt{\det D})$. Its peak is earlier, at $bt^2+4t=a$. Even with zero drift the density peaks at $a/4$ while the action alone keeps decreasing. Periodizing the density sums visits on all lifts. A first detection additionally requires the no-earlier-hit constraint. The optical principle of [stationary travel time](https://galileoandeinstein.phys.virginia.edu/7010/CM_03_FermatLeastTime.html) is another variational question. The allowed paths, boundary data, measure and time constraint decide which extremum is relevant.

For unit isotropic diffusivity, force a visit after a first displacement $x$ in time $t$, followed by $y$ in time $s$. The extra action is exactly

$$
\mathcal A(x,t)+\mathcal A(y,s)-\mathcal A(x+y,t+s)
=\frac{\|sx-ty\|^2}{4ts(t+s)} .
$$

The uniform drive cancels. Splitting never improves this term. **What could pay for the split?** Suppose a second, independently priced transverse label can be read and written on a new orientation at the visit. Give each primitive leg of duration $t$ on the unit square the log contrast cost $g t\|x\|^2$, $g=4\pi^2\kappa_\perp$. The relay transfers the remaining contrast to the new fundamental and pays $R$ for the change. Both legs must be physically admissible and the relay must be ready. This is a choice of cost functional. Using the same heat kernel twice would double count evidence.

| Route | Extra action | Contrast cost | Transfer |
|---|---:|---:|---:|
| Direct $(3,2)$ in time 2 | 0 | $26g$ | 0 |
| $(2,1)$ then $(1,1)$ in one unit each | $1/8$ | $7g$ | $R$ |

The direct route costs **$19g-1/8-R$ more**. At $g=0.01$ the relay wins exactly for $R<0.065$ in these units. `action_defect` and `relay_crossover` prove this under the stated costs. The routes have identical total winding, elapsed time and drive work. Only intermediate access to the contrast separates them. An actual density comparison must also include prefactors, volume of permitted intermediate states and any work of regeneration.

With multiplicities $m_j$ and prices $E_j$ in common units, the free energy functional is $\mathcal F[P]=\sum P_j E_j+\beta^{-1}\sum P_j\log(P_j/m_j)$. Substituting $P^*_j=m_j e^{-\beta E_j}/Z$ gives $\mathcal F[P]+\beta^{-1}\log Z=\beta^{-1}D_{\rm KL}(P\Vert P^*)$. For two available routes the relay log odds are $\beta(19g-1/8-R)+\log(m_{\rm relay}/m_{\rm direct})$. The sigmoid follows by normalizing the two masses. If all contributions are already negative log weights in nats use $\beta=1$. A model code price in bits needs a factor $\log 2$ for nats and independent calibration for energy.

## 5. Direction, shear and a failed echo

In the Gaussian model $h=q h_\phi+p h_\theta$ changes sign when both turns reverse. The forward to reverse density ratio is $e^h$. Pool the orientations and the result is even in the drive. With rows for opposite windings and columns for opposite drives, use the [paired price](EXCHANGE_WITNESSES.md) $C=-\log K$ for density $K$. For fixed time and diffusivity

$$
C_{+,-}+C_{-,+}-C_{+,+}-C_{-,-}=2h.
$$

All row and column offsets cancel. This is a four-price measurement of a period in this model. A general price table need not have a physical drive. Two directions $(q,p)$ and $(r,s)$ recover the two real periods exactly when $qs-pr\ne0$. For phases modulo $2\pi$, uniqueness additionally requires determinant $\pm1$. The pair $(1,1),(1,-1)$ cannot distinguish shifting both periods by $\pi$. Reversing both turns retains pitch. Flipping one reflects the helix. Neither count is by itself [magnetic helicity](https://magnetohydrodynamics.physics.wisc.edu/lecture29.html), which involves a volume integral with gauge and boundary conditions.

Shear supplies a distinct way to lose a mode. On a local lifted patch with $u_x=Sy$ and scalar diffusivity $\kappa$, a mode with angular wavevector $(k,l)$ evolves to $(k,l-Skt)$. Integrating its squared norm gives log attenuation $\kappa Q$ with

$$
Q=(k^2+l^2)t-Sklt^2+S^2k^2t^3/3
=t[k^2+(l-Skt/2)^2]+S^2k^2t^3/12 .
$$

Here the cubic is in **time at fixed initial wavevector**. It comes from progressively stretching gradients, distinct from the spacing law across primitive paths. The signed comparison of opposing tilts and shears gives $4\kappa Sklt^2$. Reverse the shear at $T$ with $l=0$ and the mode returns to its starting orientation at $2T$. It still pays an extra $2\kappa S^2 k^2 T^3/3$ over unsheared attenuation. This is an explicit example of restoring geometry while irreversibly losing contrast. See `shear_deriv` through `echo` and [shear-enhanced dissipation](https://arxiv.org/pdf/1604.01831#page=4). The linear profile does not extend across an ordinary periodic seam without additional boundary choices.

## 6. Origins and contacts

**Spiral core or global return?** Lift nearest-neighbour differences of a cyclic phase by their shortest signed increment, with a fixed orientation. On a periodic grid the circulation around each cell is an integer multiple of the period. Summing across a strip cancels internal sides. If $W_y$ is the horizontal winding on cut $y$, the local charges in the strip sum to $W_y-W_{y+1}$. The total charge on the closed grid is zero. A nonzero constant $W_y$ can coexist with no local cores. See `cut_jump`, `neutral` and `gradient_invisible`. A phase singularity depends on how phase is extended between samples. Verify spatial resolution and handle half-period ties before interpreting one.

The [executable example](return_cycles.py) uses a [Greenberg–Hastings excitable medium](https://arxiv.org/abs/patt-sol/9303005) with 11 states. Rest excites beside a state-1 neighbour. Each excited or recovering site advances one step modulo 11. A pulse on rings of length 10, 11 and 12 dies on the first ring and returns on the latter two. On a $64\times40$ periodic grid an intact band has $W_y=1$ everywhere with zero cores. Truncate the same band and the two ends carry opposite charges. Both patterns pass the cut identity at every frame through 160. This is one initialization, with an active transition rule. Passive linear heat alone cannot regenerate a pulse. The three-dimensional analogue of a spiral core is a filament around which a scroll wave turns. See [the physics of reentry](https://pmc.ncbi.nlm.nih.gov/articles/PMC9949723/).

**Can a branch elsewhere trigger an event here?** Linearize a reciprocal conducting medium at fixed boundary voltage. Let $B$ be its symmetric nonnegative power form for interior changes, $b$ a contact voltage difference, and $u$ the unit response $B(u,z)=b(z)$. A new path of conductance $g\ge0$ sees initial drop $d$ and driving-point resistance $r=b(u)$. [ContactResponse](../lean/HolonicsResearch/Physics/ContactResponse.lean) completes the square for the added total power $B(y,y)+g(d+b(y))^2$. At equilibrium,

$$
y_*=-\frac{gd}{1+gr}u,\quad
\Delta P_{\min}=\frac{g d^2}{1+gr},\quad
\Delta V_{\rm remote}=-\frac{gd}{1+gr}\,c(u)
$$

for a remote difference measurement $c$. A live contact is invisible there exactly when $c(u)=0$ for this response. For a floating system take observers that annihilate the null space. For example let $B=I$, $b(y)=y_1-y_2$ and $c(y)=y_1+y_2-2y_3$. Then $u=(1,-1,0)$, $r=2$ and the sum measured relative to the third site is unchanged even with positive extra power. Another receiver measuring $y_1-y_3$ responds.

[Streamer discharges](https://iopscience.iop.org/article/10.1088/1361-6595/abaa05) involve ionization fronts that reshape the field. [Volume conduction and ephaptic coupling](https://pmc.ncbi.nlm.nih.gov/articles/PMC4869512/) distinguish an extracellular field from its effect on another excitable element. The shared abstraction is a change of conductance, redistribution through the common medium, and a receiver-specific response. The calculation supplies the middle step. It predicts no next lightning branch or biological activation without a separate driven dynamics. In particular, each new contact changes the variational problem faced by the next one.

## 7. What to carry into Athena

### A check on the Phase 14 two-relationship read

The archived 2 GiB read has eight name groups, two receiving positions per group, and both exchanges of each pair of givers. For each of the 32 contexts there are two forced targets with the same `thanked ` prefix and equal-length alternative names. They differ at the first byte of the name. The free writing agrees when only the hidden target changes. The price of a forced byte is $32-\log_2(\mathrm{arc})$ on this build, using the [actual cumulative interval](../src/simplex/simplex.c) at the writing step. All measured arcs here are positive. For each segment, multiply the matched arcs across both orientations and divide by the exchanged product **before** taking logs. This gives an exact test for a zero contrast.

| Segment | Matched cost, bits per path | Exchanged minus matched, bits per pair |
|---|---:|---:|
| Requested operation with trailing space | 29.38094 | 0 exactly |
| First byte of partner | 0.03390 | +22.18903 |
| Remaining partner bytes | 0.00057 | +1.29078 |
| Whole path | 29.41541 | +23.47982 |

The operation has zero exchange value by design. For each context its arcs cancel exactly against themselves. Its **absolute** mean price is high, up from 6.11980 bits on the single-relationship prompts. Even the initial `t` costs 13.95771 bits on average with two relationships. All 32 free outputs diverge on the first byte. Of these, 22 begin `greeted` with the intended partner and ten begin `gave`. Supplying `thanked ` in the prompt instead yields 32 correct partners and +23.52251 bits per exchanged pair. Hearing the prefix and clamping it during writing are different operations.

Thus the exchange test is blind to the most expensive part of these paths. The panel specifies a desired operation that the story need not uniquely imply. It measures adherence to that convention. The next comparison needs contexts that actually distinguish operations, with a matched control for generally plausible alternatives. The prompts are related, so treat these as descriptive measurements.


A Holon can be small for one question and inadequate for another. Use the target comparison to determine which history distinctions are expendable. The [quotient criterion](../lean/HolonicsResearch/HNN/QuotientIrreversibility.lean) asks a stronger question about all future scripts. Revalidate a compression after a new contact, a changed receiver or a changed intervention.

1. **Separate operator and participant at the first differing exit.** For two related contexts, hold actor and receiving position fixed. Cross the operator alternatives with partner alternatives. Use complete admissible paths with explicit end boundaries. Decompose each cost into prefix through operation, partner conditional on operation, then suffix. Compute exchange on each summand and check their sum against the joint exchange. Under an identity-only swap a common operation price cancels by construction. A large joint gain can therefore coexist with no evidence about the operation choice.
2. **Measure the encounter before pooling.** Record whether the relevant operation was available, carried and voiced. Price the same target under the matched context and the exchange. Record age, intervening witnessed exits, and the signed change of the candidate's role. Compare at equal age across different histories and at equal histories across ages. Treat an administrative cutoff as censored. Multiple visits by one history are related. Report first and repeated encounters separately.
3. **Try to break the proposed summary.** Within one proposed state ask whether the matched/exchanged log odds still vary systematically with an omitted feature. Look first at the intervention that opened or closed the competing exit. Check the smallest successful split on fresh names and a different operation. A lossless statement requires complete support and unrounded likelihoods. With rounded prices report uncertainty and held-out gain after paying to carry the distinction. A price table of arbitrary scores supports exchange contrasts only.
4. **Test a relay only where the missing contrast is localized.** Keep input, total evaluation horizon, checkpoint, clock and initial remainders fixed. Compare direct recall, a witnessed intermediate handoff and an equally costly irrelevant handoff. Charge any transmission, stored state and update work. Require improved free choice on held-out blocks, alongside the price breakdown. If the operator is absent from all admissible paths, change exposure or support before testing transmission. If its cost improves but issuance does not, inspect the next selection boundary.

This is a proposal for measurement. No toroidal lattice, thermal clock, chosen gap, absolute age cutoff or synthetic excitation rule is prescribed for the production learner. The algebraic current example in the earlier note shows invisibility to a particular divergence measurement. An exchange gain is a dimensioned code comparison. Neither supplies evidence for gravitational mass, a force identification or an actual fusion equilibrium.
