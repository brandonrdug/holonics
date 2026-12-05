# A center is a crossing of null lines, its boost read in imaginary time is a turn whose closure is a temperature, and a horizon's constant is a count

[derived, proved and measured; a thread of December 5, the mathematics and physics side of a lens on centers as null-cone
crossings, horizons, holography and units] Status: what a "center" is when no center is privileged, how a horizon's
temperature comes from regularity at a crossing, why the cosmological constant's smallness is a count and not a tuning, and
whether a sound in a medium ever fades. Lean: `HolonicsResearch/Physics/Spacetime/HorizonCrossings`. Receipt:
`horizons.py` with its output (CODATA 2018 and Planck 2018 constants, from training).

Neighbours: the record of November 15 on a stretch becoming a quotient (`gr.horizon-stretch-becomes-quotient`: a receiver at
acceleration `g` is thermal with `k_B T = ħg/2πc`), the record of November 26 on a world horizon as the corner where a
reader's outgoing cone meets its return (`gr.bounded-clock-finite-diamond`), `gr.horizon-relative-completeness`,
`Geometry/ConicsInLattices` (a logarithm is a boost's time) and `Geometry/Crystallographic` (integer boosts never return,
turns do). This record adds the Lean for the turn, the regularity, the two horizons, the absence of a center, the Hubble
sphere and the constant.

## 1. A center is where two null lines cross, and its boost is a turn in imaginary time

The boost of rapidity `η` keeps `t² − x²` (`boost_keeps_the_interval`). It fixes one point, where the two null lines
`t = ±x` cross. That point is a center only for the boost: every point is the crossing of its own pair of null lines, so no
crossing is privileged.

Read the same boost with `t = iτ`. The interval becomes `−(τ² + x²)` (`wick_turns_the_interval`), and the boost at
rapidity `iθ` is the turn by `θ` (`imaginary_boost_is_a_turn`). A real boost never returns: `cosh η = 1` only at `η = 0`
(`boost_returns_only_at_rest`). The turn returns exactly at whole turns, `θ ∈ 2πℤ` (`turn_closes_at_two_pi`,
`turn_returns_exactly_at_whole_turns`). In imaginary time the crossing is the center of a disk, and the boost's
never-ending clock becomes a turn with a period. That is the "imaginary time in the origin of a face": the interior of a
crossing, read as a turn.

## 2. Regularity at the crossing fixes the clock, and the clock is a temperature

Near a horizon the metric factor is `f(r) ≈ 2κ(r − r_h)`. The proper distance `ρ = √(2(r − r_h)/κ)` turns it into `κ²ρ²`
(`near_horizon_is_a_disk`), so the imaginary-time plane is a disk of radius `ρ` and angle `κτ`. The disk has a cone point,
an angle defect `2π − κβ`, unless the imaginary period is `β = 2π/κ` (`crossing_is_regular_iff`). That period is the inverse
temperature: `T = κ/2π`. Nothing is put in. The crossing must be an ordinary point, and that fixes the clock.

| Horizon | Factor | Slope at the horizon | `κ` | `T = κ/2π` |
|---|---|---|---|---|
| black hole | `1 − r_s/r` | `1/r_s` (`schwarzschild_slope`) | `1/(2r_s)` | `1/(8πGM)` (`hawking_temperature`) |
| de Sitter | `1 − r²/ℓ²` | `−2/ℓ` (`de_sitter_slope`) | `1/ℓ` | `1/(2πℓ)` |
| accelerated reader | the hyperbola `x² − t² = 1/a²` | | `a` | `a/2π` (Unruh; the November 15 row) |

Measured from the constants (receipt):

| Body | Temperature | Entropy (in `k_B`) |
|---|---|---|
| Sun as a hole | `6.2 × 10⁻⁸ K` | `1.05 × 10⁷⁷` |
| Sgr A* | `1.4 × 10⁻¹⁴ K` | `1.9 × 10⁹⁰` |
| M87* | `9.5 × 10⁻¹⁸ K` | `4.4 × 10⁹⁶` |
| de Sitter horizon | `2.2 × 10⁻³⁰ K` | `3.3 × 10¹²²` |

A hole is colder than the microwave background (`2.7255 K`) above `0.0075` Earth masses. So every hole born of a star takes
in more than it gives.

## 3. No center is privileged, and the Hubble sphere is its own horizon

**No center.** Take a continuous velocity field that every observer reads with the same law,
`v(a + x) − v(a) = v(x) − v(0)`. It is linear, `v(x) = Hx` (`no_privileged_center_is_hubbles_law`). Hubble's law is
therefore not a fact about where we stand. It is the only expansion in which every point is a center, which means no point
is one.

**Black hole cosmology.** At the critical density `3H²/(8πG)`, the mass inside the Hubble radius `R = c/H` has Schwarzschild
radius `2GM/c² = R` exactly (`hubble_sphere_is_its_own_horizon`). The `8π` of Einstein's coupling cancels against
`2·(4π/3)·3`. With the measured `H₀ = 67.4 km/s/Mpc`:
- `R = 1.37 × 10²⁶ m`;
- the mass inside is `9.2 × 10⁵² kg`;
- the ratio of its Schwarzschild radius to `R` is `1.000000000000`.

A flat universe at its critical density is, by its own numbers, a region whose radius is its horizon.

## 4. The constant is a count, not a tuning

The cosmological constant has units of an inverse area. Its horizon has radius `ℓ = √(3/Λ)`, and the horizon holds
`S = πℓ²/ℓ_P²` Planck cells (a quarter of its area in Planck units). So `Λ ℓ_P² = 3π/S`
(`lambda_is_three_pi_over_the_horizon_count`). From the measured `Ω_Λ = 0.6847` and `H₀`:
- `Λ = 1.09 × 10⁻⁵² m⁻²`;
- `Λ ℓ_P² = 2.85 × 10⁻¹²²`;
- `S = 3.31 × 10¹²²`.

The famous small number is the reciprocal of how many cells the horizon counts. It is not a dial set to 122 places. "Fine
tuning" reads a count as a coincidence. The physical question is why the horizon counts `10¹²²` cells, and that is a
question about the age and contents of what it encloses, not about a tuned constant.

## 5. Where the entropy sits

The microwave background holds `1.6 × 10⁸⁸ k_B` in the whole Hubble sphere. A single black hole the mass of Sgr A* holds
121 times that, and M87* holds `4.4 × 10⁹⁶`. The horizon bound of the sphere is `2.3 × 10¹²²`. The entropy of what we see
sits in the supermassive holes, the "basins". They are the places where the outward windings cross most densely, not
centers.

## 6. Does a sound fade?

In a finite medium with no loss, no. Every invertible move of a finite set of configurations has a power that is the
identity (`finite_medium_returns`), so the state returns exactly. A single mode of any frequency comes within `1/(n + 1)` of a
whole number of turns at some step `k ≤ n` (`a_mode_returns_near_a_whole_turn`, Dirichlet), so it returns as near as one
likes, given time.

With loss, the energy does not vanish. It is transported to other modes and to the medium's heat
(`HNN/CrossingsAndFolds.absorbed_power_drives_the_receiver`): the sound takes a different face. What fades is one receiver's
reading of it, a fold that no longer resolves where it went.

## Limits

- The Euclidean section and the regularity argument are standard (Gibbons and Hawking; from training). The Lean proves the
  algebra and calculus of each step, not that the quantum state is thermal.
- The Hubble-sphere identity is exact for a flat universe at critical density. That this makes the universe a black hole's
  interior is a reading, not proved; the Lean holds only the identity.
- `S = πℓ²/ℓ_P²` is the Gibbons–Hawking count (from training). `Λ` here is computed from `Ω_Λ` and `H₀`; the Planck 2018
  quoted value `1.1056 × 10⁻⁵² m⁻²` uses slightly different inputs.
- The entropy budget is in the spirit of Egan and Lineweaver (2010), cited from training; the receipt computes only the
  CMB and three holes.
