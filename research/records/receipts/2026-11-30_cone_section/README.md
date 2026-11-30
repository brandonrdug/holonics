# The cone section: numeric checks

Receipts of [the cone-section record](../../2026-11-30_A_RECEIVER_IS_A_SECTION_OF_A_CONE_THE_DOPPLER_FACTOR_IS_A_CONIC_WITH_ITS_SOURCE_AT_THE_FOCUS_CONVERGENCE_IS_ANSWERED_LOCKED_OR_RUNS_AWAY_BY_THE_SIGN_OF_ITS_STORE_AND_A_RING_HOLDS_BY_ITS_WINDINGS.md) (§8).

`python3 -I checks.py > checks.out` (host, standard library only, a few seconds). It checks the Doppler conic
at three speeds, integrates one Kepler orbit (fourth-order Runge–Kutta, step `10⁻⁴`, twenty time units) against
its hodograph circle, checks the six-ring's modes against `2 cos(2πk/6)` and prints the closed shells, and
prints one Jeans length.
