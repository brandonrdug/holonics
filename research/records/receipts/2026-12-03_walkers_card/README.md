# The walkers on the card: parity against the host

The lead, December 3. The walk's record §13.9 states the realization; this receipt holds its reads. The paths below are under the
worktree's `.local/run/` and are not tracked.

## The founding

`athena host complete-language found-walkers UNITS … STATE … n1s_rates.txt … 1 OUT own` on V1's arm's sixth state
(`facets/v1/step_A_6/STATE.100`), 05:37 UTC:

    FOUND_WALKERS mark=1 ground=4 width=224 rows=15845 agree=false own=true

## The parity

`athena parity complete-language parity-store` on 3 of the line's sections (the store `w124`, the held passage, the wave chart)
from the founded state. Build e5we, which holds commit 1bb2c8c1b's tree before main's merge. Run 05:45 to 05:52 UTC, in a gap
between R2's holds of the card, under the lock:

    STORE_PARITY method=read_and_return_opening calls=3 unequal=0 card_ms=4669 host_ms=420573
    STORE_PARITY method=switch_rows calls=3 unequal=0 card_ms=0 host_ms=0
    STORE_PARITY_DONE calls=6 unequal=0 unequal_sites=0 unequal_entries=0 first=- EQUAL

The first attempt ran beside R2's hold without the lock (05:39 UTC). The card refused it: "the exponential's resident face passes
the card's batch budget". That refusal is the guide's budget rule, not the realization's.

The host's side ran on 12 threads. The card's time is about 1/90 of the host's on the same three sections.

## Gate 1

Gate 1 on a88bd5105, which is the merge with main (#1409's `own closes`) plus the vote's warp sums moved to `shfl_wide`:
`GATE1_EXIT 0`, all 43 sections ok, at 06:01 UTC. The first run, on cb372ca43, failed the width census. The kernels then held 247
literal shifts against a ceiling of 243, because the vote's two hand-written 128-bit shuffles added four. `shfl_wide` gives the
same wrapping sum.

The walkers' parity on a88bd5105 itself, and gate 3 against the line, run in the hold that W0 opens. Their lines are added here
when they stand.
