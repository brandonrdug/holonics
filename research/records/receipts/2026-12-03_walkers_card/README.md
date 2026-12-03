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

## The parity on the final build

Build e5wg (a88bd5105). Founded from W0X: N1x's rates with `own closes` on R2's unmarked arm's third end
(`facets/r2/step_U_3/STATE.100`, the line as R2 leaves it), with the store its pass holds (`store-2026-12-02-wide-wave-raster`).
Run 06:46 to 06:53 UTC under W0's hold of the lock:

    STORE_PARITY method=read_and_return_opening calls=3 unequal=0 card_ms=4855 host_ms=409913
    STORE_PARITY method=switch_rows calls=3 unequal=0 card_ms=0 host_ms=0
    STORE_PARITY_DONE calls=6 unequal=0 unequal_sites=0 unequal_entries=0 first=- EQUAL

The first start on this state read the line's own store (`w124`), and its pass refused it ("a learner whose pass is of another role,
store or slices"). The parity then took the store the state holds. An earlier start, on R2's control end, was stopped by the host's
OOM killer at 06:44 UTC: a host read of another thread ran beside the parity's host side, which peaks at 13.6 GB.

W0's writes from W0S and W0X ran on the card under this parity. Its order fixed W0 as a host read, and the card's writes are the
host's bits.

## Gate 3

Gate 3 of e5wg (a88bd5105) against LINE_W109R_SHARES, every new part off, run 07:44 to 07:55 UTC under W0's hold:

    GATE_PARITY_FAMILIES covered
    GATE_REPRO sections=24 line_lines=24 equal=24 EQUAL
    GATE_READ cavity.tsv EQUAL
    GATE_WRITER forms.written EQUAL
    GATE_ENGINE EQUAL

Gate 1 on #1411's head dd37ad107 (main merged in, which adds #1413's host-only `potential` and touches no kernel) gave `GATE1_EXIT 0`,
all 43 sections ok. #1411 merged at f8fa94f52.
