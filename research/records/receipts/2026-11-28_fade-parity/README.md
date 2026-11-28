# The card's fade covector against the host's (November 28)

**What differed.** On W134's state (built e5re, e5rf and e5rg), `parity-store` on 3 sections gave the host's faces at every site, and 48
covector entries differed: all 16 of family 35, `fade`, in each of the 3 calls (`read_and_return_opening`). At the first entry the card
read −778,438,483,716,855 and the host −798,675,981,796,437 on e5rf, and −781,856,920,125,583 against −802,094,418,205,164 on e5rg:
the card about 2.5% under the host, and the gap 20,237,498,079,58x on both builds.

**Why.** W134's field reads twice (the mark) and compares its opening. The host's `Constitution::returned` runs `returned_with` for each
of the two reads, and each runs `opening_compare_return`, whose cavity return adds each ring's fade covector. The card (G180,
`Resident::batch`) runs the opening's return once, into a buffer of its own that the run then adds twice (`field_wide_add`), so that the
first read's ticks stand without the opening's buffers beside them. The cavity kernel `field_cavity_pace_back_all` added the fades through
the words' pointer `FieldWords::gfade`, which `run_one` points into the pass's covector, so that share entered once and was halved with
the two reads' sum. Every other entry of the opening's return went through the buffer it was handed. The host is the law's; the card is
repaired (`opening_back` points the fades and the second fades into its own `g`). A field that reads once keeps its bits.

**Why no gate saw it.** The card parities of November 24 and 25 founded the opening's chart at zero (`with_opening`), where the
comparison returns nothing to the clocks (the "opened" and "carried" cases of the second fades' parity read the same fades), and gate 3's
parity read LINE_W109's state, which holds no fade (`tools/state_families.py` on it: fade, fade_rate and units missing against W135c's
end).

**Receipts.** `card_tests.txt`: under the card's lock at 14:32 UTC, the new test
`the_opening_compared_in_a_field_that_reads_twice_returns_its_fades_on_the_card` on the build before the fix (16 entries unequal, all
fades: 1,005,256,740 on the card against 1,915,300,374 on the host at the first) and on the fixed build (every entry equal in all six
cases), with the four fade parities before it passing on the fixed build. Gate 1 passed. Gate 3 (`gate3.txt`) is `tools/gate_engine.sh`
on LINE_W109 with its parity on W135c's end (`TRAINS`, `PARITY_FROM`), the state W136s trains from. Its first try took the lock at
16:29 UTC, read its first two sections in 423 s and 310 s on the host's side at every hardware thread, and was killed by the kernel
in its third at 16:43 (the unit's peak 14.2 GB resident and 17.4 GB of swap, beside the lead's runs; nothing outside it was killed).
The host reference folds a covector over the whole material and holds a region's pass on each thread, so the gate's LINE now names
the parity's host threads (`PARITY_THREADS`, 10 here). The second try took the lock at 19:56 UTC and its parity read EQUAL at 20:11
(3 calls, 0 unequal entries; the host's side 847 s on 10 threads at about 17 GB resident, where 13 GB had been projected from 1.3 GB
a thread: the resident set is about 6.6 GB beside about 1 GB a thread). The 24 reproduced sections equal LINE_W109's lap (24 of 24)
and the lap's read is equal byte for byte (`cavity.tsv`): GATE_ENGINE EQUAL. The gate's last lines (the parity's, the
reproduction's and the read's comparisons) were run by hand on its outputs at 20:31: the gate's comment was edited while it ran,
bash read the shifted script after its last step, rewrote `read.log` with a stray line and stopped on a syntax error. The read's
output (`cavity.tsv`, written 0.4 s before that) stood; its MEASURE line was lost.

**For the line.** Every lap that trained a marked field with the opening and the rings' fades on the card since November 24 took the
fades' covector short by half the opening's cavity share. A build with this repair does not reproduce those laps' fades; it is a change
to the line that enters by the lap rule (an arm beside its control).
