# The full S5 read under the S4 contract: INCOMPLETE (stopped at a hard passage bound)

- **Source:** 796ec7fe (source accepted); developer gate and build PASS.
- **Command:** `bank_kernel swap s5-training.tsv s5-held.tsv train-transcripts.txt 64`, whole utterances, one job, a
  1 GiB scope, outer deadline 230 s. It launched at about 11:27 UTC under S4, before the user's 11:28 steering (S6).
- **Result:** exit -15. The watcher stopped the run at the held staging passage: 3637966 ns against its hard bound of
  3562084 ns (a single prior measurement), an excess of 75882 ns. Wall 183256431532 ns; peak RSS 170580 KiB.
- **What completed before the stop, within bounds:**
  - acquisition passage: 7144744254 ns;
  - training endpoint passages: 391850975 and 640381849 ns, against a bound of 644592067. Both deposits were accepted
    and moved, absorbed 2.
  - all 26 acoustic blocks;
  - both held recordings.
- **What did not run:** the four arms, so there is no `Φ_ij`, no interaction and no acceptance outcome. Nothing
  scientific is claimed.

The stop is the declared S4 protocol acting on a sub-millisecond-scale timing forecast. It is not a native refusal,
assertion, memory event or scientific failure. This label stands. The next read runs under the S6 contract (record §17),
which the user's direct steering authorized before it launched; it is not a retry with a raised limit. The full log is
`s5full.log` beside this file, and it holds no private path.
