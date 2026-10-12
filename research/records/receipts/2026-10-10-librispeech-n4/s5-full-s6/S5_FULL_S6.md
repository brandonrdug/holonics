# S5, the balanced 2×2 on whole LibriSpeech utterances under S6: the fixed acceptance FAILS

- **Source:** 796ec7fe (source accepted); developer gate and build PASS. The binary was built from that tree.
- **Command:** `bank_kernel swap s5-training.tsv s5-held.tsv train-transcripts.txt 64`, ring 12, one job.
- **Contract:** S6 (record §17, commit 1da1a685), recorded before launch. The one hard limit was the whole-command
  deadline of 230 s, the fixed projection 229954179004 ns from the S5 cost read. Unit times are telemetry.
- **Inputs:** `S5_INPUTS.md` (hashes verified independently by the reviewer); acquisition: the first 64 labels of the
  training transcripts (book 45); training books 24055 and 12060; held books 1857 and 1627, all distinct.
- **Measured:** exit 0; wall 183829086731 ns; peak RSS 170720 KiB. The full log is `s5six.log` beside this file (sha256
  `a062b0685eb5ad9a95ae0280620e0d0abfc58b4aea3fe77425c96ada9c25b495`); it holds no private path.

## Result

Training: both deposits were accepted and moved, absorbed 2, with the guards held. The transcript producer stayed frozen
at commit 57 on every fork. The contact and `W₀` were unchanged after every held arm. Transcript `j`'s read was
identical across both audio arms.

| Φ (`G = I`) | transcript 1 (`3081-166546-0018`, "WHAT DOES HE WANT") | transcript 2 (`8297-275155-0021`, "HONESTLY") |
|---|---|---|
| audio 1 (`3081-166546-0018`) | `Φ_11 = 2561192327637039/144115188075855872` | `Φ_12 = 1862866655701039/144115188075855872` |
| audio 2 (`8297-275155-0021`) | `Φ_21 = 10244782629919705/576460752303423488` | `Φ_22 = 7451474425879513/576460752303423488` |

- **Columns, required.** Transcript 1 favours its own audio: `Φ_11 − Φ_21 = −13319371549/576460752303423488`.
  Transcript 2 does **not**: `Φ_22 − Φ_12 = +7803075357/576460752303423488`.
- **Rows, diagnostic.** `Φ_11 − Φ_12 = 10655604125/2199023255552` and `Φ_22 − Φ_21 = −665976573/137438953472`.
- **Swap interaction.** `Δ = 21043/2199023255552 > 0`. It equals the series `Σ_k (p_1 − p_2)_k (y_1 − y_2)_k` exactly
  (asserted). Its 56 coordinate contributions are in the log and carry both signs; two are zero.
- **The `W₀` baseline:** `Δ = 0`, asserted.
- **Blockers:** none (`f_1 ≠ f_2`, `p_1 ≠ p_2`, `y_1 ≠ y_2`).
- **Decoded face** (separate from the carrier comparison): every arm's leaders are the same 17 tied classes, so the
  release held and nothing was emitted.
- **Acceptance** (`Δ > 0` and both columns): **FAILED**, on the second column. The interaction is positive, but the
  fixed gate requires both held utterances to favour their own audio, and transcript 2 is predicted better by audio 1.

What this reads, on this population only: after two training deposits, the learned contact's predictions carry a
positive paired interaction, but not matched-audio preference for both held utterances. It is no capability claim
either way, and no population is reselected, no extra training added and no limit raised.

## Telemetry deviations under S6 (logged, never an abort)

- The second training endpoint passage took 649406389 ns, against the S5 cost read's 644592067 ns (+4814322 ns).
- The held staging passage took 3516098 ns, against 3562084. The arm passages took 95494673, 93268152, 91887265 and
  90729696 ns, against 94758403 (the first is +736270 ns).

## Memory evidence: correcting my earlier claims

While this read ran, `/proc/<pid>/cgroup` of the process matching `examples/bank_kernel swap` (pid 1203813) showed the
cgroup `/user.slice/user-1000.slice/user@1000.service/app.slice/app-com.anthropic.Claude-21951.scope`. That cgroup's
`memory.max` was `max`, and every ancestor's `memory.max` was `max` too. So the `systemd-run --user --scope -p MemoryMax=…`
wrapper in my runners did **not** place the observed process in a capped scope.

My receipts' "7 GiB scope" and "1 GiB scope" statements for my developer reads, the S3 pilot and this read are
therefore **unverified, and likely false as enforcement claims**. They are corrected here and not silently kept. The
measured peaks (at most 2770068 KiB for the developer runs; 168576–170720 KiB for the corpus reads) stayed far below
every stated figure, but no cap was established.

The shared `2³³`-byte parent slice belongs to the validator's runs. My jobs were not in it. A later launch of mine must
establish its memory enclosure by evidence before claiming it.
