# S7, correct against swapped training assignment on whole LibriSpeech utterances: the fixed acceptance PASSES at fresh reception

- **Source:** the accepted pin 6b0815a7. The binary `bank_kernel` (release) has sha256
  `27ad79e483604ce313730c36274871baff1348c8d9121e61c90efd5543e0f97a`, re-read after the run and unchanged from
  `S7_PROJECTION.md`.
- **Command:** `bank_kernel assign s7-training.tsv s7-held.tsv train-transcripts.txt 64`, ring 12, one job. The
  inputs and their hashes are in `S7_INPUTS.md`.
- **Contract:** S6, with the projection fixed before launch (`S7_PROJECTION.md`).
  - The whole-command deadline was 266 s, hard. The projection was 265879207810 ns.
  - The memory limits were a job cap of 1073741824 bytes inside `holonics-dev-opus.slice`, under its `2³³`-byte
    aggregate with swap 0, also hard.
  - Unit times were telemetry.
  - The 32 s build stays INCOMPLETE. The 90 s build stays a projection and protocol correction, not an S6 pass.
- **Measured:** exit 0 (`Result=success`).
  - Wall time under the controller was 206479604567 ns, measured over projected `206479604567/265879207810`, with
    59399603243 ns to spare. The native total was 206439221714 ns from launch.
  - The job's own peak was `MemoryPeak = 175423488 = 2¹⁴·3·43·83` bytes, under its 1073741824-byte cap.
- **The log:** `s7read.log`, beside this file, sha256 `7e638c1099b3b79c5410b11b2f80b11bfa3247018f2eaa7dc4cc12e9a0845048`. It
  holds every coordinate series and no private path.

## Training: one transcript continuation, two contacts

Audio 1 is `1447-130550-0000` and audio 2 is `1594-135914-0032`. Transcript 1 is "EASY GOING" and transcript 2 is
"WHEN SHE HAD DONE SPEAKING". Arm C deposits (audio k, transcript k), and arm S deposits (audio σ(k), transcript k).

| Deposit | Arm C | Arm S |
|---|---|---|
| 1 | audio 1 with transcript 1: `Φ = 11930355/2²⁹`, accepted, moved, absorbed `(0, 1)` | audio 2 with transcript 1: `Φ = 11930355/2²⁹`, accepted, moved, absorbed `(0, 1)` |
| 2 | audio 2 with transcript 2: `Φ = 22613015451741473/2⁵⁹`, accepted, moved, absorbed `(0, 2)` | audio 1 with transcript 2: `Φ = 22613015237904595/2⁵⁹`, accepted, moved, absorbed `(0, 2)` |

The first deposits are equal because both contacts start at the zero map, which reads `½‖y_1‖²` whatever the audio.
The training passage of both arms took 2034266026 ns.

The contact objectives are read on each contact's own retained statistics. They are the actual deposited comparisons,
taken relative to the zero map, with the target-energy constant omitted:

| Objective | Arm C | Arm S |
|---|---|---|
| cumulative | `−483136055717/2⁵⁹` | `−255598501161/2⁵⁸` |
| absorbed data | `−966563146149/2⁵⁹` | `−510979185961/2⁵⁸` |

## The four 2×2 reads (`Φ_ij = ½‖p_i − y_j‖²`, `G = I`; row `i` is audio, column `j` is transcript)

Each read is staged on the common post-training base, which holds no pending or staged handle. For each read, `Δ` is
asserted equal to `Φ_12 + Φ_21 − Φ_11 − Φ_22` and to its 56-term coordinate series `Σ_k (p_1 − p_2)_k (y_1 − y_2)_k`.
The terms are in the log.

| Read | `Φ_11` | `Φ_12` | `Φ_21` | `Φ_22` | `Δ` | series signs (+, −, 0) |
|---|---|---|---|---|---|---|
| C, seen inputs, fresh reception | `10456479242463981/2⁵⁸` | `12810202086091501/2⁵⁸` | `20912953133334657/2⁵⁹` | `25620395077304449/2⁵⁹` | `28559/2⁴²` | 30, 25, 1 |
| C, held transfer | `24696067136771033/2⁵⁹` | `17864635737592793/2⁵⁹` | `12348033550111953/2⁵⁸` | `8932309713442001/2⁵⁸` | `62081/2⁴¹` | 31, 25, 0 |
| S, seen inputs, fresh reception | `20912977743918265/2⁵⁹` | `25620375971378361/2⁵⁹` | `20912950678032629/2⁵⁹` | `25620396543086837/2⁵⁹` | `−181723/2⁴¹` | 21, 34, 1 |
| S, held transfer | `24696082101762877/2⁵⁹` | `17864628363393853/2⁵⁹` | `24696025842177833/2⁵⁹` | `17864637721925417/2⁵⁹` | `−1001253/2⁴³` | 22, 34, 0 |

The held rows are `3752-4944-0046` ("I'VE GIVEN MY ORDERS SIR") and `6313-66129-0032` ("WHY DON'T YOU MOVE THE PONY").

| Read | column 1, `Φ_11 − Φ_21` | column 2, `Φ_22 − Φ_12` | columns | `b` | `Δ/2` |
|---|---|---|---|---|---|
| C seen | `+5351593305/2⁵⁹` | `−9094878553/2⁵⁹` | `[false, true]` | `7223235929/2⁵⁹` | `28559/2⁴³` |
| C held | `+36547127/2⁵⁹` | `−16310708791/2⁵⁹` | `[false, true]` | `8173627959/2⁵⁹` | `62081/2⁴²` |
| S seen | `+6766471409/2⁵⁷` | `+5142927119/2⁵⁷` | `[false, false]` | `811772145/2⁵⁷` | `−181723/2⁴²` |
| S held | `+14064896261/2⁵⁷` | `+2339632891/2⁵⁷` | `[false, false]` | `5862631685/2⁵⁷` | `−1001253/2⁴⁴` |

The rows are diagnostic, with `Φ_11 − Φ_12` and `Φ_22 − Φ_21`:
- C seen: `−71829920765/2⁴³` and `71829863647/2⁴³`;
- C held: `104239370715/2⁴³` and `−104239619039/2⁴³`;
- S seen: `−35914598293/2⁴²` and `35914961739/2⁴²`;
- S held: `3257490987/2³⁸` and `−104238710331/2⁴³`.

### The new diagnostics separate `b`, which S5 could not

The log prints, as exact series, `‖p_i‖²`, every `p_iᵀ y_j` and `‖y_j‖²` for every read. From them:
- `Δ = (p_1 − p_2)ᵀ(y_1 − y_2)` holds exactly in all four reads.
- `b = N + M` holds exactly, with the prediction-norm term `N = ½(‖p_1‖² − ‖p_2‖²)` and the target-midpoint term
  `M = −(p_1 − p_2)ᵀ(y_1 + y_2)/2`.

| Read | `N` | `M` | `p_1ᵀ(y_1 − y_2)` | `p_2ᵀ(y_1 − y_2)` |
|---|---|---|---|---|
| C seen | `972121/2⁵⁹` | `110203/2⁴³` | `−2958339/2⁴³` | `−3015457/2⁴³` |
| C held | `1026615/2⁵⁹` | `3897/2³⁸` | `−1446363/2⁴³` | `−1694687/2⁴³` |
| S seen | `469233/2⁵⁷` | `24759/2⁴²` | `−1841259/2⁴²` | `−1477813/2⁴²` |
| S held | `395525/2⁵⁷` | `715605/2⁴⁴` | `−55851/2³⁸` | `−785979/2⁴³` |

In every read, the common preference `b` is positive, so audio 2 is preferred on average, and `M` carries it: `M > 2¹⁰·N` in
every read (the least is S seen, `⌊M/N⌋ = 1728`). In C's reads `b` exceeds `Δ/2`, which is why column 1 fails while `Δ > 0`. This is a
reading of the operands, not a centring, threshold or rescue.

## Decoded faces (separate from the carrier comparison)

The label chart is `A–Z → 0–25`, the apostrophe `→ 26` and the space `→ 27`. The leaders are the tied top classes of
the received prediction at its grain. In every one of the 16 arms the release **held** and **nothing was emitted**.

| Read | audio 1 (both transcripts) | audio 2 (both transcripts) |
|---|---|---|
| C seen | 16 leaders `[0, 1, 5, 6, 8, 11, 15, 16, 18, 19, 20, 21, 22, 23, 24, 27]` = `A B F G I L P Q S T U V W X Y ␣` | 13 leaders `[0, 1, 5, 6, 8, 11, 15, 16, 19, 20, 21, 24, 27]` = `A B F G I L P Q T U V Y ␣` |
| C held | 15 leaders `[0, 1, 5, 6, 8, 11, 15, 16, 19, 20, 21, 22, 23, 24, 27]` = `A B F G I L P Q T U V W X Y ␣` | 12 leaders `[0, 1, 5, 6, 8, 11, 15, 16, 19, 20, 24, 27]` = `A B F G I L P Q T U Y ␣` |
| S seen | 12 leaders `[0, 1, 5, 6, 8, 11, 15, 16, 19, 20, 24, 27]` = `A B F G I L P Q T U Y ␣` | 13 leaders `[0, 1, 5, 6, 8, 11, 15, 16, 19, 20, 21, 24, 27]` = `A B F G I L P Q T U V Y ␣` |
| S held | 12 leaders `[0, 1, 5, 6, 8, 11, 15, 16, 19, 20, 24, 27]` = `A B F G I L P Q T U Y ␣` | 16 leaders `[0, 1, 5, 6, 8, 11, 15, 16, 18, 19, 20, 21, 22, 23, 24, 27]` = `A B F G I L P Q S T U V W X Y ␣` |

Each arm's face depends only on its audio. Within a read, the two transcript arms of the same audio carry the same
leaders, because the transcript is the target and not the prediction. The arm passages took 51489121–58309986 ns. No
decoded text exists: there is no released sentence.

## The acceptance and what it reads

- **Fixed acceptance on the fresh reception of the seen inputs:** `Δ(W_C) = 28559/2⁴² > 0 > Δ(W_S) = −181723/2⁴¹`.
  **TRUE.**
- **Held transfer, comparative only:** `Δ_held(W_C) = 62081/2⁴¹` and `Δ_held(W_S) = −1001253/2⁴³`. The difference is
  `1249577/2⁴³ > 0`, so the reading is TRUE. The signs are C positive and S negative.
- **Matched columns** (S5's strict form) are **not attained by either contact on either pair.** C favours its own
  audio for transcript 2 only, on both the seen and the held pair. S favours it for neither.

What this establishes, on this population only: the receiver's fresh reception of the two seen inputs is causally
sensitive to the deposit assignment. The contact deposited with the correct assignment gives a positive swap
interaction. The contact deposited from the same transcript continuation, with the assignment swapped, gives a negative
one.

What it does not establish:
- fit to the original deposited reads (the re-ingressed reads `y′` are not the deposited `y`);
- held discrimination or generalization;
- matched-audio preference in both columns;
- decoded text.

No population was reselected, no training was added, no threshold was swept and no limit was raised. S5's failure
stands unchanged.

## Telemetry against the projection (S6; logged, nothing stopped)

| Unit | Bound (ns) | Measured (ns) |
|---|---|---|
| acquisition passage (field, founding, opening and cells 7–63; 60 lines) | 7243785427 | 7223830669 |
| acoustic setup, 4 utterances | 92954152 each | largest 22252643, total 81667971 |
| acoustic blocks, 30 | 8486633472 each | largest 7314832831, total 196157386122 |
| training passage, both steps | 746906154 + 1314424886 = 2061331040 | 2034266026 |
| 2×2 staging, 4 | 3637966 each | largest 2090338, total 7435939 |
| 2×2 arms, 16 | 95494673 each | largest 58309986, total 884969337 |
| remainder (native total less the units above) | 60803943 | 49665650 |

No unit passed its bound. One deviation from the prior measurements: the largest block, 7314832831 ns (held
`3752-4944-0046`, block 16384), exceeds the largest previously measured block, 7294508192, by 20324639 ns, and stays
under the per-block bound.

## Enclosure evidence (`enclosure/s7read.enclosure.json`, `enclosure/s7read.admission.json`)

- **Controller:** it ran as `holonics-opus-ctrl-s7read-…service` inside `holonics-dev-opus.slice`, with its own
  `memory.max = 268435456`. It admitted itself first: its parent is the slice, with `memory.max = 8589934592` and
  `memory.swap.max = 0`.
- **Job:** `holonics-opus-s7read-9e7e82c5.service`, in the same slice. Before the native command, in its own process
  (pid 1234843), it read:
  - its cgroup, which is the slice's path plus this unit (`job_inside_its_unit: true`);
  - `memory.max = 1073741824` and `memory.swap.max = 0`;
  - the parent's `memory.max = 8589934592` and `memory.swap.max = 0`.

  The result was `admitted: true`. The command then ran under `timeout -k 2 266`.
- **Terminal readback:**
  - The unit read `Result=success`, `ExecMainStatus=0`, `MemoryPeak=175423488`, `MemoryMax=1073741824` and
    `MemorySwapMax=0`.
  - The slice read `MemoryMax=8589934592`, `MemorySwapMax=0` and `MemoryPeak=4610129920`. That peak is the slice's
    lifetime peak, which includes the earlier enclosed builds and any cache charged to the slice. It is an upper
    reading of the aggregate, not this run's own use.
  - The slice's hierarchical `memory.events` read zero for `low`, `high`, `max`, `oom`, `oom_kill`, `oom_group_kill`
    and `sock_throttled`. The aggregate cap was never reached in the slice's life.
  - The stderr of the job was empty.
- **Quiescence:** after `stop`, the unit read `ActiveState=inactive` with no control group (`quiescent_after_stop:
  true`). It was then reset.
