# S8, the endpoint news face beside S7's raw law: A0, A1 and A2 all PASS

- **Authorization:** Brandon approved the two S8 jobs directly at 14:30 UTC, by a structured question in the Claude
  session; Codex relayed and confirmed it (729d2b1a, cbbe7e61). This is the first developer S8 run, not an independent
  replication.
- **Source:** the accepted pin 52296acf9 (Codex fc9326f7), with a clean tree. The release binary `bank_kernel` has
  sha256 `5845fd9f549eee6ed90f7e28a7aa4b97148a23dc7810eb823efbd874e5e8e90a`.
  - The build was enclosed: one Cargo job, cap 6442450944 bytes. It exited 0 at 84599444298 ns against its 120 s
    deadline, with a peak of 2002014208 bytes.
- **Command:** `bank_kernel assign-news s7-training.tsv s7-held.tsv train-transcripts.txt 64 12`, with
  `RAYON_NUM_THREADS=1`, on S7's inputs exactly. The hashes were re-read before launch.
- **Contract:** S6 with the fixed projection (`S8_PROJECTION.md`): a 271 s whole-command deadline and a job cap of
  1073741824 bytes inside `holonics-dev-opus.slice` at `2³³` with swap 0.
- **Measured:** exit 0 (`Result=success`).
  - Wall time was 136234661195 ns; measured over projected is `136234661195/270785240174`.
  - The job's peak was `MemoryPeak = 175042560` bytes. The slice's memory.events read zero.
  - The job was admitted before native work and quiescent after stop.
- **The log:** `s8read.log`, beside this file, sha256 `1a3b9d6b57d202f9a4a6d778eb8ee2ab3d15fa55a0f6f52b404c3ebd57e2c5c8`. It
  holds every coordinate series and no private path.

## The fixed acceptance

- **A0, the raw contacts reproduce S7: TRUE.** Compared externally with timings stripped, every one of the raw arms'
  lines equals S7's (`../s7/s7read.log`):
  - the 4 deposit receipts and the 2 objective lines;
  - the 16 arm lines, Φ and decoded faces included;
  - the four 2×2 blocks, 36 lines with every series.
- **A1: TRUE.** On the fresh reception of the seen inputs:
  `Δ_news(W_C) = 437605/2⁴³ > 0 > Δ_news(W_S) = −775327/2⁴³`.
- **A2: TRUE.** `C_news`'s seen-input columns are `[true, true]`. Both training transcripts are predicted better from
  their own audio by the contact deposited with the correct assignment, which neither S5 nor S7 attained.
- **Held, comparative only:**
  - `C_news`: `Δ = 1344307/2⁴³`, columns `[true, true]`;
  - `S_news`: `Δ = −1258073/2⁴³`, columns `[false, true]`.

  One held pair, not a gate and not generalization.

## Training (one continuation, four contacts)

- **Raw deposits:** all four as in S7 (`Φ = 11930355/2²⁹` twice; `22613015451741473/2⁵⁹` for C and
  `22613015237904595/2⁵⁹` for S), each accepted and moved, absorbed 2.
- **News deposits:**
  - step 1 gives `Φ = 15411725/2²⁸` for both arms (the zero contact reads `½‖v‖²`);
  - step 2 gives `36165804786763631/2⁵⁹` for C and `36165804050922385/2⁵⁹` for S;
  - each was accepted and moved, absorbed 2. The two news arms read one news value per step (asserted).
- **The news per training step:**

  | Step | `‖v‖²` | free read `‖y°‖²` | aeon closed | lift advance `λ_a − λ_s` per ring |
  |---|---|---|---|---|
  | 1 | `15411725/2²⁷` | `13899437/2²⁸` | no | `[1, 10]` |
  | 2 | `33681635/2²⁸` | `11930355/2²⁸` | yes, admitted on the released opening | `[2, 26]` |

  Step 2's free read has the same norm as step 1's raw read of transcript 1, `11930355/2²⁸`; that is an equality of
  norms only.
- **Objectives**, on each contact's own retained statistics:

  | Contact | cumulative | absorbed |
  |---|---|---|
  | `C_news` | `−561675217021/2⁵⁹` | `−1122743068797/2⁵⁹` |
  | `S_news` | `−570464396769/2⁵⁹` | `−1141279811041/2⁵⁹` |

  The raw contacts' objectives equal S7's.

## The news 2×2 reads (`Φ_ij = ½‖W f_i − v_j‖²`, `G = I`; every series in the log)

**Label note** (Codex 9c0f4de6). In the news blocks of the log, the series printed as `|p_i|²`, `p_i·y_j` and `|y_j|²`
denote the correction `a_i = W f_i` (the stage's prediction) and the news `v_j`, not the decoded read `p = y° + a` and
the raw read. The raw blocks' labels keep their S7 meaning.

| Read | `Φ_11` | `Φ_12` | `Φ_21` | `Φ_22` | `Δ` | `b` | columns |
|---|---|---|---|---|---|---|---|
| C news, seen | `6554435700750935/2⁵⁶` | `5215416989514327/2⁵⁶` | `52435511834084555/2⁵⁹` | `41723333465310411/2⁵⁹` | `437605/2⁴³` | `−11888636435/2⁵⁹` | `[true, true]` |
| C news, held | `61342779164643653/2⁵⁹` | `37564624831435077/2⁵⁹` | `15335702632617905/2⁵⁷` | `9391142024189873/2⁵⁷` | `1344307/2⁴³` | `12684423809/2⁵⁹` | `[true, true]` |
| S news, seen | `52435663641019437/2⁵⁹` | `41723439927624749/2⁵⁹` | `26217750106229497/2⁵⁸` | `20861663655447289/2⁵⁸` | `−775327/2⁴³` | `138022645307/2⁵⁹` | `[false, true]` |
| S news, held | `61342852848285217/2⁵⁹` | `37564653890893345/2⁵⁹` | `61342609571416341/2⁵⁹` | `37564493063096597/2⁵⁹` | `−1258073/2⁴³` | `50513083203/2⁵⁷` | `[false, true]` |

**Amplitude.** In all eight news corrections, `‖a_i‖² < ‖y°‖²/2³⁰` and `‖a_i‖² < min_j ‖v_j‖²/2³⁰` (the least ratio
`⌊‖y°‖²/‖a_i‖²⌋` is 2986998984). The favourable ordering is therefore no faithful amplitude fit of the news.

The consequence for Φ (exact, Codex 7c52dbdf):
- From `‖a‖² < 2⁻³⁰‖v‖²`, Cauchy–Schwarz gives `|aᵀv| < 2⁻¹⁵‖v‖²`.
- So `Φ(a, v) > (1 − 2⁻¹⁴) Φ(0, v)`: every cell improves on the zero correction by less than one part in `2¹⁴` of
  zero's quadratic error.
- Relative columns can therefore pass with no amplitude fit. The decoded space margins, the signed contributions of
  `R_T y°` and `R_T a`, remain unmeasured.

In `C_news`'s reads, `|b|` is below `Δ/2` (seen: `|b| = 11888636435/2⁵⁹`, `Δ/2 = 437605/2⁴⁴`), so both columns hold. The
four free reads of the post-training base are one value, `‖y°‖² = 5265001/2²⁶` (asserted equal to the base's
diagnostic free read).

## Readings (no gate)

- **D1, the news's base dependence** (a reading, with no predicted value). It is large:
  - transcript 1: `‖v(dep) − v′(fresh)‖² = 75814783/2²⁸`, against `‖v(dep)‖² = 30823450/2²⁸`;
  - transcript 2: `106924287/2²⁸`, against `33681635/2²⁸`.

  The news of the same transcript differs between the deposit base and the post-training base by more than its own
  norm. It is not base-independent, as the review predicted it need not be (normalized moments, lift-read contacts).
  The series are in the log.
- **D2, on the raw contacts** (one `W`; `M_raw = M_news + M_free` and `Δ^W` unchanged, both asserted):

  | Read | `M_raw` | `M_news` | `M_free` | `Δ^W` |
  |---|---|---|---|---|
  | C seen | `110203/2⁴³` | `−42035/2⁴²` | `194273/2⁴³` | `28559/2⁴²` |
  | C held | `3897/2³⁸` | `207115/2⁴²` | `−144763/2⁴²` | `62081/2⁴¹` |
  | S seen | `24759/2⁴²` | `2186609/2⁴³` | `−2137091/2⁴³` | `−181723/2⁴¹` |
  | S held | `715605/2⁴⁴` | `6285831/2⁴⁴` | `−2785113/2⁴³` | `−1001253/2⁴³` |

  - On S7's correct raw contact, seen read, the free part carries the positive midpoint pull, and the news part is
    negative. Read on the news, that same `W` gives `b_news = −5508639399/2⁵⁹` and columns `[true, false]`: subtraction
    alone fails.
  - `C_news`'s columns hold through its own deposition of the news, a different `W`, not through the algebra.
- **D3, decoded faces:**
  - Every one of the 16 news arms reads leaders `[27]` (the space), Released, emitted 27.
  - The free read `y°`'s own face is also `[27]` in all four news blocks.
  - So on these tested inputs the released class is unchanged from the free continuation's own class. That is not a
    general claim of audio-independence, nor `R_T W f = 0`.
  - The traces carry no signed decoder-side margins (`(R_T y°)₂₇ − (R_T y°)_c` and `(R_T a)₂₇ − (R_T a)_c`). They
    therefore do not locate whether the correction's decoder effect lies in `ker R_T`, below the grain, or under an
    unchanged winning class.
  - It is no decoded transcript and no evidence of recognition.
  - The raw arms' faces equal S7's (all Hold, nothing emitted).

## What this establishes, and what it does not

**Established**, on this population and under the accepted scope:
- With the endpoint contact deposited on the transcript's news against its participant's executed free read, the
  contact deposited with the correct audio-to-transcript assignment prefers matched audio in both columns on the fresh
  reception of the seen inputs.
- The swapped contact does not, and the assignment-sign gate holds.

**Not established:**
- generalization (the held pair is one comparative reading, though its `C_news` columns also hold);
- base-independence of the news (D1 shows the opposite);
- a faithful amplitude fit (`‖a‖²` is below `2⁻³⁰` of every target's);
- the free part as the sole cause of S7's failure (D2 locates a positive free midpoint term on S7's contact, and the
  success comes from the news deposition);
- recognition, decoded text or any listening output (D3: every release is the free read's own space class).

No population was reselected, no training was added, no threshold was swept and no limit was raised. S5's failure and
S7's results stand.

## The located input insufficiency (D1; the next loop's subject)

The same immutable acoustic carrier `f` met two target continuations: `v_dep ≠ v_fresh` for each transcript. Any one
frozen map returns one `a = W f` for both, and its errors obey
`‖a − v_dep‖² + ‖a − v_fresh‖² ≥ ½ ‖v_dep − v_fresh‖²` (Codex 9c0f4de6). Here the right side is `75814783/2²⁹` and
`106924287/2²⁹`.

A receiving relation that claims faithful arrivals across both bases must therefore carry the target participant's
current and opening in its producing operands. That is a law and input issue, not a request to retune, add training
or replay.

## Telemetry against the projection (S6; logged, nothing stopped)

| Unit | Bound (ns) | Measured (ns) |
|---|---|---|
| acquisition passage (60 lines) | 7243785427 | **8289302673**, over by 1045517246 |
| acoustic blocks, 30 | 8486633472 each | largest 4620798571, total 121821635173 |
| training passage, four contacts | 4122662080 | 4060791901 |
| 2×2 staging, raw reads | 3637966 each | at most 1808818 |
| 2×2 staging, news reads (each with two free refines) | not separately bounded | 27681700–29026479 |
| 2×2 arms, 32 | 95494673 each | largest 57812287, total 1756170755 |

- The acquisition passage ran over its unit bound by 1045517246 ns. Under S6 that is telemetry, logged and not a
  stop.
- The acoustic blocks ran well under S7's measured times (S7's largest was 7314832831 ns). The run's other load
  differed; this is not attributed further.
- The free refines were not timed alone. Each news staging (two stage free reads) took at most 29026479 ns, within the
  forecast's inclusion bound.
