# S7, the whole-command deadline fixed before launch (S6; the LibriSpeech record §17, S7)

- **Source:** the accepted pin 6b0815a7 (S7 source; later commits are records and receipts only).
- **Gate:** enclosed, exit 0 at 27840117302 ns.
- **Build:** a 4-job release `bank_kernel` build, enclosed.
  - The 32 s attempt was killed at its deadline (exit 124, 32050503893 ns): INCOMPLETE, kept in
    `enclosure/attempts/s7build-32s.enclosure.json`. That deadline was a raw prior maximum, which S6 forbids.
  - The retry was the same workload with a larger deadline, so it is labelled a **projection and protocol
    correction** of the 32 s attempt, not an automatic S6 pass (Codex 14a1b2c4). Its declared rationale was the largest
    comparable measured build (the validator's library-plus-example release build, 89709657505 ns), giving 90 s.
    - It started from the killed attempt's partial build state in the same target, not from a clean build: the cargo
      artifacts the first attempt finished were reused.
    - It exited 0 at 32508829939 ns (`enclosure/attempts/s7build-90s.enclosure.json`), admitted before native work and
      quiescent after.
  - The binary `bank_kernel` (release) has sha256 `27ad79e483604ce313730c36274871baff1348c8d9121e61c90efd5543e0f97a`. It was built from a tree whose `crates/`, `Cargo.toml` and
    `Cargo.lock` are identical to 6b0815a7.
- **The command:**
  `bank_kernel assign s7-training.tsv s7-held.tsv train-transcripts.txt 64`, ring 12. The inputs are in `S7_INPUTS.md`.
  - Training: `1447-130550-0000` (10 labels) and `1594-135914-0032` (26 labels).
  - Held: `3752-4944-0046` (24 labels) and `6313-66129-0032` (27 labels).
  - The common base holds 100 labels; 30 acoustic blocks; two training steps (4 deposit receipts); four 2×2 reads
    (16 evaluation arms).

## The workload, bounded per unit from measurements (component times are telemetry under S6)

| Unit | Count | Bound (ns) | Product (ns) |
|---|---|---|---|
| acquisition passage (measured whole maximum) | 1 | 7243785427 | 7243785427 |
| acoustic setup per utterance (the 4096-sample maximum 11619269 x 8 blocks) | 4 | 92954152 | 371816608 |
| acoustic blocks of at most 4096 samples (7 + 7 + 8 + 8), each at the baseline upper 4096 x 2071932, above every measured block (largest 7294508192) | 30 | 8486633472 | 254599004160 |
| training step 1: 2 stages, 1 ingress, 1 refine, 2 receipts with the initial contacts | 1 | 746906154 | 746906154 |
| training step 2: 2 stages, 1 ingress, 1 refine, 2 receipts after one deposit | 1 | 1314424886 | 1314424886 |
| 2x2 read: staging (bound: the 4-stage staging maximum) plus 4 arms at the arm maximum | 4 | 385616658 | 1542466632 |
| remainder: process start, transcript reads, objectives, series output, assertions (the S5 cost read remainder) | 1 | 60803943 | 60803943 |
| **total** | | | **265879207810** |

The unit bounds come from the measured S3 and S5 reads:
- stage 1060126, ingress 1984777 and refine 11507079 ns;
- receipt 365647023 ns with the initial contact, and 649406389 ns after one deposit;
- 4-stage staging 3637966 ns, and arm 95494673 ns.

The fixed limits:
- **Whole-command deadline: 266 s, hard and fixed.** It is not raised after launch.
- **Memory: a job cap of 1073741824 bytes inside `holonics-dev-opus.slice` at `2³³`, also hard.** The measured S5 peak
  was 170720 KiB; S7 keeps four acoustic residents and two contacts alive at once.
- The enclosure admits the job before native work.
- Component times are telemetry: they are logged and stop nothing.
