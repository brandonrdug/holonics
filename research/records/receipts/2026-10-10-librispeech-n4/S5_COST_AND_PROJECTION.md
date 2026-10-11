# S5 cost read and the fixed projection of the full read (the LibriSpeech record §17, S5; S4 contract)

**This is a cost read.** It used `bank_kernel swap` on the source-accepted 796ec7fe (binary built with four jobs).
- Its inputs were 4096-sample prefixes of the four selected utterances (the first 8192 bytes of each verified PCM)
  with their whole transcripts: `s5u-training.tsv` sha256 `0cbc48a7b4bee90373e8b09b0fc8827d4b14629e527377bc7ae542dea295e9a7`
  and `s5u-held.tsv` sha256 `5b0866e521ca5baf42880d10dbb8b5ead8419b16c38bbf7c131cb95d71156da4`.
- Acquisition: 64 labels. One job, a 1 GiB scope, outer deadline 180 s.
- Result: exit 0; wall 35743585441 ns; peak RSS 169808 KiB.
- Hard bounds enforced: the acquisition passage and each acoustic block. No early stop fired.

The prefix read's own `Φ` values and interaction were printed and seen. They are not the acceptance, and they change
nothing in the full read: its design, population, acceptance and units were fixed before this read.

| Hard unit (S4) | Measured (ns) |
|---|---|
| acquisition passage | 7184405378 |
| acoustic blocks (4096 samples) | 6936755596, 6525657033, 6924120621, 6665708851 |
| training endpoint passage (with the discard) | 386268213 (initial `W`), 644592067 (after one deposit) |
| held staging passage (both audios, under `W` and `W₀`) | 3562084 |
| arm passages (fork, ingress, refine, two receipts) | 94758403, 90124611, 90221983, 92796838 |
| acoustic setups (diagnostic; within the outer deadline) | 11433633, 11075343, 11330872, 9969972 |
| the remainder (process start, transcript reads, interaction, output, final assertions) | 60803943 |

## The full read's fixed projection and hard bounds (declared before launch)

| Unit | Count | Hard bound (ns) | Product (ns) |
|---|---|---|---|
| acquisition passage | 1 | 7243785427 | 7243785427 |
| acoustic blocks (6 + 6 + 7 + 7 for 22560, 24400, 28400, 28400 samples) | 26 | 8486633472 | 220652470272 |
| acoustic setup per utterance (the 4096-sample maximum × 7; diagnostic) | 4 | 81334883 | 325339532 |
| training endpoint passage | 2 | 644592067 | 1289184134 |
| held staging passage | 1 | 3562084 | 3562084 |
| arm passage | 4 | 94758403 | 379033612 |
| remainder | 1 | 60803943 | 60803943 |
| **total** | | | **229954179004** |

- **Outer deadline:** 230 s.
- **Memory:** a 1 GiB scope, against a measured peak of 169808 KiB plus four whole waves of at most 28400 samples.
- **Hard stops:** the acquisition passage, each acoustic block, each training endpoint passage, the held staging
  passage and each arm passage, each at its bound above. The watcher stops at the first violation.
- **Diagnostic:** the timers inside the passages.
- No limit changes after launch.
