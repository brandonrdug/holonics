# S3 pilot projection, fixed before launch (the LibriSpeech record §17, S3)

Source 859bbadc (source review accepted), `bank_kernel` release binary built from that tree with four jobs. These are
two further development reads, one job each, under a 7 GiB systemd user scope.

| Read | Exit | Wall (ns) | Deadline | Peak RSS (KiB) |
|---|---|---|---|---|
| acquisition only: 64 labels, 57 cells, no pairs | 0 | 7243785427 | 180 s | not separated |
| 64 labels plus the cost-only 4096-sample training prefix pair ("NORTHANGER"), in a fresh wrapper | 0 | 14631346091 | 180 s | 169112 |

The acquisition cells ranged from 42345021 to 227743072 ns, the largest at cell 55, with steps at cells 11, 21 and 50.
The transcript froze at commit 57.

The 64-label state's pair units (ns):
- acoustic setup: 11519371;
- 4096 samples: 7005867338;
- stage: 989102;
- ingress of 10 labels: 174307;
- refine: 10737176;
- receipt: 359793819.
The receipt read `Φ = 703409/33554432`, with all 28 leaders tied, so the release held and nothing was emitted; the
deposit was accepted (moved), with absorbed count 1.

## The pilot's deadline: declared count × largest measured (or derived) time per unit

| Unit | Count | Bound per unit (ns) | Product (ns) |
|---|---|---|---|
| setup and acquisition (field, founding, opening, 57 cells, preparation, output; measured whole) | 1 | 7243785427 | 7243785427 |
| acoustic setup per pair (the 4096-sample setup scaled by 9: the full wave converts at most 9 times the samples) | 2 | 104373495 | 208746990 |
| acoustic blocks of at most 4096 samples (8 + 9; partials bounded by a full block) | 17 | 8486633472 = 4096 × 2071932 (the baseline's upper, above the measured 7005867338) | 144272769024 |
| stage | 2 | 989102 | 1978204 |
| ingress per transcript label (16 + 14) | 30 | 19134 | 574020 |
| terminal refine | 2 | 10737176 | 21474352 |
| endpoint receipt at the 64-label state | 2 | 359793819 | 719587638 |
| per-pair output and assertions (the pair's total minus its units) | 2 | 74321 | 148642 |
| **total** | | | **152469064297** |

- **Deadline:** 153 s, enforced by an outer `timeout`.
- **Early stop:** an acoustic block over 8486633472 ns, or the acquisition over 7243785427 ns, stops the run. It is then
  reported incomplete with its measured rate.
- **Memory:** the measured peak is 169112 KiB. The full run adds two whole rational waves of at most 33440 samples
  (about eight times the 4096-sample prefix's buffer) and 30 more ingested labels, against a 64-label state already
  measured, so the scope is set at 1 GiB (1073741824 bytes).
- No limit is raised after launch.
