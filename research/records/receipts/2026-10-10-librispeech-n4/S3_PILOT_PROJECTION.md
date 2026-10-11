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

## The third read, the full-state endpoint units (Codex 3409c35c), and the fixed projection

The read: acquisition of 64 labels; the training cost-only prefix pair (`19-198-0000`, the first 4096 samples) with the
whole "NORTHANGER ABBEY" (16 labels); then the held cost-only prefix pair (`84-121123-0000`, its first 8192 bytes, sha256
`9f1dcbc35c350d6027f98be0f5c8b43b42ca52b7604459c0c42be3aa88913d47`) with the whole "GO DO YOU HEAR" (14 labels),
`deposit = false`. The second receipt therefore runs with `W` learned from one deposit and an 80-label transcript state.
The pairs file `pairs-unit2.tsv` has sha256 `f5d106e7986d1c241fd4e3f5777eb1491925b57a4a65e56eb779297505237813`. One job, a
1 GiB scope: exit 0, 19674736780 ns wall against the 180 s deadline, peak RSS 168956 KiB.

| Unit (ns) | Training pair | Held pair |
|---|---|---|
| acoustic setup | 11619269 | 10703854 |
| acoustic, 4096 samples | 6890197334 | 5107045802 |
| stage | 1004020 | 1042793 |
| ingress of the whole transcript | 215664 (16 labels) | 1984777 (14 labels) |
| refine | 11052287 | 11507079 |
| receive | 355665201 | 38960691 |
| receipt | `Φ = 29654645/536870912`; 28 leaders tied, so Hold, none emitted; deposit accepted (moved), absorbed 1 | `Φ = 14512403/268435456`; 28 leaders tied, so Hold, none emitted; held, no deposit |

**The fixed projection: the maximum over all three reads for each unit.**

| Unit | Count | Bound (ns) | Product (ns) |
|---|---|---|---|
| setup and acquisition, measured whole | 1 | 7243785427 | 7243785427 |
| acoustic setup per pair (the 4096-sample maximum × 9) | 2 | 104573421 | 209146842 |
| acoustic blocks (8 + 9) | 17 | 8486633472 | 144272769024 |
| stage | 2 | 1042793 | 2085586 |
| ingress, the whole transcript (the per-pair maximum) | 2 | 1984777 | 3969554 |
| refine | 2 | 11507079 | 23014158 |
| receive | 2 | 359793819 | 719587638 |
| per-pair output and assertions | 2 | 121417 | 242834 |
| **total** | | | **152474601063** |

The deadline stays 153 s and the scope 1 GiB (1073741824 bytes), against a measured peak of 168956 KiB plus two whole
waves. The early stops are unchanged. Nothing changes after launch.
