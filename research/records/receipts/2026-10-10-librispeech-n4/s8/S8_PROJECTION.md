# S8, the whole-command deadline fixed before launch (S6; the LibriSpeech record §17, R4 and S8)

- **Source:** the pin 413a8a461 (R4: the endpoint news face). Its gate and targeted tests pass
  (`../r4/R4_DEVELOPER_CHECKS.md`).
- **Command:** `bank_kernel assign-news s7-training.tsv s7-held.tsv train-transcripts.txt 64`, ring 12, one job, on
  S7's inputs exactly (`../s7/S7_INPUTS.md`). The population is unchanged and nothing is reselected.
- **Fixed acceptance** (record §17, S8, before source):
  - A0: the raw contacts reproduce S7's lines, compared externally with timings stripped;
  - A1: `Δ_news(W_C) > 0 > Δ_news(W_S)` on the fresh reception of the seen inputs;
  - A2: `C_news`'s seen-input columns are both true;
  - held: comparative only;
  - D1–D3: readings, with no predicted values.

## The workload, bounded per unit from S7's fixed projection (component times are telemetry under S6)

| Unit | Count | Bound (ns) | Product (ns) |
|---|---|---|---|
| acquisition passage (S7 bound) | 1 | 7243785427 | 7243785427 |
| acoustic setup per utterance | 4 | 92954152 | 371816608 |
| acoustic blocks (7 + 7 + 8 + 8); every measured block, S7's largest 7314832831 included, is under the bound | 30 | 8486633472 | 254599004160 |
| the two training steps with four receipts each: twice S7's step bounds (746906154 + 1314424886) | 1 | 4122662080 | 4122662080 |
| 2×2 reads (4 raw, 4 news), each S7's bound (staging plus four arms) | 8 | 385616658 | 3084933264 |
| executed free refines: 2 per training step, 2 per news 2×2 read and 1 for D2 | 13 | 95494673 | 1241430749 |
| remainder: S7's, doubled for the D1 and D2 series | 1 | 121607886 | 121607886 |
| **total** | | | **270785240174** |

A free refine (a resident copy, one refine and the terminal read) is a subset of an S7 arm passage, which is a fork
copy, a feed, a refine and a receipt. So the S7 arm bound, 95494673 ns, bounds it (agent-inferred, by inclusion; not
measured separately).

The fixed limits:
- **Whole-command deadline: 271 s, hard and fixed.** It is not raised after launch.
- **Memory: a job cap of 1073741824 bytes inside `holonics-dev-opus.slice` at `2³³` with swap 0, also hard.** S7's
  measured job peak was 175423488 bytes. S8 adds two contacts and transient resident copies.
- The enclosure admits the job before native work.
- Component times are telemetry: they are logged and stop nothing.

The release build comes first, enclosed with a 120 s deadline. Its provenance (corrected on Codex c4a4e6ab):
- The largest comparable release build measured is the independent S7 validation's, 97020945793 ns with one Cargo job.
- 116022238203 ns is that validation's fixed whole build deadline, not a measurement.
- The 120 s budget is a fixed budget at the next ten-second boundary, above both the measured wall and that fixed
  deadline (whose ceiling to whole seconds is 117 s).

The binary hash is recorded with the read. The 13 free refines' inclusion bound is an agent-inferred forecast, telemetry
under S6, not a runtime theorem.
