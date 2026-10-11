# S3 unit read (the LibriSpeech record §17, S3): a cost read only

Source: 859bbadc (source review accepted). Inputs, prepared privately:
- `pairs-unit.tsv`, sha256 `c9770aed1a3e09d84f0dc49cfd809086c81de9c2bc6d0bc29ff753975f9ab104`. It holds one training pair: the
  first 4096 samples of `19-198-0000` (unit PCM sha256 `faaeb654efaa951d23f4021d33c4dfcccaf275600732dc49c859f88cd8283231`,
  exactly the first 8192 bytes of the decoded PCM, whose sha256 `b37b12ba…cbab30ca4d` is the record's) with the transcript
  label string "NORTHANGER".
- Acquisition: the first 15 labels of the prepared train-clean-100 transcripts (sha256 `e8f0c60a…481cc8fe`).

This read claims no acceptance, interior alignment or benefit.

## Developer run on 859bbadc (one job unless stated; 7 GiB systemd user scope)

| Stage | Exit | Wall (ns) | Deadline | Peak child RSS (KiB) |
|---|---|---|---|---|
| gate | 0 | 31463660970 | 98 s | 1446500 |
| targeted tests, 103/103 | 0 | 57149367339 | 180 s | 1970404 |
| release build, one job | 124 (killed) | 78028072109 | 78 s | 1970404 |
| release build, four jobs (a changed declared read) | 0 | 31165039039 | 180 s (unmeasured, planned at one to three minutes) | 1054200 |
| unit read | 0 | 8297423888 | 180 s (unmeasured, planned at one to three minutes) | at most 1054200 (the maximum over this process's children, the four-job build included) |

The one-job build's kill is a projection error: it exceeded both earlier measurements, 70738156972 and 77004988673 ns. It
was not retried unchanged, and no deadline was raised.

## Units (ns)

| Unit | Count measured | Measured |
|---|---|---|
| transcript field declared | 1 | 297768 |
| founding: the moment chart materialized and certified on 784 coordinates | 1 | 45083185 |
| opening: mount, admission and the 7-label feed | 1 | 164647370 |
| acquisition cells 7 to 14 | 8 | 43187215, 52793723, 57766924, 60593156, 118216061, 121115671, 128011663, 129491714 |
| acoustic setup | 1 | 11597055 |
| acoustic recording, 4096 samples (one block) | 4096 samples | 6957616309 |
| stage: carrier, contact and the staged prediction | 1 | 837859 |
| ingress: 10 transcript labels | 10 labels | 191338 |
| refine: the terminal read | 1 | 7129049 |
| receive: the endpoint receipt | 1 | 344061525 |

The pair's receipt:
- `Φ = 167871403/536870912`;
- the leaders are all 28 classes, so the release is Hold and nothing is emitted (the contact starts at its initial
  state);
- the deposit was accepted (moved), with absorbed count 1;
- the transcript producer stayed frozen at commit 8.

## What the read does not fix

The acquisition cells grow with the transcript's accumulated state: from 43187215 ns at cell 7 to 129491714 ns at cell 14,
with a step at cell 11. The pilot's 57 cells cannot be bounded from these eight. An acquisition-only read of all 64 labels
is the next declared read, before the pilot's deadline is fixed.

The acoustic block's rate is 6957616309 / 4096 ns per sample, inside the comparable measured baseline of
`[1491725, 2071932]` ns per slot. The pilot uses the larger of the two: 2071932 ns.
