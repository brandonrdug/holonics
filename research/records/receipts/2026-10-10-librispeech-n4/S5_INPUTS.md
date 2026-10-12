# S5 inputs: lineage of the balanced 2×2 read (the LibriSpeech record §17, S5)

The selection was made from manifest metadata alone, before any read. Speakers 19 and 84 (S3) and 1272 (seen in an
earlier read) are excluded. The order is ascending (sample count, id).

Each FLAC's sha256 matches its manifest. Decoding used `flac -d` to raw signed 16-bit little-endian, and `flac`
verifies the stream's STREAMINFO MD5 on decode (exit 0 for each). The two train-clean-100 PCMs also match the manifest's
`decoded_pcm_md5`; the dev-clean manifest carries no decoded hash. There was no trimming, padding, normalization or
resampling. Alignment is at the utterance level only, the interior unresolved.

| id | split, role | speaker | samples | transcript (labels) | decoded PCM sha256 |
|---|---|---|---|---|---|
| `1183-124566-0005` | train-clean-100, training | 1183 | 22560 | "TWENTY NINE" (11) | `3d82ada1bf980ea1047f02c683cba2868410f950e5856d61651bee52b0395342` |
| `3374-298026-0040` | train-clean-100, training | 3374 | 24400 | "I REPLIED" (9) | `51046a189c89daf3b025b0d25b126ce00457ddd43a11cf9ab53c101c54e5b92f` |
| `3081-166546-0018` | dev-clean, held | 3081 | 28400 | "WHAT DOES HE WANT" (17) | `501bad2a9c17118a32c393fbe5f7cc341599c86476df26113fc548f96ea82add` |
| `8297-275155-0021` | dev-clean, held | 8297 | 28400 | "HONESTLY" (8) | `7e91605c1aa6b8b88ae55510238b34332d5770d37bfabf8f1af9d75bb8b4307d` |

The prepared pairs files are private, and only their hashes are recorded here: `s5-training.tsv` `e69a4249c89d39f6c4bd4f09ea6ea3d00839c48940ecfd8ce626e08f5469ddef` and `s5-held.tsv` `e8851fd2288a376fc78af9537dbbf58f4270208af841e8014bbe226561778e9e`.
