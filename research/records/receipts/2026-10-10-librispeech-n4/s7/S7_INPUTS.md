# S7 inputs: lineage, with the first enclosed job's evidence (the LibriSpeech record §17, S7)

The selection was made from manifest metadata alone, before any read. Speakers 19, 84, 1272, 1183, 3374, 3081 and 8297
are excluded, and the order is ascending (sample count, id). The selection was reproduced independently by the reviewer
and by Codex.

The five consumed books are all distinct:
- acquisition: the first 64 labels, book 45;
- training: books 18362 and 5664;
- held: books 3424 and 6067.

Each FLAC's sha256 matches its manifest. Decoding used `flac -d` to raw signed 16-bit little-endian, and `flac` verifies the
STREAMINFO MD5 on decode (exit 0 for each). Both train-clean-100 PCMs also match the manifest's `decoded_pcm_md5`. Sample
counts equal the manifests'. There was no trimming, padding, normalization or resampling, and alignment is at the
utterance level only, with the interior unresolved.

| id | split, role | speaker | samples | transcript (labels) | decoded PCM sha256 |
|---|---|---|---|---|---|
| `1447-130550-0000` | train-clean-100, training | 1447 | 26320 | "EASY GOING" (10) | `5f3eadc115e08f845d43f09c30c3033a684b4a00876602c3d50e9881caea8882` |
| `1594-135914-0032` | train-clean-100, training | 1594 | 27680 | "WHEN SHE HAD DONE SPEAKING" (26) | `30f6901c989c9cf5720f141853bdedd4125701ccf64500f592a68d20eb409e2a` |
| `3752-4944-0046` | dev-clean, held | 3752 | 29760 | "I'VE GIVEN MY ORDERS SIR" (24) | `6921add5abc0f8dd79e3921d88dcbca8eee8a7bf1917669c98355131a2e18aab` |
| `6313-66129-0032` | dev-clean, held | 6313 | 29760 | "WHY DON'T YOU MOVE THE PONY" (27) | `8f99f03a24bf83ca7e655ce9b1dae04622ecb6cd1a2a6e8ec95e7bce76f3bf8d` |

The private prepared pairs files are recorded by hash only: `s7-training.tsv` `35b8f0a68b6a137d6df869c34e9170930fa044c6e1539616105d7e2a1fa71f11` and
`s7-held.tsv` `319615ea8158941c66b45a2cebfb5c791df005b46c4bad3dfbc73f3e58dd9f89`.

## The enclosure, first used for this decode (S6)

The runner is in `enclosure/` beside this file (`enclose.sh`, `enclosed.py`, `admit.py`). `enclose.sh` set and read back
`holonics-dev-opus.slice` with `MemoryMax=8589934592` and `MemorySwapMax=0` before anything entered it. The controller
ran as a service inside the slice and admitted itself. The job ran as a service in the same slice and admitted itself
**before** native work.

- **Job cgroup, read inside the child before exec:**
  `holonics.slice/holonics-dev.slice/holonics-dev-opus.slice/holonics-opus-s7decode-5f534569.service`
  (under `user@1000.service`).
- **Caps read inside the child:**
  - unit `memory.max` 1073741824, swap 0;
  - slice `memory.max` 8589934592, swap 0.
  - Admitted: True.
- **The controller's cgroup:** `holonics.slice/holonics-dev.slice/holonics-dev-opus.slice/holonics-opus-ctrl-s7decode-1231839.service`, its parent the same slice.
- **Readback:** unit `MemoryPeak` 10756096 bytes; slice `MemoryPeak`
  19529728 bytes; the slice's `memory.events` all 0
  ({"low": "0", "high": "0", "max": "0", "oom": "0", "oom_kill": "0", "oom_group_kill": "0", "sock_throttled": "0"}).
- **Result:** exit 0, wall 183176469 ns, quiescent after stop: True.
- **One correction:** the recorded `job_inside_its_unit` read false here only because a finished oneshot unit reports an
  empty `ControlGroup`. The admission's own cgroup, read inside the child, is the membership evidence. The check now
  compares it with the slice's path joined to the unit's name.
- Outside the slice runs only `enclose.sh`'s `systemd-run --wait` client, which computes nothing.
