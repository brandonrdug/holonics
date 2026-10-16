# Receipts: the contact factors under the exact coarse law and the common lattice law

Each file holds one run of the GSM8K octet listener, with every per-cell line removed. What is left:
the run's header, each section's and read's summary line, the release's summary and text, and the
measured receipt (`exit`, `wall_ns`, `peak_rss_kib`). The headers state the chart, the sections
and the release octet limit.

All four runs are on the host reference, condition B: `--reception rest` with the measurement
switches `HOLONICS_SCRATCH_STORAGE_SCALE_BITS=6` and `HOLONICS_SCRATCH_HOLD_RECEIVING_PRIOR=1`, two
threads (`RAYON_NUM_THREADS=2`).

| File | Chart | Contact-factor law | Run |
|---|---|---|---|
| `q1.txt` | one place, 16 classes | exact coarse split (October 7) | learn sections 0 and 1 |
| `q2.txt` | one place, 16 classes | common lattice law (`HOLONICS_SCRATCH_FACTOR_FINE_GRID=1`) | learn sections 0 and 1 |
| `p4.txt` | two places, 32 classes | exact coarse split (October 7) | learn 0 to 3, read unseen 4 and 5, one release |
| `p5.txt` | two places, 32 classes | common lattice law (`HOLONICS_SCRATCH_FACTOR_FINE_GRID=1`) | learn 0 to 3, read unseen 4 and 5, one release |

The release draws from 32-byte keys read from the kernel's random source before any release, so
no key is formed from anything a release reads. The keys and the framed sections are not kept
here.
