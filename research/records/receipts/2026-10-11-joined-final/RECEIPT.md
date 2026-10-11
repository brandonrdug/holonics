# The joined library at one pin: final evidence (October 11)

**Pin:** integration branch `claude/library-architecture-20261011` at `2a427d8195f683078c325f19e95727d318ce2869`, with a clean tree (`dirty` empty at launch). `manifest.txt` gives the pin's tree hash, which fixes every compiled input. It also enumerates the blobs under `crates/holonics/src`, `crates/holonics-cuda/src` and `crates/holonics/tests`. It does not list `crates/holonics-cuda/build.rs`, `crates/holonics-cuda/tests/located_ingest.rs`, the holonics examples or the Cargo files: those are fixed by the tree hash, not enumerated.

It joins:
- G14, at its seal `e834dc8f2` with evidence `e939a4a03`;
- the grain refinement (`9912893ab`) and F9: the Rust half at `e89390088`, the Lean half natively accepted;
- the cross-medium passage `487c66bab` and its joins 1–3 (`14890da9a`, `5605531bc`, `8155846b1`);
- the CUDA prior admission (`a311b09ab`, `c21fd2865`);
- the HNN's adoption of the common issuance (`19c273148`).

## Runs (22:08:11 → 22:49:22 UTC)

The integration lane ran in one systemd scope capped at 8 GiB: at most 4 host test threads, plus 1 GPU thread under `.local/gpu.lock`.

| Unit | Projection | Deadline | Wall (ms) | Outcome |
|---|---|---|---|---|
| Gate | ≤ 58,767 | 300 s | 30,203 | exit 0 (`gate.log`) |
| holonics lib suite | ≤ 553,941 | 900 s | 459,415 (peak 4,175,648 KiB) | 1357 passed, 0 failed, 1 ignored (`suite.log`) |
| Test builds | unmeasured | 600 s | 24,863 | exit 0 |
| 8 quick integration binaries, whole, 4 at a time at 1 thread | each ≤ 114,148 | 900 s each | 356 to 92,921 | all exit 0 (`it_*.log`) |
| acoustic_encoding and material_tangent_world, one unit per test, 3 workers | about 100 worker-minutes over 3 | 900 s per unit, 2,400 s pool | pool 1,862,761 | 63 of 63 passed (`long_units.log`, `long_unit_list.txt`) |
| holonics-cuda parity, one unit per test, under the GPU lock | ≤ 899,512 (the CUDA join's per-unit read) | 456 s per unit, 1,200 s pool | pool 739,118 | 45 of 45 passed (`gpu_units.log`, `gpu_unit_list.txt`) |

Measured over projected: the long pool took 1,862,761 ms against its 2,400 s deadline. Its projection was about 2,000,000 ms; it ran beside the GPU pool, as declared.

## What this evidence covers, and what it does not

**Covers:** the exercised tests pass at this one pin: the gate's guards, the library suite, every integration binary, and the host/card parity of every return (including the prior certificate and the selected successor). It is not acceptance of every library law or publication contract. Those are blocked by the source seams below.

**Does not cover:**
- Library-law joins found by Codex's source review at this pin and assigned to the streaming-variation worker, which land after it:
  - the HNN contact variation now streams in the live tick (`34e807d3`, source accepted), but MaterialTangent's public seams remain open: Word binding, supported laws, and an atomic port step;
  - the acoustic passage's received-source identity is first-jet only; the Weak identity repair is pending;
  - the passage's borrowed-source vertex refusal;
  - receive's call-local trajectories.
- The Word's reverse `pull_back`, which stays the named open span-local tape.
- A whole-suite single-invocation GPU read, which is unmeasured: the parity is graded per test.
