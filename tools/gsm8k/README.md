# GSM8K exterior tools

These scripts frame data and score released text outside the HNN. They do not implement an
arithmetic solver or provide answers to the listener during release. Dataset files, release keys,
and raw run artifacts are not included. Refs #73 #148.

1. `python3 -I tools/gsm8k/partition.py TRAIN_JSONL PARTITION_JSON`
   groups normalized questions and deterministically chooses development rows from the training
   split. The partition lists the standard test split's 1,319 row indices by count only; no test
   content is read. Use this helper with the standard GSM8K split.
2. Create an output directory, then run
   `python3 -I tools/gsm8k/frame_gsm8k.py TRAIN_JSONL PARTITION_JSON OUT_DIR`.
   Learning frames include solutions. Development-release frames have empty targets;
   development-read frames include solutions for teacher-forced measurements.
3. Run the host example with `cargo run --release -p holonics --example listener -- ...`, or
   the CUDA example with `cargo run --release -p holonics-cuda --example listener -- ...`.
   See the example's module documentation for options. Teacher-forced `--read` and question-only
   `--release` must use separate processes. Release requires an exterior key stream.
4. `python3 -I tools/gsm8k/score_release.py LISTENER_LOG TRAIN_JSONL PARTITION_JSON [OFFSET]`
   compares final `####` answers. `OFFSET` locates the first row when a release file was sliced.
   A release with no answer marker counts as `no_answer`. Code length is a separate measurement
   and is not answer accuracy.

The listener defaults to a single receiving map and carried reception. `--arrival-context` is an
explicit alternative, not the tested default; current native probes can refuse it with exact
operand overflow. GPU correctness requires measured host/card parity, not compilation alone.

Run the synthetic partition/framing/scoring checks with
`python3 tools/gsm8k/test_tools.py`. They require neither GSM8K files nor a model.

For a sustained pass with full-resident checkpoints and isolated question-only releases, build the
CUDA listener once, then use `python3 -I tools/gsm8k/sustained.py --help`. The runner trains the
complete `partition.train_indices` list (6,726 rows for the standard 7,473-row train split) until
the first completed section boundary at or after its one-hour wall budget. It writes an atomic
rolling `latest.state` at every completed section and durable named checkpoints at 1, 2, 4, 8, 16,
64, 256, 1,024 and the final train count. Only after training stops does it evaluate a fixed prompt
from a seen training row and one held-out development row per available checkpoint. Each prompt
and checkpoint runs in a separate process restored with `mount_continued`, uses an empty-target
frame, and restarts the same declared key bytes from byte zero. The manifest records source-row
identities, hashes, actual training offset, wall-stop reason, reset exterior KT counters, and
release/completion/framing/extracted-answer/no-answer/error counts. This is selected-prompt
behavior, not a generalization claim. Resume a saved state using `--checkpoint-in STATE
--population ORIGINAL_POPULATION --learn FRAME --learn-from N --learn-count 6726`; the frame must
contain the same full training population. `--learn-count` is the global exclusive endpoint and
`--learn-from` is the global starting section index.
