"""Run one full GSM8K learning pass, write full-resident checkpoints, then score isolated releases.

This exterior orchestrator reads only the supplied train split and train-only partition. It never
reads the standard test split. Every evaluation frame has an empty target, and every release is a
separate listener process restored from a full ContinuingState checkpoint. The release key stream
is deliberately restarted from the same declared key file for each independent evaluation.

Example (after building the CUDA listener once):
  python3 -I tools/gsm8k/sustained.py --listener target/release/examples/listener \
    --train-jsonl train.jsonl --partition partition.json --learn-frame frames/learn.hlsn \
    --keys release-keys.bin \
    --out-dir gsm8k-sustained-run
"""
import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
from pathlib import Path

DEFAULT_STEPS = (1, 2, 4, 8, 16, 64, 256, 1024, 6726)
RELEASE_OCTETS = 1228


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def read_rows(path):
    with open(path, "rb") as handle:
        return [json.loads(line) for line in handle if line.strip()]


def one_prompt_frame(question):
    question = question.encode("utf-8") if isinstance(question, str) else question
    # HLSN1: one section, one octet passage, empty target (question only).
    return b"HLSN1\n" + struct.pack(">I", 1) + b"\x00" + struct.pack(">I", len(question)) + question + struct.pack(">I", 0)


def answer(text):
    if "####" not in text:
        return None
    tail = text.rsplit("####", 1)[1].split("\n", 1)[0]
    value = re.sub(r"[\s,]", "", tail)
    return value or None


def parse_release(log):
    summary = re.search(r"^released section=0 cells=(\d+) octets=(\d+) slips=(\d+) stop=(\w+)", log, re.M)
    text_match = re.search(r"^released_text section=0 begin\n(.*?)\nreleased_text section=0 end$", log, re.M | re.S)
    if summary is None or text_match is None:
        raise ValueError("listener output lacks a complete release summary or text block")
    cells, octets, slips, stop = summary.groups()
    return {"cells": int(cells), "reported_octets": int(octets), "slips": int(slips), "stop": stop, "text": text_match.group(1)}


def write_json(path, value):
    path = Path(path)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def run_logged(command, log_path, read_output=True):
    # Stream training output directly to disk; a full 6,726-section run can emit millions of lines.
    with open(log_path, "w", encoding="utf-8") as handle:
        result = subprocess.run(command, stdout=handle, stderr=subprocess.STDOUT, text=True, check=False)
    return result.returncode, Path(log_path).read_text(encoding="utf-8") if read_output else ""


def train_summary(log_path):
    population = completed = None
    stop_reason = None
    with open(log_path, encoding="utf-8") as handle:
        for line in handle:
            if population is None:
                match = re.search(r"\bpopulation=(\d+)", line)
                if match:
                    population = int(match.group(1))
            match = re.search(r"^train_progress completed_sections=(\d+) requested_end=(\d+) total_sections=(\d+) stop_reason=(\w+)", line)
            if match:
                completed, requested, total, stop_reason = match.groups()
    if population is None or completed is None:
        raise ValueError("training log lacks population declaration or actual train_progress summary")
    return {"population": population, "completed_sections": int(completed), "requested_end": int(requested),
            "total_sections": int(total), "stop_reason": stop_reason}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--listener", required=True, help="path to the built CUDA listener executable")
    parser.add_argument("--train-jsonl", required=True, help="official GSM8K train.jsonl only")
    parser.add_argument("--partition", required=True, help="train-only partition JSON")
    parser.add_argument("--learn-frame", required=True, help="full framed learning partition from frame_gsm8k.py")
    parser.add_argument("--keys", required=True, help="declared release key bytes; reused from byte zero per isolated run")
    parser.add_argument("--out-dir", required=True)
    parser.add_argument("--steps", default=",".join(map(str, DEFAULT_STEPS)))
    parser.add_argument("--wall-seconds", type=int, default=3600,
                        help="stop training at the first completed section boundary after this budget")
    parser.add_argument("--trained-source-row", type=int, default=0, help="source row that must belong to the learning partition")
    parser.add_argument("--unseen-development-ordinal", type=int, default=106, help="zero-based row in partition.dev_indices")
    parser.add_argument("--backend", choices=("cuda", "host"), default="cuda", help="only meaningful for the CUDA listener wrapper")
    parser.add_argument("--max-release-octets", type=int, default=RELEASE_OCTETS)
    args = parser.parse_args()
    if args.wall_seconds <= 0:
        raise SystemExit("--wall-seconds must be positive")

    out = Path(args.out_dir)
    checkpoints = out / "checkpoints"
    inputs = out / "inputs"
    logs = out / "logs"
    for directory in (checkpoints, inputs, logs):
        directory.mkdir(parents=True, exist_ok=True)

    rows = read_rows(args.train_jsonl)
    partition = json.loads(Path(args.partition).read_text(encoding="utf-8"))
    train_indices = partition["train_indices"]
    dev_indices = partition["dev_indices"]
    if args.trained_source_row not in train_indices:
        raise SystemExit(f"trained source row {args.trained_source_row} is not in partition.train_indices")
    if not (0 <= args.unseen_development_ordinal < len(dev_indices)):
        raise SystemExit("unseen development ordinal is outside partition.dev_indices")
    if len(rows) <= max(args.trained_source_row, dev_indices[args.unseen_development_ordinal]):
        raise SystemExit("partition refers to a source row absent from the supplied train.jsonl")

    steps = sorted(set(int(x) for x in args.steps.split(",") if x))
    if not steps or steps[0] <= 0 or steps[-1] > len(train_indices):
        raise SystemExit(f"checkpoint steps must be positive and no greater than {len(train_indices)}")
    key_bytes = Path(args.keys).stat().st_size
    if key_bytes < 32:
        raise SystemExit("release key stream must contain at least one declared 32-byte key")

    selected = [
        {"label": "trained", "source_row": args.trained_source_row, "partition_ordinal": train_indices.index(args.trained_source_row)},
        {"label": "unseen", "source_row": dev_indices[args.unseen_development_ordinal], "partition_ordinal": args.unseen_development_ordinal},
    ]
    prompt_paths = {}
    for prompt in selected:
        row = rows[prompt["source_row"]]
        path = inputs / f"{prompt['label']}-row-{prompt['source_row']}.hlsn"
        path.write_bytes(one_prompt_frame(row["question"]))
        prompt["frame"] = str(path)
        prompt["frame_sha256"] = sha256(path)
        prompt["reference_answer"] = answer(row["answer"])
        prompt_paths[prompt["label"]] = str(path)

    base = [args.listener]
    # The CUDA example wrapper accepts --backend. A host example binary does not.
    base += ["--backend", args.backend]
    train_log = logs / "train.log"
    train_cmd = base + [
        "--learn", str(Path(args.learn_frame)),
        "--learn-count", str(len(train_indices)),
        "--checkpoint-dir", str(checkpoints),
        "--checkpoint-every", ",".join(map(str, steps)),
        "--checkpoint-latest", str(checkpoints / "latest.state"),
        "--wall-seconds", str(args.wall_seconds),
    ]
    if not Path(args.learn_frame).is_file():
        raise SystemExit("learn frame not found; generate it with frame_gsm8k.py")

    manifest = {
        "schema": "gsm8k-sustained-v1",
        "claim_scope": "selected question-only releases; no generalization claim",
        "training": {"rows_requested": len(train_indices), "checkpoint_steps": steps, "wall_seconds": args.wall_seconds,
                     "frame": train_cmd[train_cmd.index("--learn") + 1],
                     "continuation_state_persisted": True,
                     "exterior_kt_stream_counts_reset_on_process_resume": True},
        "release": {"target_empty": True, "max_release_octets": args.max_release_octets, "teacher_forced_read_run": False,
                    "keys_restarted_from_byte_zero_for_each_isolated_prompt_and_checkpoint": True,
                    "keys_sha256": sha256(args.keys), "keys_bytes": key_bytes},
        "prompts": selected,
        "inputs": {"train_jsonl_sha256": sha256(args.train_jsonl), "partition_sha256": sha256(args.partition), "learn_frame_sha256": sha256(train_cmd[train_cmd.index("--learn") + 1])},
        "runs": [],
        "outcomes": {"valid_framing": 0, "completion": 0, "extracted_answer": 0, "no_answer": 0, "error": 0, "correct": 0, "wrong": 0},
    }
    rc, _ = run_logged(train_cmd, train_log, read_output=False)
    if rc != 0:
        manifest["training"]["returncode"] = rc
        manifest["training"]["log"] = str(train_log)
        write_json(out / "manifest.json", manifest)
        raise SystemExit(f"training failed with exit {rc}; see {train_log}")
    manifest["training"]["returncode"] = rc
    manifest["training"]["log"] = str(train_log)
    summary = train_summary(train_log)
    manifest["training"].update(summary)
    actual = summary["completed_sections"]
    if actual == 0:
        raise SystemExit(f"training completed no sections; see {train_log}")
    checkpoint_specs = [(step, checkpoints / f"step-{step:06}.state") for step in steps if step <= actual]
    if not checkpoint_specs or checkpoint_specs[-1][0] != actual:
        checkpoint_specs.append((actual, checkpoints / "latest.state"))
    for step, state in checkpoint_specs:
        if not state.is_file():
            raise SystemExit(f"training succeeded but completed checkpoint is missing: {state}")
        manifest.setdefault("checkpoint_files", []).append({"step": step, "path": str(state), "sha256": sha256(state), "bytes": state.stat().st_size})
    write_json(out / "manifest.json", manifest)

    for step, state in checkpoint_specs:
        for prompt in selected:
            run_name = f"step-{step:06}-{prompt['label']}"
            log_path = logs / f"{run_name}.log"
            command = base + [
                "--checkpoint-in", str(state),
                "--release", prompt_paths[prompt["label"]], "--release-count", "1",
                "--keys", args.keys,
                "--population", str(manifest["training"]["population"]),
                "--max-release-octets", str(args.max_release_octets),
            ]
            rc, output = run_logged(command, log_path)
            record = {"step": step, "prompt": prompt["label"], "source_row": prompt["source_row"], "command": command, "returncode": rc, "log": str(log_path)}
            if rc != 0:
                record["error"] = "listener_nonzero_exit"
                manifest["outcomes"]["error"] += 1
            else:
                try:
                    release = parse_release(output)
                    extracted = answer(release["text"])
                    valid = release["stop"] == "end_letter" and release["slips"] == 0
                    record.update({"valid_framing": valid, "completion": release["stop"] == "end_letter",
                                   "stop": release["stop"], "slips": release["slips"],
                                   "extracted_answer": extracted, "released_text": release["text"]})
                    manifest["outcomes"]["valid_framing"] += int(valid)
                    manifest["outcomes"]["completion"] += int(release["stop"] == "end_letter")
                    if extracted is None:
                        manifest["outcomes"]["no_answer"] += 1
                    else:
                        manifest["outcomes"]["extracted_answer"] += 1
                        if extracted == prompt["reference_answer"]:
                            manifest["outcomes"]["correct"] += 1
                        else:
                            manifest["outcomes"]["wrong"] += 1
                except Exception as exc:
                    record["error"] = f"invalid_listener_output: {exc}"
                    manifest["outcomes"]["error"] += 1
            manifest["runs"].append(record)
            write_json(out / "manifest.json", manifest)
    return 0


if __name__ == "__main__":
    sys.exit(main())
