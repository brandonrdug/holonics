#!/usr/bin/env python3
"""Byte-range reads of published safetensors: only the named tensors, the config and the tokenizer; no model code is
fetched or run. Record of December 6 (tensors as data).

Run: python3 fetch.py OUTDIR smol   (SmolLM2-135M: embedding and every layer's query and key maps, about 75 MB)
     python3 fetch.py OUTDIR qwen   (Qwen2.5-0.5B: embedding only, about 272 MB)"""
import json, os, struct, subprocess, sys

MODELS = {
    "smol": ("HuggingFaceTB/SmolLM2-135M",
             ["model.embed_tokens.weight"]
             + [f"model.layers.{l}.self_attn.{p}_proj.weight" for l in range(30) for p in ("q", "k")]),
    "qwen": ("Qwen/Qwen2.5-0.5B", ["model.embed_tokens.weight"]),
}

def curl(url, out, rng=None):
    args = ["curl", "-sfL", url, "-o", out]
    if rng: args[2:2] = ["-r", f"{rng[0]}-{rng[1]}"]
    subprocess.run(args, check=True)

def main(out, which):
    repo, want = MODELS[which]
    base = f"https://huggingface.co/{repo}/resolve/main/"
    os.makedirs(out, exist_ok=True)
    for f in ("config.json", "tokenizer.json"):
        curl(base + f, os.path.join(out, f))
    st = base + "model.safetensors"
    curl(st, os.path.join(out, "hdrlen.bin"), (0, 7))
    n = struct.unpack("<Q", open(os.path.join(out, "hdrlen.bin"), "rb").read())[0]
    curl(st, os.path.join(out, "header.json"), (8, 8 + n - 1))
    h = json.load(open(os.path.join(out, "header.json")))
    for name in want:
        assert h[name]["dtype"] == "BF16", (name, h[name]["dtype"])
        a, b = h[name]["data_offsets"]
        curl(st, os.path.join(out, name.replace("model.", "").replace(".weight", "") + ".bin"), (8 + n + a, 8 + n + b - 1))
    print("ok", which, len(want), "tensors")

if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
