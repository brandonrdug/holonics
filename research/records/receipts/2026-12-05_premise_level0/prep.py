# Builds the diet and the held-out text for the premise read from the public repository's own three registers.
import hashlib, os, sys
root = sys.argv[1]; out = sys.argv[2]
DIET = 2 * 1024 * 1024; HELD = 64 * 1024; CAP = 64 * 1024
def files(dirs, ext, maxdepth=None):
    r = []
    for d in dirs:
        base = os.path.join(root, d)
        for dp, dn, fn in os.walk(base):
            depth = dp[len(base):].count(os.sep)
            if maxdepth is not None and depth >= maxdepth:
                dn[:] = []
            for f in fn:
                if f.endswith(ext):
                    r.append(os.path.join(dp, f))
    r.sort(key=lambda p: hashlib.sha1(os.path.relpath(p, root).encode()).hexdigest())
    return r
regs = {
    "prose": files(["research/records", "docs"], ".md", maxdepth=1),
    "lean": files(["lean"], ".lean"),
    "rust": files(["crates"], ".rs"),
}
for name, fl in regs.items():
    diet = bytearray(); held = bytearray(); used_d = 0; used_h = 0
    for p in fl:
        b = open(p, "rb").read()[:CAP]
        if len(b) < 512: continue
        if len(diet) < DIET:
            diet += b + b"\n\n"; used_d += 1
        elif len(held) < HELD:
            held += b[:16384] + b"\n\n"; used_h += 1
        else:
            break
    open(os.path.join(out, f"diet_{name}.bin"), "wb").write(bytes(diet[:DIET]))
    open(os.path.join(out, f"held_{name}.bin"), "wb").write(bytes(held[:HELD]))
    print(name, "files in register", len(fl), "diet files", used_d, len(diet[:DIET]), "held files", used_h, len(held[:HELD]))
