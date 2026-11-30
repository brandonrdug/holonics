import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.signal import spectrogram
U = "/mnt/user-data/uploads/holonics/.local/wt/lead/.local/run/wavewrite"
CHART = [(192,-32768,-2337),(193,-2337,-1107),(245,-1107,-524),(246,-524,-214),(247,-214,-68),(248,-68,-11),(249,-11,10),(250,10,63),(251,63,207),(252,207,508),(253,508,1067),(254,1067,2242),(255,2242,32768)]
AMP = {o: (max(lo, -3600) + min(hi, 3600)) // 2 for o, lo, hi in CHART}
def sound(h, n=None):
    out = []
    for o in bytes.fromhex(h[4:]):
        if o not in AMP:
            break
        out.append(AMP[o])
    return np.array(out[:n] if n else out, float)
rows = {k: [l.rstrip("\n").split("\t") for l in open(f"{U}/{k}/forms.written")] for k in ("wc_3200", "wsh_3200")}
cols = [("real speech (held, 13 levels)", lambda r, i: sound(rows["wc_3200"][i][3], 3200)), ("her write: control", lambda r, i: sound(rows["wc_3200"][i][2])), ("her write: second face", lambda r, i: sound(rows["wsh_3200"][i][2]))]
fig, ax = plt.subplots(4, 3, figsize=(15, 13), sharey=True)
for i in range(4):
    label, prompt = rows["wc_3200"][i][0], sound(rows["wc_3200"][i][1])
    sigs = [np.concatenate([prompt, f(None, i)]) for _, f in cols]
    specs = [spectrogram(s, fs=16000, nperseg=512, noverlap=496, nfft=1024, window="hann") for s in sigs]
    top = max(10 * np.log10(S.max() + 1e-9) for _, _, S in specs)
    for j, ((name, _), (f, t, S), s) in enumerate(zip(cols, specs, sigs)):
        a = ax[i, j]
        a.pcolormesh(t * 1000, f, 10 * np.log10(S + 1e-9), vmin=top - 60, vmax=top, cmap="magma", shading="auto")
        a.axvline(1000 / 16, color="cyan", lw=1.5, ls="--")
        a.set_ylim(0, 4000)
        a.set_xlim(0, 4200 / 16)
        if len(s) < 4200:
            a.axvline(len(s) / 16, color="white", lw=1.5)
            a.text(len(s) / 16 + 3, 3700, "leaves sound", color="white", fontsize=9)
        if i == 0:
            a.set_title(name, fontsize=12)
        if j == 0:
            a.set_ylabel(f"voice {label.split(':')[1]}\nHz")
        if i == 3:
            a.set_xlabel("ms (dashed: where the real prompt ends and the continuation starts)")
fig.suptitle("Spectrograms, 0 to 4 kHz, 32 ms window: real prompt then 0.2 s of continuation (W127w's lap mean)", fontsize=13)
fig.tight_layout()
fig.savefig("/tmp/claude-0/spec/spectrograms.png", dpi=80)
