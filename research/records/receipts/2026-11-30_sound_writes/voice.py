"""Frame-by-frame read of the sound writes: pitch, harmonics, hiss, envelope.

Usage: python3 -I voice.py WAVEWRITE_DIR [CONTROL_RUN ARM_RUN ...]

Each run directory holds forms.written (label, prompt, written, held). Reads the real
continuation (held, 13 levels) and each run's write, per voice, in 40 ms frames every 10 ms.
A ruler on the host; it measures, it writes nothing into the machine.
  aperiodicity: YIN's cumulative mean normalized difference at its best lag in 50-400 Hz
                (0 = a cycle repeats perfectly, near 1 = no cycle). voiced = under 0.25.
  f0:           16000 / that lag, on voiced frames.
  flatness:     geometric over arithmetic mean of the power spectrum, 60 Hz-4 kHz
                (near 1 = hiss, near 0 = a few strong lines).
  cpp:          cepstral peak in 2.5-20 ms above the cepstrum's trend, dB (harmonic comb).
  envelope:     mean |dB| between her 16 log-spaced band energies (100 Hz-4 kHz) and the real
                continuation's, frame by frame; beside it the same distance for the prompt's
                own mean spectrum held flat (what holding the prompt's colour would score).
"""
import sys
import numpy as np

CHART = [(192,-32768,-2337),(193,-2337,-1107),(245,-1107,-524),(246,-524,-214),(247,-214,-68),
         (248,-68,-11),(249,-11,10),(250,10,63),(251,63,207),(252,207,508),(253,508,1067),
         (254,1067,2242),(255,2242,32768)]
AMP = {o: (max(lo, -3600) + min(hi, 3600)) // 2 for o, lo, hi in CHART}
FS, W, TAU_LO, TAU_HI, HOP, N = 16000, 320, 40, 320, 160, 512

def sound(h, n=None):
    out = []
    for o in bytes.fromhex(h[4:]):
        if o not in AMP:
            break
        out.append(AMP[o])
    return np.array(out[:n] if n else out, float)

def quantize(x):
    y = np.empty_like(x)
    for i, v in enumerate(x):
        for o, lo, hi in CHART:
            if lo <= v < hi:
                y[i] = AMP[o]; break
        else:
            y[i] = AMP[255]
    return y

def yin(fr):
    d = np.array([np.sum((fr[:W] - fr[t:t + W]) ** 2) for t in range(TAU_HI + 1)])
    c = np.cumsum(d[1:]); dn = np.ones_like(d)
    dn[1:] = d[1:] * np.arange(1, TAU_HI + 1) / np.where(c > 0, c, 1)
    t = TAU_LO + int(np.argmin(dn[TAU_LO:TAU_HI + 1]))
    return dn[t], FS / t

EDGES = np.geomspace(100, 4000, 17)
def spectral(fr):
    x = fr[:N] * np.hanning(N)
    P = np.abs(np.fft.rfft(x, 1024)) ** 2 + 1e-3
    f = np.fft.rfftfreq(1024, 1 / FS)
    m = (f >= 60) & (f <= 4000)
    flat = np.exp(np.mean(np.log(P[m]))) / np.mean(P[m])
    lp = np.log(np.abs(np.fft.rfft(x, 1024)) + 1e-3)
    cep = np.abs(np.fft.irfft(lp)) ; q = np.arange(len(cep))
    sel = (q >= 40) & (q <= 320)
    cdb = 20 * np.log10(cep[sel] + 1e-9)
    trend = np.polyval(np.polyfit(q[sel], cdb, 1), q[sel])
    cpp = float(np.max(cdb - trend))
    bands = np.array([np.sum(P[(f >= a) & (f < b)]) for a, b in zip(EDGES[:-1], EDGES[1:])])
    return flat, cpp, 10 * np.log10(bands), 10 * np.log10(np.mean(fr[:N] ** 2) + 1)

def frames(x):
    L = W + TAU_HI
    return [x[s:s + L] for s in range(0, len(x) - L + 1, HOP)]

def read(x):
    rows = []
    for fr in frames(x):
        ap, f0 = yin(fr); fl, cpp, bands, loud = spectral(fr)
        rows.append((ap, f0, fl, cpp, bands, loud))
    return rows

def summary(rows, ref=None, hold=None):
    if not rows:
        return None
    ap = np.array([r[0] for r in rows]); f0 = np.array([r[1] for r in rows])
    v = ap < 0.25
    s = dict(frames=len(rows), voiced=v.mean(), aper=np.median(ap),
             f0=np.median(f0[v]) if v.any() else float("nan"),
             flat=np.median([r[2] for r in rows]), cpp=np.median([r[3] for r in rows]))
    if ref is not None:
        k = min(len(rows), len(ref))
        s["env"] = np.mean([np.mean(np.abs(rows[i][4] - ref[i][4])) for i in range(k)])
        s["hold"] = np.mean([np.mean(np.abs(hold - ref[i][4])) for i in range(k)])
        s["loud"] = np.mean([abs(rows[i][5] - ref[i][5]) for i in range(k)])
    return s

def line(name, s):
    if s is None:
        return f"  {name:<22} too short for one frame"
    t = (f"  {name:<22} frames {s['frames']:>3}  voiced {s['voiced']:.2f}  aperiodicity {s['aper']:.2f}"
         f"  f0 {s['f0']:>5.0f} Hz  flatness {s['flat']:.3f}  cpp {s['cpp']:>5.1f} dB")
    if "env" in s:
        t += f"  envelope off {s['env']:>4.1f} dB (prompt colour held: {s['hold']:.1f})  loudness off {s['loud']:.1f} dB"
    return t

def main():
    if sys.argv[1] == "plant":
        rng = np.random.default_rng(7)
        t = np.arange(4200) / FS
        f0 = 140 + 15 * np.sin(2 * np.pi * 3 * t)
        ph = 2 * np.pi * np.cumsum(f0) / FS
        voice = sum(np.sin(k * ph) / k for k in range(1, 25)) * 1500
        noise = rng.normal(0, 900, 4200)
        print("planted, quantized to the 13 levels (the ruler must read the first as voiced and the second as hiss)")
        print(line("voiced 125-155 Hz", summary(read(quantize(voice)))))
        print(line("white noise", summary(read(quantize(noise)))))
        return
    base, runs = sys.argv[1], sys.argv[2:]
    forms = {r: [l.rstrip("\n").split("\t") for l in open(f"{base}/{r}/forms.written")] for r in runs}
    first = forms[runs[0]]
    for i, row in enumerate(first):
        prompt, real = sound(row[1]), sound(row[3], 3200)
        print(f"{row[0]}  prompt {len(prompt)} samples, real continuation {len(real)}")
        pr = read(prompt) if len(prompt) >= W + TAU_HI else []
        print(line("prompt (real)", summary(pr)))
        ref = read(real)
        hold = np.mean([r[4] for r in read(prompt[-(W + TAU_HI):])], axis=0) if len(prompt) >= W + TAU_HI else None
        print(line("real continuation", summary(ref)))
        for r in runs:
            w = sound(forms[r][i][2])
            s = summary(read(w), ref, hold)
            print(f"  {r}: {len(w)} samples of sound ({len(w) / FS * 1000:.0f} ms)")
            print(line("  her write", s))
        print()

main()
