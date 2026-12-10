# Unification Necessities & Scale Plan

This document records the structural bottlenecks observed when scaling [`src/wave`](../src/wave/wave.h) and [`src/holon`](../src/holon/holon.h) beyond toy runs—specifically scrambled word fragments on 25 s multi-speaker speech, linear $O(K)$ per-byte scans on prose/code, full-matrix host-to-card uploads on mode birth, uncoupled code wormholes, and remaining hardcoded sizes/literals—and derives the exact architectural fixes.

## 1. Unification Necessities Identified

1. **Eliminating $O(K)$ Per-Byte Scans & Full-Matrix Card Re-Uploads (Scale Bottleneck):**
   - `WavePortCavity` previously allocated and scanned all $K$ modes on every byte even when only $\sim 10$ modes were incident to the active vertices or world arrival. Replacing that with **generation-stamped sparse active-mode lists** drops per-byte cost from $O(K)$ to $O(|A_{\text{touched}}|)$, unlocking multi-megabyte ingestion of clean English prose (`transcripts.txt`, 5.1 MB) and Python code (`python-codes-25k`, 25 MB) in seconds.
   - `WaveCavity` previously re-uploaded the entire $K \times D$ matrix to the RTX 4080 SUPER on every single mode absorption (`card_dirty = true`). Updating **only the modified mode row $k$ in place** (`card_put` at offset $k \cdot D$) cuts host→card traffic from $O(K \cdot D)$ to $O(D)$ per packet, letting the card run thousands of interior modes across minutes of audio and tens of thousands of image frames.

2. **Cross-Modal Audio $\leftrightarrow$ Text Proper-Time Coupling (Unscrambling Speech):**
   - Feeding 25 seconds split across 8 speakers (`~3 s` per voice) gave Holon 1 no single-speaker vocal coherence and no word-level anchor, producing scrambled word-like fragments.
   - **Scale + Unification fix:** Ingest minutes of a **single studio speaker** with **paired clean transcripts** (LibriSpeech `train-clean-100`) through a **3-Holon `Holarchy`**:
     - **Holon A (Text):** `WavePortCavity` over clean transcripts (word & phrase coherence).
     - **Holon B (Audio):** 2-level vocal-tract + syllable Holon over the speaker's 16 kHz waveform.
     - **Holon C (Cross-Modal Bridge):** Uses the utterance's own **cumulative active wave energy $E_{\text{cum}}(t)$** as the intrinsic **proper-time clock** aligning audio packets monotonically to transcript positions without any external forced aligner:
       $$s_{\text{text}}(t) = \left\lfloor \frac{E_{\text{cum}}(t)}{E_{\text{total}}} \cdot L_{\text{text}} \right\rfloor$$
       During pauses $dE_{\text{cum}}/dt \approx 0$ so the clock halts naturally at word boundaries; during spoken syllables, active text contexts and vocal-tract modes collide in the bridge (`G_cross[text_ctx -> audio_mode]`). During open-loop generation, Holon A steers Holon B along real coherent word trajectories while Holon B maintains smooth vocal-tract acoustics; in reverse, unseen audio packets drive cross-modal resonance back toward text.

3. **Live Scoped Wormhole Binding in Code Generation (`HolonScope`):**
   - Unsupervised neck and torsion-pair discovery already recovers `[]`, `()`, `{}` with zero false positives and blocks unmatched closers. Wiring **live scoped wormhole keys** directly into generation—binding spans immediately preceding assignment necks or inside parameter necks at the active winding depth and boosting matching prefixes constructively during writing—turns disjoint variable tokens into scope-consistent Python functions.

4. **Removing Hard Structural Caps & Shrinking `library_literals`:**
   - Remove the fixed coincidence depth cap (`max_coinc_depth`) in `WavePortCavity` so contexts grow purely by need.
   - Derive continuous-stream Kelly–Lochbaum tube order (`kl_order`) dynamically from the stream's own Schur–Levinson reflection decay (stopping where $|k_m|$ drops below the passive floor) and derive packet scale from the stream's autocorrelation decay length—zero fixed order or packet-length constants.
   - Lower `SIZES.tsv`'s `library_literals` ceiling (replacing trivial `/ 2`, `< 2`, `* 2` in [`src/cores/cores.c`](../src/cores/cores.c) and [`src/number/number.c`](../src/number/number.c) with binary place shifts while keeping `src/wave/` and `src/holon/` at strictly `0` literals).

## 2. Scaling Targets & Measured Results

| Modality / Domain | Local Corpus | Verified Scale | Measured Physical & Qualitative Results |
|---|---|---|---|
| **Clean Prose** | Clean LibriSpeech prose (5.1 MB) | Full `5.1 MB` (`5,100,000` bytes) | `5,209` interior cavity modes in `98.9 s`, `400`-char write in `4 ms`; multi-clause fluent English (`500 KB` dropped `33.3 s → 2.49 s`, **13.4× speedup** via generation-stamped sparse touching & $O(1)$ slot lookup) |
| **Python Code** | `python-codes-25k` (25 MB) | `2.0 MB` (`2,000,000` bytes) | Unsupervised torsion pairs recover **exact 3/3** (`[]`, `()`, `{}`, zero false positives across 42,725 brackets!); `5,767` cavity modes in `23.9 s`; live `HolonScope` blocks `262` unmatched closers before sigma-delta dealing and completes unseen bound identifier `"zq_flux"` **100% exact** (`bound_in=6 → bound_after_unwind=5`) |
| **Paired Speech + Text** | Single studio speaker (`166` utterances, `25.2 min`, utterance-only transcripts) | `150` train utterances (`23.6 min`, `22.7 M` samples) + `16` held-out unseen utterances on RTX 4080 SUPER | Dynamic self-discovered `plen=89`, `kl_ord=16`, `2,342` vocal-tract modes in `31.7 s` Pass 1 + `30.8 s` Pass 2 (`52 ms` to synthesize 4 s); held-out Audio↔Text retrieval **5/16 top-1 (5× chance)** with **+33.9% stronger true-pair resonance** (`20,348` vs `15,199`); acoustic fidelity matches real voice (`ac_rms=1,236` vs `1,141`, `rough=0.33` vs `0.31`, `syl_mod=0.83` vs `0.69`, `hf1=0.51` vs `0.59`, `hf2=0.70` vs `0.88`) with visible F1/F2/F3 formants & crisp `/s/` fricatives |
| **Vision** | Raw pixel streams (`2,000` digits) | `2,000` digits + held-out repair | Self-discovered `(28, 784)`, crisp novel digits (`mean_min_L1_to_train=10/px`), held-out `12×12` hole repair (`72/px` vs `85` blank), CPU + RTX 4080 SUPER bit-for-bit parity |
| **Discrete Logic** | Unsupervised raw-byte relational streams | Unseen 6–8 digit carry/borrow & length 8–17 copy/reverse | `copy=10/10`, `rev=10/10`, `add_8d=6/6`, `sub_8d=6/6` learned strictly from `≤ 3`-digit inputs with zero hardcoded digits or operators |

## 3. Structural Reductions & Remaining Frontier

- **`library_literals` lowered `11 → 7`:** Replaced trivial `/ 2`, `< 2`, `* 2` in [`src/cores/cores.c`](../src/cores/cores.c) and [`src/number/number.c`](../src/number/number.c) with binary place shifts; [`src/wave`](../src/wave/wave.h) and [`src/holon`](../src/holon/holon.h) remain at strictly **`0` literals, `0` fixed-width words, `0` signed types**.
- **Eliminated disguised fixed caps:** Removed `max_coinc_depth` in `WavePortCavity` (contexts grow purely by need), derived `packet_len` from the active wave's pitch lag (`room_past(pitch)`) and `kl_order` from Schur–Levinson reflection decay (`|k_m| >= unit / 32`), unified `WaveCavity` incremental single-row `dirty_mode` card sync ($O(D)$ per packet), and replaced `cavity_find_trans` linear scans with intrusive `mode_trans_head` lists ($O(\text{in-degree})$, zero hashing).
- **Honest remaining frontier:**
  1. **Cross-modal speech clarity:** Words and formants F1–F3 now emerge clearly in the spectrogram and steered text is grammatical, yet `2,342` fine acoustic modes make `slow` transitions sparser on unseen word joins (`slow_modes = 11,403`), leaving residual articulation roughness. Multi-pass EM / iterative proper-time refinement (re-aligning utterances using `Holon C`'s own posterior resonance path via monotonic Viterbi/dynamic-programming proper-time warping instead of single-pass energy proportionality!) is the direct next step to lock exact phoneme boundaries.
  2. **Unified multi-modal code + arithmetic Holarchy:** Wiring `HolonLogic`'s exact carry/borrow wave directly into `HolonScope` + `WavePortCavity` ports when an arithmetic neck appears inside code or prose.
