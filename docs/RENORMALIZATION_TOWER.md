# Multi-Scale Renormalization Tower (`src/tower`)

Single-scale cavities explain why earlier runs felt fragmented: a flat byte cavity (`WavePortCavity`) loses sentence and topic structure past ~15 bytes; a holistic downsampled image cavity (`WaveCavity` on $14\times 14$ frames) cannot decompose edges, local strokes, or occlusion depth; and single-pass cumulative-energy speech alignment smears fast consonants over loud vowels.

[`src/tower`](../src/tower/tower.h) unifies all modalities under **one recursive multi-scale renormalization law** (restriction $\pi_s$ upward across impedance boundaries, constructive top-down prolongation $\iota_{s+1}$ downward onto fine boundary ports, zero floats, zero RNG/hashes, zero signed types, zero literals beyond `0` and `1`):

## 1. Sequence Tower (`SeqTower` — Text, Code, Logic, Transcripts)

1. **Scale 0 (`s0`):** Fine-grained symbol `WavePortCavity`. Unsupervised boundary discovery identifies the dominant separator `sep_sym` (requiring `>= 4/3` dominance over the second-most-frequent symbol so space-free arithmetic stays intact) and structural boundary operators (non-whitespace delimiters touching `sep_sym`/`rec_sym` on `>= 1/2` of their two sides, plus conjugate elastic torsion pairs with `zero_hits > 2 * max_wind`).
2. **Restriction $\pi_0$ (Scale 0 $\to$ Scale 1):** Every non-boundary span terminates at an impedance boundary and maps bijectively through a lossless dynamic prefix trie (zero hashing) to a **Scale-1 unit ID** $u_1$ (word / morpheme / identifier / number). Non-separator structural symbols lift as their own Scale-1 units; `sep_sym` acts as the inter-unit carrier gap so Scale-1 depth spans **6–12 full words** instead of 12 bytes.
3. **Scale 1 (`s1`):** A second `WavePortCavity` over Scale-1 units using $O(1)$ direct port indexing (`sym_to_port`), $O(1)$ ground counts (`port_cnt`), generation-stamped sparse port touching (`p_stamp`), anti-copying evidence discounting (`tot + CHAR_BIT`, skipping hapax `tot <= 1` deep rails), and constant-budget sigma-delta dealing (`budget = unit << CHAR_BIT`, discharging stale owed mass on zero-drive closed ports).
4. **Scale 2 (`topic`):** A slow standing-wave co-occurrence field over content units (automatically excluding high-frequency stop units whose count exceeds $\text{total} / 16$) across a 32-unit window. During free-boundary writing, Scale 2 interferes **multiplicatively** with Scale 1's syntactic flow before sigma-delta dealing—steering topic continuity without breaking syntax.
5. **Inline Unification (Scope & Exact Arithmetic):** When structural code bindings (`HolonScope`) or unsupervised operator necks (`HolonLogic`) are attached, `SeqTower` applies destructive torsion gating, live scoped identifier resonance, and exact carry-borrow arithmetic directly inside the same free-boundary writing step (`seq_tower_inline` solves unseen 7-digit carry cascades `4829173+5170827=10000000` after ingesting only $\le 3$-digit examples).

## 2. Spatial Vision Tower (`VisionField` — Edges, Parts, Occlusion Depth, Stereo Depth)

1. **Scale 0 (Opposing-Flux Oriented Edge & Structural Junction Field — `tower.card.c`):**
   - Parallel lane-per-pixel kernel (`tower_vision_edge_sweep`) computes 4-orientation unsigned opposing-flux wave gradients $(g_x, g_y, g_{d1}, g_{d2})$ across grayscale or multi-channel RGB inputs, total edge flux $E(r,c)$, and dominant orientation $\theta(r,c) \in \{0,1,2,3\}$.
   - Around every strong edge pixel, a gapless 16-point $5\times 5$ perimeter ring classifies local wave topology without templates: **Endpoints** ($1$ arm), **Smooth Contours** ($2$ collinear arms), **Corners / L-Junctions** ($2$ bent arms), **T-Junctions** ($3$ arms: $2$ collinear occluder arms + $1$ terminating occluded stem), and **X-Crossings** ($\ge 4$ arms).
2. **Monocular Occlusion Depth (T-Junction Border-Ownership Physics):**
   - Connected low-edge interior regions receive component IDs. Every T-junction casts a directed topological precedence vote $\text{front\_region} \succ \text{back\_region}$ (the side opposite the terminating stem owns the unbroken occluding border). Longest directed path depth ranks overlapping surfaces front-to-back with zero 3D training labels.
3. **Scale 1 (Compositional Visual Parts — `WaveCavity` on GPU):**
   - Active $4\times 4$ patches of the 4-orientation Scale-0 edge field ($64$-dim contrast-normalized unsigned `WavePair` descriptors, stride $2$) absorb into one shared `WaveCavity` (`part_cav`), autonomously discovering reusable local strokes, curves, corners, and RGB color-edge motifs.
4. **Scale 2 (Spatial Part Constellation):**
   - Each image maps to a sparse constellation of `(part_id, coarse_row, coarse_col)` plus its Scale-0 junction histogram `(endpoints, corners, T-junctions, X-crossings)`. Matching within a $\pm 1$ coarse spatial neighborhood yields translation- and occlusion-tolerant part recognition.
5. **Binocular Stereo Disparity Depth (`tower_stereo_depth_sweep` in `tower.card.c`):**
   - Parallel lane-per-pixel wave-correlation sweep matches $5\times 5$ opposing-flux left/right patches across horizontal disparities $d \in [0, d_{\max}]$ to recover exact dense disparity depth identically on CPU and RTX 4080 SUPER.

## 3. Proper-Time Audio $\leftrightarrow$ Text Bridge (`CrossBridge`)

1. Couples **`SeqTower`** (coherent multi-clause text generation) with single-speaker vocal-tract acoustic modes (`WaveMedium` calibrated cleanly to $5/8$ dispersion for dense transitions + sharp F1/F2/F3 formants).
2. **Pass 2 (Intrinsic Energy Clock):** Initializes bidirectional `t2a` conductance via cumulative active acoustic energy $E_{\text{cum}}(t)$.
3. **Pass 3 (Exact Integer Monotonic Proper-Time Warping):** Runs causal monotonic dynamic programming $\text{dp}[t, p] = S(t, p) + \max(\text{dp}[t-1, p], \text{dp}[t-1, p-1])$ over every utterance using `t2a`'s own cross-modal resonance, snapping stops, fricatives, vowels, and spaces to their true durations and recording learned per-context dwell times `dwell[v]` for synthesis.

## 4. Measured Scaling & Vision Proofs

All deterministic verification lines in [`reference/TOWER.txt`](../reference/TOWER.txt) match identically across Python reference arithmetic (`reference/tower.py`), C23 CPU, ASan+UBSan, `card=here`, and live RTX 4080 SUPER (`make check-card`).

### 4.1 Multi-Domain `SeqTower` Scaling Curves

Held-out exact next-symbol (`s0`) and next-unit (`s1`) hit rates climb monotonically across three distinct domains while anti-copying evidence discounting keeps free-boundary writes non-copying (`max_copy` out of 400 written bytes):

#### English Book Transcripts (10 KB to 5.0 MB, 20 KB held-out slice)

| Corpus Scale | Ingest | Discovered Units (`s1`) | `s0` Modes | `s1` Modes | Held-Out `s0` | Held-Out `s1` | `max_copy` | Write Latency |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 10 KB | 13 ms | 679 | 152 | 601 | 40% | 4% | 112/400 | 1 ms |
| 50 KB | 118 ms | 2,023 | 326 | 1,692 | 48% | 6% | 30/400 | 2 ms |
| 250 KB | 1.34 s | 6,860 | 754 | 5,584 | 52% | 8% | 124/400 | 9 ms |
| 1.0 MB | 12.52 s | 14,790 | 1,607 | 13,855 | 55% | 9% | 134/400 | 17 ms |
| **5.0 MB** | **201.36 s** | **32,875** | **5,149** | **46,524** | **59%** | **12%** | **96/400** | **56 ms** |

At 5.0 MB, an unseen prompt (`"THE SHIP CROSSED THE DARK RIVER AND "`) triggers Scale-2 topic resonance (`SHIP`/`CROSSED`/`RIVER` $\to$ `CANAL`) with `max_copy = 44/324` (`13.6%`).

#### Curated Technical Notes Corpus (10 KB to 980 KB, 20 KB held-out slice)

| Corpus Scale | Ingest | Discovered Units (`s1`) | `s0` Modes | `s1` Modes | Held-Out `s0` | Held-Out `s1` | `max_copy` | Write Latency |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 10 KB | 17 ms | 639 | 193 | 561 | 41% | 6% | 116/400 | 1 ms |
| 50 KB | 134 ms | 2,300 | 451 | 1,870 | 49% | 7% | 59/400 | 3 ms |
| 250 KB | 1.53 s | 7,930 | 1,142 | 6,312 | 56% | 10% | 104/400 | 6 ms |
| **980 KB** | **14.07 s** | **20,445** | **2,477** | **16,704** | **64%** | **15%** | **72/400** | **22 ms** |

#### Python Source Code Corpus (10 KB to 1.0 MB, 20 KB held-out slice)

| Corpus Scale | Ingest | Discovered Units (`s1`) | `s0` Modes | `s1` Modes | Held-Out `s0` | Held-Out `s1` | `max_copy` | Write Latency |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 10 KB | 16 ms | 534 | 224 | 382 | 28% | 10% | 46/400 | 1 ms |
| 50 KB | 146 ms | 2,327 | 706 | 1,523 | 48% | 25% | 23/400 | 2 ms |
| 250 KB | 1.63 s | 7,295 | 1,848 | 4,257 | 52% | 27% | 63/400 | 6 ms |
| **1.0 MB** | **15.56 s** | **20,516** | **3,747** | **11,513** | **79%** | **53%** | **95/400** | **28 ms** |

### 4.2 Vision Proofs (Edges, Junctions, Depth, Parts & Shift/Occlusion Invariance on RTX 4080 SUPER)

- **Monocular 2.5D Occlusion Depth (`vision_occlusion`):** 3 overlapping surfaces + background (`fg=4`), 24 T-junction detections casting 24 directed border-ownership votes, exact front-to-back depth ordering `0 < 1 < 2 < 3` (`ordered=1`, bit-for-bit CPU/GPU).
- **Binocular Stereo Disparity Depth (`vision_stereo`):** Exact disparity recovery across textured planes: `bg_d=1`, `back_d=2`, `front_d=5` (`exact=1`, bit-for-bit CPU/GPU).
- **Natural RGB Photos (CIFAR-10, 64 frames, $32\times 32\times 3$ on GPU):** `2,340 ms`, 439 compositional parts, 593 edge clusters, 302 corners, 515 T-junctions.
- **MNIST Compositional Parts & Invariance Scaling (200 held-out `t10k` digits on GPU):**

| Training Frames | Discovered Parts | `PartConstellation` Clean | `PartConstellation` +3px Shift | Holistic +3px Shift | `PartConstellation` 25% Occluded |
|---:|---:|---:|---:|---:|---:|
| 500 | 398 | 72% (145/200) | **56%** (113/200) | 17% (34/200) | 60% (121/200) |
| 2,000 | 426 | 78% (157/200) | **59%** (118/200) | 18% (37/200) | 62% (125/200) |
| **5,000** | **426** | **83%** (166/200) | **64%** (129/200) | **20%** (41/200) | **66%** (133/200) |

At 5,000 frames, `PartConstellation` beats the holistic template baseline by **3.2× under +3px translation** (`64%` vs `20%`) while climbing monotonically from `72% -> 78% -> 83%` clean accuracy.

### 4.3 Proper-Time Audio $\leftrightarrow$ Text Bridge (`CrossBridge`, Single Speaker, GPU)

| Utterances | Pass | Acoustic Modes | Scale-1 Words | Held-Out `top1` | True Resonance | Wrong Resonance | Relative Margin |
|---:|---|---:|---:|---:|---:|---:|---:|
| 50 | Pass 2 (Energy Clock) | 349 | 525 | 4/16 | 420,806 | 391,583 | +7.5% |
| 50 | Pass 3 (Monotonic DP) | 349 | 525 | 3/16 | 430,450 | 389,892 | **+10.4%** |
| 150 | Pass 2 (Energy Clock) | 491 | 1,053 | 4/16 | 362,418 | 317,264 | **+14.2%** |
| 150 | Pass 3 (Monotonic DP) | 491 | 1,053 | 3/16 | 338,920 | 308,365 | **+9.9%** |

On held-out 16-way audio-to-transcript retrieval (chance `1/16 = 6.25%`), `CrossBridge` reaches `4/16` (`25%`, 4× chance) with a `+14.2%` true-vs-wrong resonance gap at 150 utterances, and drives coherent `SeqTower` steered phrases (`"YOU IN WHOSE SERVICE HE HAD RECEIVED IT WAS THE FIRST BILLET..."`). Pass 3 monotonic DP sharpens resonance at 50 utterances (`+7.5% -> +10.4%`) and learns per-context dwell times (`dwell_sum/dwell_cnt`), while also revealing a concrete boundary: without a duration-regularization penalty during monotonic DP, sharper 150-utterance resonance lets unconstrained alignment park excess packets on loud vowels (`+14.2% -> +9.9%`). Connected intelligible speech remains open and requires duration-bounded alignment plus larger single-speaker scale.
