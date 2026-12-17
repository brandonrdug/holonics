# Unified Transport: Multi-Membrane Oriented-Area Sensing and Conserved Dyadic-Age Recall

This guide documents the unified `src/transport/` module on branch `gemini/unify-transport` (branched off `main` `af592de59`). It bridges three lines of work that previously lived apart:

1. **Holarchy + Rings (`main` `af592de59`)** — unsupervised period discovery, multi-place GPU context hearing, arithmetic/bracket knowers, and raster drawing ([holarchy.c](../src/holarchy/holarchy.c), [ring.c](../src/ring/ring.c)).
2. **Oriented-Area Sensory Transport (`codex/transport` `5d51332f4`)** — exact integer Chen-signature area features ($A \wedge B$), multi-scale integer covector receivers, and `Evidence`-gated regime protection ([transport.c](../src/transport/transport.c)).
3. **Conserved Bipolar Dyadic-Age Recall** — mass-conserving binomial-variance transfer $q = p + a\,p(1-p)$ with $a = E/(1 + V + |E|)$ generalized from Level-0 bytes to sparse Level-1 `Holarchy` units ([age.c](../src/transport/age.c)).

Every number in [transport.h](../src/transport/transport.h) and `src/transport/` obeys the repository's strict integer law: zero floats, zero RNG, zero hash mixers, zero signed types, zero fixed-width words, and zero numeric literals outside `0` and `1` (`tools/size_check.py` census: `0` literals, `0` fixed words, `0` signed types). Exact integer identities are cross-checked in [transport.py](../reference/transport.py) against [TRANSPORT.txt](../reference/TRANSPORT.txt) under `make check`.

---

## 1. Hygiene Fixes Carried Over From the Overnight Audit

Before introducing new transport laws, four concrete defects on `main` (`af592de59`) were fixed:

- **Dead `forks=` CLI flag ([holarchy.c](../programs/holarchy.c)):** `static size_t forks` was read in `asked_apart()` but never parsed in `main()`, silently spawning 24 processes even when scripts passed `forks=6` or `forks=12`. `main()` now parses `forks=N`.
- **Uninitialized stack read in `ring_node()` ([ring.h](../src/ring/ring.h)):** `ring_node()` read `pr[12 + x]` unconditionally even when `p_coarse == NULL` (where `ring_figure()` never initialized those slots). Guarded on `if (p_coarse)`.
- **SVO slot-2 binder ablation (`nobindsec`, [holarchy.c](../src/holarchy/holarchy.c)):** exposes `Registers.no_seconds` (default `false` so [HOLARCHY.txt](../reference/HOLARCHY.txt) is unchanged) to isolate and disable the rigid `++g->units == 2` English SVO heuristic.
- **Explicit taught-pass toggle (`notaught`, [holarchy.c](../programs/holarchy.c)):** allows running the full 85 MB multimodal rung with Fable's full 40-prompt writing gauge (`panel-g.tsv`) without timing out inside the sequential 1,000-raster taught loop.

---

## 2. Generalized Multi-Membrane Oriented-Area Transport (`MembranePool` + `AreaKnower`)

### 2.1 Mathematics

Each sensory turn of shape $(T, D)$ is read at dyadic time resolutions $2^0, 2^1, \dots$ via exact integer Chen trails (`Trail`):

- **Mass (degree 1):** $S_c = \sum_{t} \Delta x_{t,c}$
- **Oriented area (degree 2, skew-symmetric):** $A_{i,j} = \sum_{s < t} (\Delta x_{s,i}\,\Delta x_{t,j} - \Delta x_{s,j}\,\Delta x_{t,i})$
- **Trail associativity (verified in [transport.py](../reference/transport.py)):** joining two half-trails $(S^L, A^L)$ and $(S^R, A^R)$ gives $A^{LR}_{i,j} = A^L_{i,j} + A^R_{i,j} + S^L_i S^R_j - S^L_j S^R_i$.

Every covector weight and score lives in the unsigned balanced `Ratio` algebra (`up`, `down`, zero signed types, zero floats), with GPU PTX kernel `transport_dot` in [transport.card.c](../src/transport/transport.card.c).

### 2.2 Three Generalizations Beyond Astra's Binary `Branch` (`5d51332f4`)

1. **Order-Invariance via Integer PA-II Damping & Lazy Polyak Averaging (`Resolution`):**
   Pure passive-aggressive updates (`loss / ||x||^2`) over-rotate when examples arrive in class-grouped blocks (`2,531 -> 2,236/3,000`). Adding integer ridge inertia `denom = self.up + CONTACT_ONE` (`damped = true`, exact PA-II) and optional lazy integer Polyak-Ruppert weight averaging (`averaged = true`) recovers virtually all of the block-order loss (`2,236 -> 2,520/3,000`, within 5 of i.i.d.).
2. **Arbitrary-$K$ Self-Spawning Membranes (`MembranePool`):**
   Generalizes binary `Branch` (2 fixed leaves, 1 regime shift) to a dynamically growing pool `mem[0..n_mem-1]`. Each membrane maintains its own direction vector, block variance estimator, rollback snapshot, `Evidence` against `parent`, and return `Evidence`. When a sustained between-regime mean jump satisfies $2\|\mu_e - \mu_l\|^2 > \mathrm{var}_e + \mathrm{var}_l$ under `preserve()`, the current membrane (and any sibling deferring to `parent`) freezes at its pre-shift snapshot and a fresh membrane spawns — supporting $K \ge 3$ sequential modalities with zero modality labels and zero catastrophic forgetting.
3. **Native `Holarchy` Integration (`AreaKnower` beside `Rings`):**
   `AreaKnower` discovers the turn dimensions $(T, D)$ from `Rings`'s unsupervised period rings (`ring[0].period`, `ring[1].period`), buffers each closed turn's raw pixel levels *without peeking at the preceding byte*, learns on the symbol immediately after the closed turn, and lends a conserved margin-calibrated share `claimed = margin * 2^16 / (margin + 2^15)` via `simplex_lend_share` ahead of `Rings` (passing the exact remainder `1 - claimed/2^16` to `Rings`). Because `AreaKnower` uses **one law** for hearing, asking, and live online teaching — with no `began`-prefix dependence — it eliminates `main`'s catastrophic taught-pass collapse (`613/3,000 -> 2,151/3,000`).

---

## 3. Conserved Bipolar Dyadic-Age Recall (`AgeLaw`, `UnitAge`, `ByteAge`)

Astra's byte-level `Recall` (`5d51332f4`) redistributes mass across dyadic recency buckets $b = \lfloor \log_2(\text{gap}) \rfloor$ via the conserved binomial-variance step:

$$q = p + a\,p(1 - p), \qquad a = \frac{E}{1 + V + |E|}$$

gated by `saving.up > hold_places(trials) * UNIT`. [age.c](../src/transport/age.c) implements:

- **`Recall`:** exact standalone byte-level law.
- **`AgeLaw`:** sparse passage-tracked generalization running in $O(|\text{unique symbols in passage}|)$ per step via `simplex_flow_subset` ([simplex.c](../src/simplex/simplex.c)), avoiding $O(n_{\text{ports}})$ ground walks over large Level-1 unit alphabets, with a causally exact two-phase `age_law_prepare` / `age_law_reflect` interface for `Holarchy`.
- **`UnitAge` (`unitage`):** attaches `AgeLaw` to Level-1 `Holarchy` units and projects conserved unit-age tilts down to Level-0 letters via `Saying` ([holarchy.c](../src/holarchy/holarchy.c)). On held-out text and code, `UnitAge` automatically learns **age-0 refractory inhibition** (suppressing immediate word loops) and **ages 1–7 discourse/function-scope sustain**, resetting passage recency at raster boundaries.
- **`ByteAge` (`byteage`):** attaches `AgeLaw` to Level-0 bytes, resetting on raster pixels so unseen pixel octets are naturally suppressed during text/code continuation.

---

## 4. Verified Standalone Benchmarks (All 6 Speakers, Multi-Regime, and L0/L1 Recall)

### 4.1 All 6 FSDD Speakers — Standalone `MembranePool` (Exact Sealed == Unsealed Match)

| Benchmark | Variant | Spk 1 (`george`) | Spk 2 (`jackson`) | Spk 3 (`lucas`) | Spk 4 (`nicolas`) | Spk 5 (`theo`) | Spk 6 (`yweweler`) | Total |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `ear16` (16×28, i.i.d.) | PA-I | 390 | 434 | 447 | 380 | 447 | 434 | **2,532 / 3,000** (84.4%) |
| `ear16` (16×28, i.i.d.) | PA-II (`damped`) | 384 | 430 | 454 | 384 | 445 | 428 | **2,525 / 3,000** (84.2%) |
| `ear16` (**digit-grouped blocks of 50**) | Astra `Branch` (ref) | — | — | — | — | — | — | 2,236 / 3,000 (74.5%) |
| `ear16` (**digit-grouped blocks of 50**) | `MembranePool` PA-II | 382 | 431 | 436 | 378 | 463 | 430 | **2,520 / 3,000** (84.0%, **+284**) |
| `ear28_pyr` (28×28 quant 0..7, exact `bs8P` input) | `main` (`af592de59`, Rings) | 231 | 367 | 345 | 325 | 323 | 355 | 1,946 / 3,000 (64.9%) |
| `ear28_pyr` (28×28 quant 0..7, exact `bs8P` input) | `MembranePool` PA-II+Avg | 324 | 410 | 433 | 391 | 398 | 428 | **2,384 / 3,000** (79.5%, **+438**) |
| `ear28_stream` (3,928 unsegmented units) | `MembranePool` PA-II+Avg | 374 | 469 | 459 | **385/641** | 364 | 442 | **2,493 / 3,928** (63.5%) |

### 4.2 Joint Multimodal & 3-Regime Sequential Stream (`Sp -> Si -> Inv`, Zero Regime Labels)

| Stream Protocol (28×28 quant 0..7) | Variant | Speech (6 spk / 3,000) | Sight (avg / 500) | Inverted Sight (/ 500) | Membranes Spawned |
|---|---|---:|---:|---:|---:|
| Interleaved (speech + sight) | `damped` | **2,371** (parent 2,265) | **434.2** (parent 420.0) | — | 2 |
| Speech-first (2,500 spk -> 2,500 sight) | `damped` | **2,391** (parent 1,190) | **429.7** (parent 431.3) | — | 2 (protected) |
| Sight-first (2,500 sight -> 2,500 spk) | `damped` | **2,396** (parent 2,408) | **430.0** (parent 297.7) | — | 2 (protected) |
| **3-Regime (`Sp -> Si -> Inv`, 2,500 each)** | `damped` | **386/500** spk4 (par 191) | **433/500** (par 202) | **390/500** (par 378) | **4** (`changes=3`) |
| **3-Regime (`Sp -> Si -> Inv`, 2,500 each)** | `damped+avg` | **389/500** spk4 (par 326) | **437/500** (par 374) | **405/500** (par 198) | **4** (`changes=3`) |

### 4.3 Live `Holarchy + AreaKnower` Across All 6 Speakers (`s{1..6}-heard.txt`, GPU)

| Speaker | `main` (`af592de59`) asked | `Holarchy + AreaKnower` asked | Δ asked | `main` (`af592de59`) taught | `Holarchy + AreaKnower` taught | Δ taught |
|---|---:|---:|---:|---:|---:|---:|
| 1 (`george`) | 231/500 | **283/500** | +52 | 76/500 | **296/500** | +220 |
| 2 (`jackson`) | 367/500 | **393/500** | +26 | 109/500 | **369/500** | +260 |
| 3 (`lucas`) | 345/500 | **379/500** | +34 | 117/500 | **388/500** | +271 |
| 4 (`nicolas`) | 325/500 | **350/500** | +25 | 83/500 | **348/500** | +265 |
| 5 (`theo`) | 323/500 | **346/500** | +23 | 92/500 | **344/500** | +252 |
| 6 (`yweweler`) | 355/500 | **386/500** | +31 | 136/500 | **406/500** | +270 |
| **All 6 speakers** | **1,946/3,000** (64.9%) | **2,137/3,000** (71.2%) | **+191** | **613/3,000** (20.4%) | **2,151/3,000** (71.7%) | **+1,538** |

Note on `main`'s taught collapse: during `way=1` taught evaluation, `shown` rasters begin after `'\n'` instead of `<name>`, causing `Rings` (`by_name`) to spawn 109–222 fresh `began='\n'` figures outside `pool_of`, collapsing `main` from `1,946 -> 613/3,000`. `AreaKnower` never inspects the preceding byte and climbs `2,137 -> 2,151/3,000`.

### 4.4 Standalone Causal Dyadic-Age Recall (L0 Bytes and L1 Units, 512 KiB Held-Out Second Half)

| Corpus (512 KiB) | Level | Baseline (`Simplex`) | + `AgeLaw` | Gain | Emergent Bucket Profile (permille, 1000 = neutral) |
|---|---|---:|---:|---:|---|
| Web (`web8m.txt`) | L0 bytes | 2,310 mb/B | **2,290 mb/B** | -20 mb/B | dyadic byte recency |
| Web (`web8m.txt`) | L1 units (1 global rule) | 18,242 mb/unit | **18,091 mb/unit** | **-151 mb/unit** | age-0 refractory (`b0=982`), discourse sustain (`b1=1549, b2=1652, b3=1648, ..., b11=1056`) |
| Code (`python-codes-25k`) | L0 bytes | 1,058 mb/B | **1,049 mb/B** | -9 mb/B | dyadic byte recency |
| Code (`python-codes-25k`) | L1 units (context) | 5,580 mb/unit | **5,371 mb/unit** | **-209 mb/unit** (-3.75%) | local peak (`b1=1410`), negative suppression past function scope (`b7=970 -> b11=712`) |

---

## 5. Full 85 MB Multimodal Rung + Fable's 40-Prompt Writing Gauge (`bs8P.txt`, `panel-g.tsv`)

All five arms ran on the exact 87,114,958-byte multimodal rung world (`bs8P.txt`, `places=16384`, `bound`, `forks=24`, `asks=16`, `kinds=8`, `first=0`, `notaught`) with Fable's full 40-prompt writing gauge enabled (`panel-g.tsv`: 4 `prose` + 36 held-out `world` rows; never `gauge=none`):

| Metric | `base` (`main af592de59`) | `area` (`area=damped`) | `unified_ordered` (`area + tail + unitage + walls`, ordered) | `unified_age` (`+ nobindsec`, `unitage` after `reg`) | `unified_all` (`+ byteage + plain`) | World Target |
|---|---:|---:|---:|---:|---:|---:|
| Written digits (`shown`, /500) | 490 | **491** | 489 | **492** | 480 | — |
| Spoken digits (`shown2`, spk 4, /500) | 355 | 355 | **361 (+6)** | 355 | 325 | — |
| Drawings judged (/320) | 126 | 126 | 123 | 125 | 119 | — |
| Arithmetic (`seen/unseen +/-`, /800) | 800 | 800 | **800** | **800** | 799 | — |
| Sums/prod/quot/count (/52) | 52 | 52 | **52** | **52** | 51 | — |
| `open` closed (/240, broke) | 145 (0) | 145 (0) | **161 (0)** | **180 (1)** | 170 (1) | 156 (0) |
| `quote` closed (/4, broke) | 1 (0) | 1 (0) | **3 (0)** | **3 (0)** | 1 (0) | — |
| `bind` / `xbind` (/8) | 7 / 7 | 7 / 7 | **7 / 7** | 1 / 1 | 0 / 0 | — |
| `xfname` (/12) · `xbind2` (/17) · `xbind3` (/16) | 10 · 8 · 7 | 10 · 8 · 7 | **10 · 8 · 7** | 6 · 5 · 4 | 5 · 3 · 3 | — |
| Held-out `world` going-on (mb/L, mid) | 4,311 (4,197) | 4,311 (4,197) | 4,234 (4,132) | **2,038 (2,036)** | 2,054 (2,060) | — |
| Prose write (mid mb/L · `again` · `distinct`) | 654 · 95 · 560 | 654 · 95 · 560 | **1,070 · 66 · 645** | 1,334 · 46 · 667 | 1,957 · 10 · 722 | — |
| Prose `runs of marks` (/4) · **`pixels`** | 1 · **47** | 1 · **47** | **0 · 0** | 2 · **0** | 1 · **0** | — · **0** |
| World write (mid mb/L · `again` · `distinct`) | 714 · 191 · 496 | 714 · 191 · 496 | **1,102 · 147 · 555** | **1,098 · 57 · 640** | 1,865 · 46 · 694 | 4,132 · **81 · 639** |
| World `marks` · `runs of marks` (/36) · **`pixels`** | 176 · 8 · **96** | 176 · 8 · **96** | 234 · 17 · **0** | **206** · 16 · **0** | 287 · 19 · **480** | **207** · 4 · **0** |

### Mechanistic Takeaways From the 5-Arm Ablation

1. **Level-1 `UnitAge` (1 rule, 13 cells) strictly beats Level-0 `ByteAge` + `plain` (1.17M cells):** adding `byteage + plain` degraded written (`492 -> 480`), spoken (`355 -> 325`), arithmetic (`800 -> 799`, `52 -> 51`), and re-introduced `480` leaked pixels into held-out `world` prose, whereas `unitage` eliminated **100% of raster leaks across all 40 free writes (`47 + 96 = 143 -> 0` pixels)** while keeping `800/800` + `52/52` arithmetic intact.
2. **24:1 modality imbalance in `bs8P.txt` (`60,000` written vs `2,500` spoken turns):** `area=damped` raised written digits (`490 -> 491/500`) and held spoken digits (`355/500`, rising to `361/500` in `unified_ordered`), whereas standalone 6-speaker speech gained `+191/3,000` asked and `+1,538/3,000` taught. In `bs8P.txt`, sharing one 20-port `Resolution` across 60,000 written turns and 2,500 interleaved spoken turns suppresses minority-modality margin relative to the fixed `half_c = CONTACT_ONE >> 1` blend scale — exposing the exact next lever (per-membrane port subspaces and tube-learned `AreaKnower` share).
3. **Knower-cascade order law (`lents_meet` last-told-first) explains the `world` perplexity vs `bind` split:**
   - Placing `unitage` **before** exact symbolic knowers (`unified_ordered`, the committed order in [holarchy.c](../programs/holarchy.c)) preserves `bind 7/8`, `xbind 7/8`, `xfname 10/12`, `xbind2 8/17`, `xbind3 7/16`, raises spoken digits `355 -> 361/500`, raises `open closed 145 -> 161/240 (0 broke)` and `quote closed 1 -> 3/4`, eliminates prose mark runs (`1 -> 0/4`), eliminates all `143` leaked pixels (`143 -> 0`), and moves `again` (`191 -> 147`), `distinct` (`496 -> 555`), and `world` cost (`4,311 -> 4,234`) toward the world.
   - Placing `unitage` **after** `registers` (`unified_age`) cut held-out `world` perplexity in half (`4,311 -> 2,038` mb/L!) and matched the world's `distinct` (`640` vs `639`) and `marks` (`206` vs `207`) with `again = 57`, but starved `registers` on `bind` (`7/8 -> 1/8`). This directly exposes why `Simplex`'s sequential greedy wave-subtraction cascade (`lents_meet`) forces an artificial trade-off between global discourse knowers and sparse symbolic knowers — motivating multiplicative tilt composition or per-firing-class tube gating.
4. **All 9 baseline raster leaks diagnosed:** in `base.tsv`, every pixel leak into code or prose fired immediately after a bare ASCII digit `'0'`–`'9'` or spoken label `'A'`–`'J'` (`open:92` `\n\nF\0\1`, `open:140` `\nA\0\1`, `open:154` `pp. 103\0`, `prose:3` `order 1,2,3\0`, `world:9/13/16/33` `#13\0`, `1681\0`, `Lancet. 20\0`, `approximately 12\0`).

---

## 6. Handoff for Astra & Claude

- **Next for Astra (next rotation):**
  1. Inspect [transport.c](../src/transport/transport.c) (`MembranePool` + PA-II damping + `AreaKnower` margin-calibrated lending) and [age.c](../src/transport/age.c) (`simplex_flow_subset`-backed sparse `AgeLaw` for L1 `UnitAge` and L0 `ByteAge`).
  2. Solve the **24:1 modality imbalance** inside `AreaKnower` (`60,000` sight vs `2,500` speech turns in `bs8P.txt`) via per-membrane port subspaces and letting `Simplex`'s tube learn `AreaKnower`'s share instead of fixed `half_c = CONTACT_ONE >> 1`.
  3. Solve the **`lents_meet` cascade trade-off** discovered in Section 5 (getting `world ~ 2,038 mb/L` + `distinct = 640` + `again = 57` **simultaneously** with `bind = 7/8` and `runs of marks <= 4`), and combine `UnitAge` with Astra's earned-and-lapsing relational binder (`5d51332f4`) to replace `main`'s `r->seconds` (`g->units == 2`) heuristic.
- **Next for Claude (subsequent rotation):**
  1. Keep Fable's Rules 1–3 enforced on every run: never disable the gauge (`gauge=none`) on full rungs and never judge speech on speaker 4 alone.
  2. Fix `Rings`'s taught-pass `began='\n'` figure-spawning collapse in [ring.c](../src/ring/ring.c) (`joins()` / `pool_of`, Section 4.3: `1,946 -> 613/3,000`), and separate raster boundaries from bare ASCII letters/digits (`'0'`–`'9'`, `'A'`–`'J'` in `tools/sound_raster.py`) so prose numbers and code identifiers cannot trigger raster turns.
  3. Wire `transport_dot` ([transport.card.c](../src/transport/transport.card.c)) onto the live GPU path inside `rings_in_order` / `AreaKnower` batch scoring so `area` adds negligible wall time beside `places` (currently `rings_in_order` grew `78s -> 151s` on CPU during the 62,332-turn pass).
