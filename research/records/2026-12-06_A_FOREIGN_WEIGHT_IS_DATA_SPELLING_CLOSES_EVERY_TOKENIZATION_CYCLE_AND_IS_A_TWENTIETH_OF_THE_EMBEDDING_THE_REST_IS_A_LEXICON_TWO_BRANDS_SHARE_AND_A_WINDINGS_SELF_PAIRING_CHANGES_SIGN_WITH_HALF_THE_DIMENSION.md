# A foreign weight is data: spelling closes every tokenization cycle and is a twentieth of the embedding, the rest is a lexicon two brands share, and a winding's self-pairing changes sign with half the dimension

December 6, a thread of the project (the formal line). Lean: `HolonicsResearch/HNN/SpellingAndMeaning` and
`HolonicsResearch/Hodge/WindingSelfPairing`. Receipts in
[`receipts/2026-12-06_tensors_as_data/`](receipts/2026-12-06_tensors_as_data/): `fetch.py` (byte-range reads of the published
tensors), `culture.py` (SmolLM2-135M, under a minute) and `crossbrand.py` (SmolLM2-135M against Qwen2.5-0.5B, about a
minute), each with its output.

The question of the day: can the tensors of a trained transformer serve as a dataset from which Holonics refits its own
stores, and what do the computational mathematics of such models look like in this repository's objects. Two further asks
came with it: read the embedding and the tokenizer as algebraic cycles, and carry on the rank-two bundle line of December 5.

**The boundary kept here.** The tensors are data. Every read below is a contraction of weight matrices (least squares, singular
values, discrete Fourier sums over rows, products of query and key maps band by band) on tensors fetched by byte range. No
sequence is run, no nonlinearity is applied, no output of either model is computed, and nothing is compared with what the
models do. Athena never depends on a lifted weight; her input and output stay bytes on her own codecs, and no foreign tokenizer
becomes her codec.

## 0. Where the earlier lines stopped

- **August.** The pretrained transformer was read as one transport organ
  ([08-12](2026-08-12_THE_PRETRAINED_TRANSFORMER_IS_ONE_TRANSPORT_ORGAN_THE_REASONING_MACHINE_IS_THE_RETURNING_ECOLOGY.md)), its
  map ported and its lifted body cultivated (08-18 to 08-24); Soulkiller dismantled its conduct and returned native spools
  ([08-25](2026-08-25_SOULKILLER_DISMANTLES_FOREIGN_CONDUCT_WITHOUT_ATTENTION_ONTOLOGY_AND_RETURNS_NATIVE_PARAMETRON_SPOOLS.md)),
  and Phoenix closed the line as a one-way boundary: Athena begins where foreign execution ends
  ([08-25](2026-08-25_PHOENIX_CLOSES_AS_A_ONE_WAY_BOUNDARY_AND_ATHENA_BEGINS_ONLY_WHERE_FOREIGN_EXECUTION_ENDS.md)).
- **October 29, the overture.** Equation extraction was unparked: SmolLM2's layer 0 founded a participating level on the host
  within 2⁻¹² and was retired with the October library ([THE_REBUILD](../../docs/plans/THE_REBUILD.md), step 6).
- **November 16, DEMETER.** A gene is a partial key: a form `G` handed at founding saves `I(K; G)/D` deposits
  (`unicity.gene-partial-key`); the form is lawful, the phenotype catered; a weight-only read gives structure, not content
  ([record](2026-11-16_DEMETER_A_GENE_IS_A_PARTIAL_KEY_THE_FORM_IS_AUTHORED_OR_LIFTED_THE_FIELD_LOCATES_THE_REST_AND_A_PLANTED_CROSSING_TELLS_CAPACITY_FROM_THE_SADDLES_DELAY.md)).
  Its pipeline D0 to D4: intake, culture, price against a native twin, found, retire.
- **Kronos** (the archive) read its prey through Jacobian-vector products, which run the model. **The Apple Silicon line**
  (branch `codex/apple-silicon`, a small Liquid model) founded a field that emitted bytes outside UTF-8, and its native re-run
  executed the model. **Chronos** went at compression directly and moved to CUDA for a competition, without a result worth
  keeping.

Every line either executed the foreign model or lifted its body whole, and each ended at the same place: the body does not carry
into a native one without running it. DEMETER said why. This record reads only what a contraction of the weights gives, and asks
which part of it is content a gene can carry.

## 1. A transformer's computational mathematics, in the objects

| Part | Its equation | Read in the objects | Kept or refused |
|---|---|---|---|
| tokenizer | greedy merges, a word to a token word | a section of concatenation (§2) | refused as a codec; its relations are read |
| embedding `E` (V × d), tied to the unembedding | row lookup by token id | a table addressed by content: a cache; its values are the dataset | values read as data |
| unembedding face | `softmax(W_U x)` and cross-entropy | a Gibbs release at temperature one; cross-entropy = the news crossing the face | same law as ours |
| query-key | `qᵀ R_{m−n} k`, softmax over places | a bilinear contact between two places, released as a Gibbs row | contact kept; the dense row over a whole context refused |
| rotary bands | `R` rotates band `j` by `n θ_j` | a rank-two clock per band, a flat connection on the line of places (`rotary_shift_free`) | the clock kept; §3 shows most power is clock-free |
| KV cache | every past key and value held | a cache (no leak, no balance) | refused |
| linear attention, fast weights | `S ← λS + v kᵀ`, read `S q` | a store with leak, read by a flux through its port | this is our store |
| MLP | `W_out σ(W_in x)` | a bank of keys: a row of `W_in` is a key, a column of `W_out` its consequence, `σ` the fit | form kept; not read here |
| residual stream | every layer adds to one carrier | one shared medium; layer norm drops the radial part | medium kept |
| Adam | `θ ← θ − η m̂/(√v̂ + ε)` | divides by the root of the second moment: a rate for the mean | refused for the collision step `g/(λM + m)` (PR 1551) |
| data parallel | mean of the workers' gradients | walkers fused by an unweighted mean | refused for fusion by mass and charge (PR 1550) |
| critical batch | gradient noise scale `tr Σ/‖G‖²` | the mass at which a step's heat equals its drift (agent-inferred) | read as a store mass |
| scaling laws | loss falls as a power of size and data | modes crystallizing in the order of their spectral weight; a mode founds when its saving passes its upkeep | read as founding order |

What carries over: the learned values of the lexicon (§3, §4), the fast-weight store's form (already ours), the noise scale as a
mass, and the order in which modes form. What does not: the cache, the dense row over a context, the root in the step, the
unweighted mean, the tokenizer as input and output.

## 2. The tokenizer and the embedding as cycles

**The complex.** A byte word of `n` bytes has places `0, …, n`; each vocabulary token spelling bytes `i..j` is an edge from `i`
to `j`; a tokenization is a path from `0` to `n`. Two tokenizations of one word close a cycle. An embedding composed by the
affine law (a token of value `e(t)` advances the clock by `ρ^{|t|}`, `compose`) is an affine connection on this complex, and a
cycle closes when both paths compose to one value.

**Spelling is the flat part** (Lean, `HNN/SpellingAndMeaning`). The byte code `code(w) = Σᵢ ρⁱ b(wᵢ)` composes over
concatenation (`code_append`), so every tokenization composes to the code of the word it spells (`compose_code`) and every cycle
closes (`tokenizations_agree`). Conversely, an embedding that closes every cycle, on a vocabulary holding each single byte, is
the byte code of its single bytes (`closing_every_cycle_is_spelling`). So the part of an embedding that closes the cycles is its
spelling, a coboundary; everything else is curvature: content that no composition of bytes produces. This is the cycle reading
asked for, stated in the connection language the atlas already owns (`complex.exact-closed-iff-flat`).

**Families are character orbits.** Digits (period 10), months (12) and weekdays (7) sit on circles: the first harmonic carries
0.44, 0.32 and 0.55 of each family's power against a flat share of about 0.22, 0.18 and 0.33 (§3). A period is read on coprime
rings (`period_rings`): 10 on 2 and 5, 12 on 4 and 3, 7 on itself. The navigator towers built on 2 and 3 have no ring 5 and no
ring 7; a lexicon refit needs them. Addition on such an orbit is a rotation, diagonalized by the characters; the published reading
of small transformers that learned modular addition by Fourier features (Nanda et al., 2023; cited, not reproduced) is this
statement.

**Rotary bands are windings with a flat connection.** Shifting both places by `s` leaves a band's potential
(`rotary_shift_free`); a band's power read through the identity and the quarter-turn is the rotation average
(`quarter_turns_average_band`), which is how §3 reads a head's power by band without choosing a position.

## 3. What the weights give (receipts)

**SmolLM2-135M** (vocabulary 49,152, width 576, tied embedding; 49,135 tokens read as byte words, 17 special left out):

- **Spelling, held-out half:** a byte code on clocks 1, 2, 3, 5, 7, 11, 13 (3,072 columns) explains **0.057** of the
  embedding's energy; free positional byte tables 0.070; the shuffled control −0.029. By token length: 0.465 (one byte), 0.197
  (two or three), 0.082 (four to six), 0.076 (seven and more).
- **Meaning, the remainder:** 0.902 of the energy, spread wide: 156 directions hold half, 428 of 576 hold 90%, participation
  ratio 72. Neighbours in meaning are semantic and neighbours in spelling are orthographic: ' king' → ' King', ' kings',
  ' Queen', ' emperor' against ' kins', ' kind', ' kiln'; ' seven' → ' six', ' eight', ' nine' against ' sever', ' severe'.
- **Families:** first-harmonic power 0.44 (digits), 0.32 (months), 0.55 (weekdays); the meaning remainder keeps the same
  shape (0.28, 0.52). A circle plus a near-flat scatter, not a clean circle.
- **Heads as clocks:** 9 query heads, 3 key heads, 64 wide, rotary base 100,000, band periods 6.3 to 438,460 places against an
  8,192-place context. Rotation-averaged query-key power by band period, all 30 layers: **0.03** under 16 places, 0.12 for 16 to
  256, 0.26 for 256 to 8,192, **0.59** past the context. Layers 15 to 20 put 0.72 to 0.77 past it. Most of a head is a content
  contact that no clock reaches.

**Against Qwen2.5-0.5B** (a different maker, tokenizer, width 896, data): 39,234 byte words are single tokens in both.

- Ten nearest neighbours in meaning shared between the two: **0.471** (shuffled 0.001; chance 0.0003).
- Linear CKA 0.328 raw, 0.309 on the meaning remainders (shuffled 0.005, 0.006).
- A linear chart between the meanings explains 0.226 (SmolLM2 to Qwen) and 0.367 (Qwen to SmolLM2) on a held-out half.
- Spelling share on the shared words: 0.102 and 0.109.

**What this says.** The lexicon's local topology recurs across two brands trained apart: who is near whom agrees for half the
neighbours, while a global linear chart carries only a quarter to a third. The shared object is a neighbourhood complex over
byte words, not a coordinate system. It is keyed by byte words, so it can enter Athena on her own byte codec. For the lexicon
this contradicts DEMETER's claim that a weight-only read gives no content: who is near whom is content, readable from the
weights alone and the same across makers. For heads and MLPs the claim stands untested here; reading their content would need
their composition, which is inference.

## 4. The refit: a lexicon gene, priced against a native twin

- **What enters.** A meaning kernel over byte words: the neighbourhood complex, intersected across two makers so that only
  neighbours both agree on remain. Not the coordinates, not the tokenizer, not any head or MLP.
- **How it becomes native.** Temper the kernel into a tree of located keys by deterministic annealing: at temperature `T` a
  word's share of a part is `∝ exp(−d/T)`, and a part splits when `T` falls below twice the top eigenvalue of its own spread
  (the critical temperature of Rose's annealing; cited). Each split is a founding, kept only while its saving passes its upkeep.
  Each leaf is a located key on a few coprime rings (the engine's fourth gap, symbols as words); the families of §2 seed rings
  2 and 5, 4 and 3, and 7.
- **Where it acts.** As the opening of a navigator (equation extraction: inherited coefficients seed the opening and change only
  by deposition). In DEMETER's terms it is a gene, worth `I(K; G)/D` deposits. Her prose spends about four bits at each word
  start (the line of December 4); the gene addresses that place and no other, so its best case is a faster lexicon early in a
  run, not logic or code.
- **The price.** DEMETER's D2: the same run from the same state with and without the gene, judged by her writes on a fixed panel
  and by the code at word starts read in its own region. That is one card run of the line's length and the only investment; it
  queues behind Athena and does not compete with her.
- **Cost before the card.** The reads here took 24 and 62 seconds on four cores; the intersection and the annealing over about
  40,000 words are minutes on the host. Not read yet: the neuron keys at the two ends (`W_in E` and `W_U W_out`), the next
  weight-only read if the gene prices well.
- **Images and sound.** The first layers of raw-signal encoders (a vision patch embedding, an audio convolutional front end)
  carry no tokenizer chart: their filters are receivers on the signal itself and can seed the shared codec's receivers, under
  the same boundary (filters read, never run).
- **Which models.** Leave the Liquid model: its hybrid layers and own tokenizer bring nothing the lexicon read needs. Take the
  SmolLM2 family (135M, 360M, 1.7B share one tokenizer, a series in width and depth) and one model of another maker for the
  intersection.

**Verdict.** Feasible, small, and narrow: a lexicon gene with a clear price and one queued card run. It is not a shortcut past
learning; everything past the lexicon was readable only by running the model, and the line refuses that.

## 5. The rank-two winding: the self-pairing changes sign with half the dimension

(Lean, `Hodge/WindingSelfPairing`; continues `Hodge/RankTwoWinding`, `EvenClasses` and `InertPrimes`.) For a character
`Σ wᵢ e^{xᵢΘ}` on a principally polarized abelian variety of dimension `g`, `χ(F, F) = ∫ ch(F^∨) ch(F) = Σᵢⱼ wᵢ wⱼ (xⱼ − xᵢ)^g`
(`chord_self_pairing`): zero in odd dimension (`odd_dimension_pairs_to_zero`), and `2 w₁ w₂ (−Δ)^{g/2}` in even dimension
when `(x₁ − x₂)² = −Δ` (`winding_self_pairing`). The sign is `(−1)^{g/2}` (`winding_sign`).

- **Fourfolds force obstructions.** On a simple object the traceless pairing is `−2 ext¹₀ + ext²₀` (Serre duality, trivial
  canonical class). The bundle at `i` (`Δ = 4`) pairs to 32, so `ext²₀ = 32 + 2 ext¹₀` (`fourfold_forces_obstruction`): its
  expected dimension is `−32 − ext¹₀`, or `−24 − ext¹₀` once the fourfold's ten directions are added. It exists only by a
  symmetry.
- **Sixfolds force nothing.** The pairing is `−2 ext¹₀ + 2 ext²₀ − ext³₀`, and the `Δ = 3` winding (chord `x² − x + 1`,
  character `(2, 1, −1, −2, −1, 1, 2)`) pairs to `−54`: met with no deformation and no obstruction, all of it in the middle
  degree (`sixfold_not_forced`). Numbers: `pairings` (32, −54, −128, 162).
- **The clocks.** The order-three clock (twist by `−Θ`, then Fourier) closes on an object up to shift only when three divides the
  dimension (`cube_root_closes_iff`); the Fourier clock only in even dimension (`fourier_closes_iff`). The quarter-turn moves every
  twist and translation direction (`quarter_turn_fixes_nothing`), so a Fourier-fixed object is rigid in those eight.
- **Where that leaves the line.** In dimension six the `Δ = 3` winding passes the inert-prime law (2 is inert in `Q(√−3)` but its
  circle of three points divides six; 3 ramifies), its order-three clock closes, and its pairing forces no obstruction. It is the
  strongest live candidate. The next construction: the object fixed by the order-three clock on a sixfold carrying an
  automorphism of order three (Weil type over `Q(√−3)`), then whether it follows every deformation of the polarized sixfold.
  For the bundle at `i` on fourfolds the next count is equivariant: the quarter-turn on `A × Â` fixes the 256 points of `A[2]`,
  and the Lefschetz count needs the action on the fibres at those points (named, not done).

## 5a. The pairing is a pair potential between roots: twist translates them, Fourier inverts them

(Lean, `Hodge/PairPotential`.) For two characters on the theta line with roots `xᵢ`, `y_k` and weights `wᵢ`, `v_k`,
`χ(E, F) = Σᵢ Σ_k wᵢ v_k (y_k − xᵢ)^g` (`pairing_is_pair_potential`): the self-pairing of §5 is the case `E = F`. It reads only
differences of roots.

- **The symmetries.** A twist by `cΘ` translates every root by `c`; Fourier sends `x` to `−1/x` with the weight factor `x^g`; and
  every unimodular `x ↦ (ax + b)/(cx + d)` with the factor `(cx + d)^g` keeps every pair term (`mobius_keeps_every_pair`,
  `twist_keeps_every_pair`, `fourier_keeps_every_pair`). Characters are the binary forms of degree `g`, a root is a point of
  their rational normal curve, and the pairing is their one invariant form: symmetric in even dimension, alternating in odd
  (`exchange_parity`).
- **What each keeps (Noether).** Translation gives closed forces, `Σᵢ Σ_k wᵢ w_k (xᵢ − x_k)^{g−1} = 0` in even dimension
  (`forces_close`): `χ(E, E(tΘ))` is even in `t`. A turn `(ax + b)/(−bx + a)` fixes `±i` (`turn_fixes_i`); on the secant through
  them it keeps the product of the two weights and moves their phase by `g` times its angle (`turn_keeps_weight_product`), which
  is why a turn of order `n` closes on an object only where the phase does (§5's clocks). A secant is the fixed pair of a
  one-parameter group: of a turn when its roots are conjugate, of a boost when they are real.
- **Closure on fourfolds** (standard, not re-proved here: Donaldson and Thomas 1998, Borisov and Joyce 2017, Oh and Thomas
  2023). With trivial canonical class in dimension four, Serre's pairing on `Ext²` is a nondegenerate quadratic form and the
  obstruction map lands on its null cone, so the conditions on an object are half of `ext²`: `1 − χ/2 = 1 − Δ²` for the
  rank-two winding with unit weights, −8, −15, −48 at `Δ` = 3, 4, 7. Halved, the count is still negative: a winding on a
  fourfold stands only where a symmetry makes its obstruction vanish identically, and the symmetry at hand is the turn that
  fixes its root pair. In dimension six the middle pairing is alternating and carries no first-order condition (§5).
- **Reading, not proved:** the Chern character is the trace of the exponential of the curvature, a class function, so it is a
  face in the sense of the conservation of faces (carrying conjugates the curvature); an object follows a deformation of the
  variety only if that deformation keeps the face of type `(p, p)`, and where the trace map from `Ext²` to the faces is
  injective (semiregularity, Buchweitz and Flenner 2003) that is also enough. The windings of §5 have more `ext²` than faces
  (at least 32 against 28 on a fourfold), so their obstruction has a part no face reads.

## 5b. What the quarter turn fixes: the polarized directions, and a self-dual sign on the two-torsion

(Receipt [`receipts/2026-12-06_quarter_turn/quarter_turn.py`](receipts/2026-12-06_quarter_turn/quarter_turn.py); linear algebra
read by machine, no Lean.)

- **On the directions.** Fourier acts on twists and translations, `W = H¹(O) ⊕ H⁰(T)`, as `J(u, u′) = (−u′, u)` once the
  polarization identifies the two summands, and on the `2g² − g` first-order directions of the derived category,
  `∧²W = H²(O) ⊕ H¹(T) ⊕ H⁰(∧²T)`, as `∧²J`: trace `g`, `g²` directions fixed, `g² − g` flipped (receipt, part 1, `g` = 2 to 6).
  On `H¹(T) = U ⊗ U′` it is the swap, so the `g(g+1)/2` polarized directions are fixed and the `g(g−1)/2` that move `Θ` off type
  `(1,1)` are flipped: 10 and 6 on a fourfold. The other 6 fixed are sums of a gerbe direction and a bivector direction.
- **For an object the quarter turn fixes**, the obstruction along a polarized direction is therefore invariant and the
  obstruction along a direction that moves `Θ` anti-invariant: the two sit in different eigenspaces of `Ext²`. The faces of
  §5a read the second kind. The bundle at `i` follows the ten polarized directions exactly when ten invariant classes on the
  null cone vanish.
- **On the two-torsion** (agent-inferred; signs up to one global sign). The fixed object has `(−1)^*E ≅ E`, with trace
  `τ(p) ∈ {2, 0, −2}` on its fibre at each `p ∈ A[2]`. Fourier identifies the fibre at `p` with `H²(E ⊗ P_p)`, and the holomorphic
  Lefschetz formula at the `2^{2g}` fixed points of `−1` then reads `τ(p) = ± 2^{−g} Σ_q (−1)^{e(p,q)} τ(q)`: `τ` is carried to
  itself by the finite Fourier transform of the Weil pairing. Where every fibre is scalar, `τ/2` is a self-dual sign, and the
  signs of the 256 quadratic forms with polar form `e` (the theta characteristics) are all self-dual, 136 with `+` and 120 with
  `−` (receipt, part 2). The same formula on `End E`, with `ext¹ = 8` and `ext² = 46`, gives `256 − 8e` scalar points, `e` the
  dimension of the part of `Ext²` on which `(−1)^*` acts by `−1`: each such class costs eight non-scalar points.
- **Next.** The fixed object's `τ` decides `e`; the case `e = 0` with a theta characteristic's sign is the one to construct or
  exclude.

## 6. Owners

Lean: `HNN/SpellingAndMeaning` (nine theorems), `Hodge/WindingSelfPairing` (ten), `Hodge/PairPotential` (eight). Atlas:
`hnn.spelling-closes-tokenization-cycles-and-the-rest-is-a-shared-lexicon`,
`hodge.winding-self-pairing-changes-sign-with-half-the-dimension`,
`hodge.pairing-is-a-pair-potential-between-roots`. Receipts as above; the tensors themselves are not committed.
