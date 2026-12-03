//! [definition; the lead, December 1, Brandon's message of 05:43 UTC (foveating mechanisms) and the formal thread's record of that
//! morning §4.3] **The fovea: resolution moved to where the news is.** Beside the contact's fixed foveation at the present (its near field
//! whole, its far sources by the octave of their distance), a second read laid at the place of most coincidence evidence: at an open
//! place `i`, each lag `d` gathers the code her own face gave the places that agree back from `i − 1` (`u_(i−k) = u_(i−k−d)` for
//! `k = 1 … R_d`, a disagreement ending it: the fovea's release, its stop), `E_d = Σ_(k ≤ R_d) code_(i−k)`, and takes its weight `2^(E_d)`
//! in the partition with the hypothesis of no source (weight one). The fovea reads what stands one lag back from the place, `u_(i−d)`,
//! as it advances one place per place written; its read at a place is the shares `f_i(c) = Σ_(d: u_(i−d) = c) w_d / Σ w`, on `2^(−16)`.
//! What the read does to her face is learned, through the read symbol's word: the read `r = rel(Σ_c f_i(c) E(c), 16)` (each symbol it
//! reads through the encoding her face reads that symbol with), the lift `y = rel(K r, 16)` with `K` (`[D][D]` on `2^(−16)`) material
//! founded at zero, and her logits take `z(a) += rel(⟨E(a), y⟩, 16)`; its return `δK[x][y] += rel(δy[x] r[y], 16)`, `δy = rel(Σ_a δz(a)
//! E(a), 16)` (the encodings' covector through this path is held). Its placement is her own coincidences weighed by her own codes, and
//! its map is located by deposition, so it serves a copy, a reversal's mirror and a line's earlier word alike, and no copy is authored.
//!
//! [the lead, December 1 12:40 UTC] Why the word: the map was first `M` `[A][A]`, a table of free rows by the symbol it reads and the
//! symbol it lifts, which the guide's rule on symbols bars (a symbol is a word, never a class index with free rows): what a copy of
//! capitals taught, no lowercase letter's row held, and the line's mix holds the lowercase letters out of every move. Through the word,
//! one map `K` takes every copy her mix shows, whatever its set (the afternoon's record §6.5).
//!
//! Why: on December 1 a premise read (`read-fovea`, the line at 3,000 sections) put 0.84 of a fovea's mass on a long copy's reference
//! symbol where her face put 0.44 to 0.48 on it, and the long copies are where her line loses most as it trains on.

use crate::field::{refuse, release, Result, COVECTOR_BITS, FACE_BITS, MATERIAL_BITS, READ_BITS};

/// The fovea's map over the read symbol's word, `K` `[D][D]` on `2^(−16)`: row `x` the lift's coordinate, column `y` the read's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoveaRows {
    pub alphabet: usize,
    pub width: usize,
    pub k: Vec<i32>,
    /// [the lead, December 2] Whether the fovea's hypotheses take the lags that grow by two (the mirror) beside the held ones: a declared
    /// part, written `mirror` after the fovea's width, only where set.
    pub mirror: bool,
    /// [definition; the lead, December 2, the formal thread's answer on the first item (00:11 UTC)] **The prior relative to her act**: one
    /// log-weight a centre, `π_h` on `2^(−16)` bits, for the mirror centred `(h + 2)/2` places before the first place of her act (`c = 2a − h
    /// − 2`, `a` her act's first place, [`crate::field::Region::acts`]), added to that hypothesis's evidence at every place of the act from
    /// its first, where it stands in the partition with or without agreement. A declared part, written `prior H` after `mirror`, its line
    /// after the map's, founded at zero (the centre at the partition's share of a hypothesis with no agreement, one bit under a held lag's).
    /// Why: at her act's first place no lag and no mirror has agreement yet, the Bayes weighing of the seam's places is right, and nothing
    /// in the coincidences places the fovea on the item a reversal begins with; a place relative to her own act is hers to know (the onset
    /// of her action), and which centre her acts' moves turn about is located by deposition, a store a centre (the afternoon's record
    /// §6.10). The mirror's reading at +1,800 (GUESS_F19): a lowercase reversal's items 4 to 9 cost 0.19 to 1.06 bits a place and its
    /// items 1 to 3 still 3.40, and none of the 96 lowercase moves was written whole, each falling into code text at its first item.
    pub prior: Vec<i32>,
    /// [definition; the lead, December 2, GUESS_F20's miss] **The hypotheses weighed by her state**: each kind of hypothesis (the held
    /// lags, the mirrors, each centre of the prior) adds to its evidence a log-weight read from her own read at the place, `ℓ_k =
    /// rel(⟨a_k, r̂⟩, 24) (+ b_k)`, `a_k` `[D]` on `2^(−24)` and the held lags' and the mirrors' biases on `2^(−16)` bits (a centre's bias is its
    /// `π_h`): the slopes `[(2 + H)][D]`, then the two biases. A declared part, written `weighed` after the prior (or the mirror), its line
    /// after the prior's, founded at zero (every face as it was). Why: a move chooses only the place, and which move she makes is in her
    /// state (the verb her prompt named), not in the coincidences: on GUESS_F20's arm one log-weight a centre over every act fell at every
    /// centre (sums, products, copies and sentences outnumber the reversals), and at a reversal's second item the held lag of the same
    /// agreement stands a bit over the mirror; her read at her act's first place tells a reversal from a copy of the same set on held rows
    /// (0.91 for the lowercase letters, 0.97 to 1.00 for capitals, digits and brackets: `read-act-reads`, `tools/act_read_ruler.py`).
    pub weigh: Vec<i32>,
    /// [definition; the lead, December 2, GUESS_F21's miss] **The fovea's own comparison**: the kinds' log-weights also take the
    /// covector of the fovea's own code of the written symbol, `−log₂ q_f(x)`, `q_f(x) = f(x) + f_∅/A` (its shares, the no-source share
    /// spread over the alphabet): `δ_k = W_k − F_k(x)/q_f(x)` bits a bit, `W_k` the kind's whole share and `F_k(x)` its share on the written
    /// symbol. A declared word, `own` after `weighed`. Why: learning lives on the news, and at the first item of a move on a set her mix
    /// moves her face already writes the reference (0.002 to 0.115 bits a place), so the budget's comparison, which reads the joined face,
    /// credits the place operators only where her face is unsure and charges them wherever they read wrong; on GUESS_F21's arm the
    /// lowercase reversals' first items rose by 0.29 bits. The fovea is a receiver of the passage in its own right, and its own news is a
    /// comparison her face's sureness does not exhaust (a part with its own face and receipt, the record of November 17).
    pub own: bool,
    /// [definition; the lead, December 2, GUESS_F22's reads] **The kinds read the question**: each kind's slopes read, beside her read at the
    /// place, the mean of her reads over the question of the act the place stands in (`q̄`, her reads at the open places strictly between
    /// the question's first place and her act's, zero outside every act): the slopes `[K][2D]`, her read's then the question's. A declared
    /// word, `asked` after `weighed`. Why: at her act's first place her read mixes the move with the set of symbols it moves, so what the
    /// moved sets teach reaches the lowercase letters at a fifth of its gap and offset toward the copies (0.18, −0.91); her reads averaged
    /// over the question keep the move apart, and a fit on capitals, digits and brackets orders every lowercase reversal-copy pair at 0.91 of
    /// its gap (`read-act-reads … question=K`, the lead's read of 04:05 UTC). The question's path back into her reads is held.
    pub asked: bool,
    /// [definition; the lead, December 2, the formal thread's G21 and G26] **The kinds' key reads the question alone**: under `asked`, each
    /// kind's slopes over her read at the place stand at zero and take no covector, so a kind's log-weight is `rel(⟨a′_k, q̄⟩, 24) + b_k`
    /// (zero slopes outside every act, the bias alone). A declared word, `question` after `asked`. Why: her read at the act's place carries
    /// the set of symbols into the kinds' key as it did into the switch's (G10), so the mirror's weight at a lowercase reversal's first
    /// items is turned down; read from the question alone on FWS's mean with no training (`tools/kind_ruler.py`, G21), the lowercase
    /// reversals coded at 1.50 bits a row against 4.70, their items 1 and 2 at 0.52 and 0.25 bits a place with the switch open against
    /// 1.42 and 0.98, and the copies at 6.08 against 12.69.
    pub question_only: bool,
    /// [definition; the lead, December 2, the formal thread's G28 and G29] **The kinds' key reads the question's head**: under `asked`, the
    /// kinds' slopes over the question read the mean of her reads at the question's places before its head ends ([`FoveaRows::head_end`],
    /// G17's change point of her news), while the switch reads the question's whole mean. A declared word, `head` after `asked` (and after
    /// `question` where both stand). Why: a key that serves every set reads where every set's rows converge; the head (`reverse `, `copy `)
    /// is the same text in every set's rows, so her reads there carry the verb and no symbol of the set, where the whole question's mean
    /// mixes the verb with the operand and lets a fit on the moved sets lean on what does not carry to the lowercase letters. Read with no
    /// training on FWS0 under the running switch with the fovea's own comparison at the centres (G29, `tools/kind_ruler.py … head
    /// owncentres`): lowercase reversals 6.43 to 1.64 bits a row and copies 2.36 to 2.11, the expected whole writes over their 64 rows 11.98 to
    /// 24.40, the centres' share at a capital copy's first item 0.228 to 0.015.
    pub head: bool,
    /// [definition; the lead, December 2, the formal thread's G31 to G33] **A source ends at its edge, and an act closes as its line
    /// opened**: inside an act (from her act's first place `a`) the fovea's hypotheses read only the question's operand, the places from the
    /// head's end ([`FoveaRows::head_end`]) to the operand's end read from the act's side ([`FoveaRows::tail_start`]); the run that mapped the
    /// act's first place onto the operand's opposite edge (a held lag that read the head's end at `a`, a mirror or a centre that read the
    /// operand's last place) whose next read would leave the operand reads instead the place before the question (`q − 1`, the line end that
    /// opened it), with its own evidence, as a kind of its own weighed from zero: the close (the last of the kinds, after the centres; its
    /// row in the weighing, no bias, no prior). A declared word, `edged`, after the weighing's. Why: with the switch run along the act and
    /// open, the mirror read on past the operand into the question's head and wrote its template backward (FWR's `x p v n h esreverse …`);
    /// read on FWK0 as a training stream holds its rows, the lowercase reversals' stop coded at 27.2 bits a row as built, 17.4 with the edges
    /// released and 1.1 with the close, the copies' at 15.3, 11.5 and 0.18 (`tools/kind_ruler.py … stop`).
    pub edged: bool,
    /// [definition; the lead, December 2, the formal thread's G51 of 13:32 UTC] **The keys read the head's strand face**: under `head`,
    /// the kinds' key (and the switch's) read, in place of her reads' mean over the question's head, the head's own strand face
    /// `m = Σ_(q ≤ t < s₀) Ĝ(t − q)⁻¹ E(u_t)` ([`crate::field::Constitution::head_face`]): the head's symbols' moment encodings, each
    /// turned back by its ring's phase counted in places from the question's first place, summed; its first `2T` coordinates the
    /// face's real then imaginary parts on `2^(−16)`, the rest zero. The head ends at the span's edge from the tail law where an earlier
    /// act maps, else at the change point of her news. Written `headface` after `head`. Why: her reads carry everything before the
    /// question, so after an earlier record the kinds' log-weights at a lowercase reversal's first item fell 2 to 11 bits and its code
    /// rose 0.646 → 2.188 bits (G50); a template is what recurs across acts, and its strand face depends on its symbols alone
    /// (atlas `tower.level-unit-is-the-epochs-strand-face`).
    pub head_face: bool,
    /// [definition; the lead, December 2, the formal thread's G55 of 14:02 UTC] **The switch's key reads the head's strand face** too:
    /// under `headface`, the switch's slopes read the head's strand face in place of the question's whole mean read. Written `headswitch`
    /// after `headface`. Why: the question's whole mean read carries the operand and what stands before the question, while the switch's
    /// prior at her act's first place is the template's alone; on Z3 the lowercase reversals' first item cost 0.696 bits under ρ 0.096,
    /// where the fovea's own face codes it at 0.057 (G54).
    pub switch_head: bool,
    /// [definition; the lead, December 2, the formal thread's G53 of 13:44 UTC] **A run counted from the span's head edge**: under the
    /// edges, at each place `i` of her act the run that reads the operand from its first place, `s₀ + (i − a)` (the held lag `d₀ = a − s₀`),
    /// stands as a hypothesis of its own kind (after the close's) whatever its agreement, its evidence that agreement and its kind's
    /// log-weight from the kinds' key; it takes the held lag `d₀`'s place among the held lags. Written `headedge` after `edged`. Why: a
    /// reversal's first source place stands a fixed offset from her act (`a − L − 1`), which the centres counted from `a` hold; a copy's
    /// stands a fixed offset from the question's first place (`q + H`), its distance from `a` growing with the operand, so a key that
    /// reads the head alone cannot place it among `a`-counted hypotheses (G51, G52: the lowercase copies' extra over Z, 0.93 of it at the
    /// first item, G53 a).
    pub head_edge: bool,
    /// [definition; the lead, December 2, the formal thread's G61 of 16:07 UTC] **What stands before a passage's first place**: the class of
    /// the boundary chart's opening unit (for text, its line end; [`crate::codec::Codec::opening`]), declared beside the void. An act
    /// closes as its line opened, and a passage's first place opens a line as a line end does, so the close of an act whose question opens
    /// the passage (`q = 0`) reads this class where an act after it reads the place before its question. Written `opening C` after `edged`
    /// (and `headedge`). Why: a plain row's question opens its passage, so no close stood there and her face closed or ran on alone (G59a:
    /// 9 of 64 plain lowercase moves ended their line where 59 of 64 lined ones did).
    pub opening: Option<usize>,
    /// [definition; the lead, December 2, the formal thread's E1 of 22:11 UTC] **A move's first place has a prior at the units' edges**:
    /// a move is located by coincidence, so its first place needs a prior; a move begins at a boundary, so the prior is both edges of the
    /// last units, counted in units (units delimited by [`FoveaRows::opening`]'s class, the chart's opening unit). Inside an act, at every
    /// place, kinds beside the held lags, the mirrors and the centres: `Begin(u)` reads the first place of the `u`-th unit behind and
    /// `End(u)` its last (`u = 1..=UNIT_DEPTH`), each whatever its agreement, its evidence its kind's log-weight alone; and a held lag whose
    /// run's first source place is such an edge (relative to the run's first place) stands under a kind of its own, the run begun at an
    /// edge, while it stands. The unit kinds' slopes read her read at the place (each kind's first `D` slopes), their question slopes
    /// held at zero, where the other kinds keep their key. These read the region's last units wherever they stand, so the operand's filter and the spent source do not reach them.
    /// Written `units` after `headedge`; refused without the opening unit. Why: a worked chain's far runs read their later places at
    /// 0.81 to 0.96 and their first place at 0.12, its second at about 0.2 (U3 at section 600): a held lag is offered only where the place
    /// before agrees, so a run's first place has no hypothesis, and at a line's first place every earlier line's first symbol stands under
    /// one kind.
    pub units: bool,
    /// [definition; the lead, December 2, the formal thread's V1 of 22:20 UTC] **A key: her unit's first place aligned on an earlier
    /// unit's first place**: under the units, a held lag whose source maps the first place of the unit her place stands in onto the
    /// first place of an earlier unit (at any distance, the passage's first place included), and whose places have agreed from her
    /// unit's first place to the place before hers, stands under a kind of its own, after the units' kinds: its read the earlier
    /// unit's next place, its evidence the code of her unit's places so far (the agreement since its first place, the same for every
    /// such run at a place), and its log-weight from her read at the place, as the unit kinds' are. It stands apart from the operand's
    /// filter and the spent source, and from the run begun at an edge (a run that is both is the key's). Content addressing by the
    /// coincidence the passage builds, aligned start to start. Written `keyed` after `units`; refused without them. Why: evaluation is one
    /// step at every grade (carry the line down, find the line whose rule stands in the passage, write its result in place, pass the
    /// overflow up), and a rule standing above her act is read only where its line's first place is aligned with hers: inside an act no
    /// held lag reads the question's head, where the table's lines stand, and the units' edges reach four units back.
    pub keyed: bool,
    /// [definition; the lead, December 2, the formal thread's F1 of 23:47 UTC] **A run slips past a figure's last place**: a unit under
    /// the line is a figure, a run of places between two ground places (the chart's ground, [`FoveaRows::ground`]: for text the word
    /// break). Under the units, where a held run with lag `d + 1` that agreed up to the place before `p` would next read a figure's last
    /// place `s = p − d − 1` (its next place `s + 1` the ground), the run slipped past it, lag `d` reading `s + 1`, stands at `p` under a
    /// kind of its own, its evidence the run's agreement; once written it is the run from there on (at a later place `i` the lag `d` run
    /// that has agreed over `[p, i)` keeps the kind, its evidence both stretches' agreement). Its log-weight is from her read at the place,
    /// as the unit kinds' are, and it stands apart from the operand's filter and the spent source. A run that is a key is the key's; a slip
    /// comes before a run begun at an edge. Written `slip` after `keyed` (or `units`), with `ground G` after `opening C`. Why: on the
    /// worked chains at E1's sixth step with the switch read at each place, 628 of the 1,675 bits left stood on the space after a state's
    /// strand, where the standing run offers the old strand's last digit (the unread strand shrinks by one each step); on 480 drawn chains
    /// the standing run holds that space at 0.000 to 0.004 of the places and the slipped run at 0.992 to 1.000.
    pub slipped: bool,
    /// [definition; the lead, December 3, the formal thread's F2 of December 2 23:45 UTC and its order of December 3 12:16 UTC] **A figure's
    /// edges are addresses**: under the units, inside an act, at each place the first and the last place of the `k`-th figure from the end
    /// of the `u`-th unit behind (`u = 1..=UNIT_DEPTH`, `k = 1..=FIG_DEPTH`; a figure a run of places between two ground places,
    /// [`FoveaRows::ground`]) are hypotheses, each read whatever its agreement, its evidence its log-weight alone (as the units' edges'). The
    /// log-weight is a sum of three grades' terms, the unit's, the figure's and the edge's, `t_u + t_k + t_e` with `t_g = rel(⟨a_g, r̂⟩, 24) +
    /// b_g` (each grade a weighed kind of its own, after the units' edges' kinds: `UNIT_DEPTH + FIG_DEPTH + 2` rows and their biases), so the
    /// grades add and no product of them is tabled (three releases, one a grade, each a section taken once before the sum: the lead,
    /// 12:19 UTC, `agent-inferred` beside the order's one inner product of the summed slopes). A held run whose first source place is one of
    /// its first place's addresses stands under one kind of its own, the run begun at a figure (`FigRun`, its row and bias the weighing's
    /// last), its evidence the run's agreement: the address chooses where a copy starts, and from its second place the copy is a run whose
    /// place before agrees. A key comes first, then a slip, then the run begun at a figure, then the run begun at a unit's edge. Written
    /// `figured` after `keyed` (and `slip`), with `ground G` after `opening C`. Why: on G1's arm at its sixth step (`chain_breaks.py` on the
    /// worked chains' writes) 34 of 48 first departures stood at a digit carried from another line and 11 at a product's first operand, the
    /// strand's digit read from the state line above; her reader offers no hypothesis reading either source (neither is a unit's first or
    /// last place, and the place before agrees with no run), and on 480 drawn chains the operand stands at the last place of the fifth
    /// figure from the end of the line above at 1.000.
    pub figured: bool,
    /// [the lead, December 2, the formal thread's F1] The class of the chart's ground ([`FoveaRows::slipped`], [`FoveaRows::figured`]),
    /// declared beside the opening.
    pub ground: Option<usize>,
    /// [the lead, December 2] The fovea's own comparison reaches the centres of the prior alone (`own-centres` after `weighed`): the held
    /// lags and the mirrors keep the budget's comparison. Why: on GUESS_F22's arm the own comparison at every kind raised the fovea's shares
    /// wherever a hypothesis read the written symbol, and the joined face paid where her face was the better receiver (the code panel 0.14
    /// bits a row, the long copies 4.5); a centre stands only inside an act, where the first item's news is the fovea's.
    pub own_centres: bool,
    /// [definition; the lead, December 2] **Her face and the fovea's meet by their precisions** under the fovea's budget
    /// ([`crate::field::Constitution::meet_terms`]): the joined face is the two receivers' log-pool, each weighed by the inverse of its
    /// own entropy at the place, in place of the budget's learned gate (whose entries stand unread). A declared word, `meet`, last on the
    /// fovea's line. Her covector is `α (m − e_x)`, the kinds' `β Σ_u (m(u) − e_x(u)) F_k(u)/f(u)` ([`FoveaRows::meet_returned`]); the
    /// precisions' own dependence on the faces is held (the formal thread, 05:57 UTC: it pays a receiver for narrowing its face wherever it
    /// already beats the other).
    pub meet: bool,
    /// [definition; the lead, December 2, the formal thread's G8 to G10] **The switched series**: under the fovea's budget her face and the
    /// fovea's own face join as evidence added, `m ∝ p f′`, `f′ = (1 − ρ) u + ρ f` (`u` the uniform face): the fovea's evidence where it
    /// applies, and whether it applies is a switch read from the question, `ρ = σ₂(rel(⟨a′, q̄⟩, 24) + b)` (`q̄` the question's mean read of
    /// the act the place stands in, zero outside every act). `[a′ (D, on 2^(−24)), b (on 2^(−16))]`; a declared part, written `switched`
    /// last on the fovea's line, its line after the weighing's, in place of `meet`. Why: read on FWA's mean with no training, the series
    /// codes the lowercase reversals at 2.8 bits a row and the long copies at 8.7 but costs close-capitals 5 bits, where the fovea is broad
    /// and wrong; a switch fitted by the joint code where she moves, reading the question's mean read alone, opens on the lowercase moves
    /// she never made (ρ 0.66 and 0.84: 3.19 and 3.36 bits a row against her face's 23.9 and 13.5) and shuts on the closes (`read-switch-parts`,
    /// `tools/switch_ruler.py`). Her covector is the meet's own, `m − e_x`; the kinds' and the switch's are [`FoveaRows::switch_returned`]'s.
    pub switch: Vec<i32>,
    /// [definition; the lead, December 2, the formal thread's G18 of 08:02 UTC] **The running switch**: whether the fovea applies is fixed
    /// over an act, so the switch runs along the act by Bayes, unit weight, nothing learned. At the act's first place its log-odds is the
    /// key's, `rel(⟨a′, q̄⟩, 24) + b`; each written place `j` of the act charges it with that place's evidence for the fovea,
    /// `log₂ m_s(x_j)/p(x_j) = log₂ f(x_j) − log₂ Σ_u p(u) f(u)` (`m_s ∝ p f` the series fully open, `p` her own face, `f` the fovea's own
    /// face, `x_j` the written symbol), so a place reads `ρ_i = σ₂(key + rel(Σ_(a ≤ j < i) e_j, 4))` (the evidence on `2^(−20)` bits, its
    /// sum released once a place to the faces' grain); outside every act the bias alone, as before. Where the fovea's shares hold no
    /// symbol the place carries no evidence, as its face is hers. Written `switched running` last on the fovea's line. The switch's key
    /// still takes `π_i − r_i` at every place ([`FoveaRows::switch_returned`]); the evidence's path back into her logits and the kinds is
    /// held (`agent-inferred`: the sum is the act's own record of which receiver it heard, read and never trained, as the formal thread's
    /// "nothing learned" states). Why: on FWS's mean with no training (`tools/switch_ruler.py running=`), the switch held over the act
    /// coded the lowercase reversals at 20.9 bits a row, their items 1 to 3 at 3.26 bits a place and 4 to 6 at 4.21; run along the act
    /// it coded them at 4.70, 1.58 and 0.013, close-capitals 2.22 against 2.20 and the code panel within 0.002 bits a row (G18 a to d).
    pub running: bool,
    /// [definition; the lead, December 2, the formal thread's S1 of 23:34 UTC] **The switch read at each place**: inside an act the
    /// switch's log-odds also takes slopes over her own read at the place, `ℓ_i = rel(⟨a, r̂_i⟩, 24) + rel(⟨a′, q̄⟩, 24) + b` (the key over
    /// the question, and the bias, as before), and the running sum is heard through a gain `g` on `2^(−16)` held in the state: `ρ_i =
    /// σ₂(ℓ_i + rel(g Σ_(a ≤ j < i) e_j, 20))`. The switch's line holds `a` (`D`, on `2^(−24)`) and `g` after its biases; `a` founded at zero
    /// and `g` at one reproduce the line as it stood. `a` takes the switch's covector times her read at the place (`(π_i − r_i) r̂_i`, its path
    /// back into her read held, as the question's is), and `g` takes none. Written `placed` after `switched`. Why: the switch is one
    /// posterior per act where a chain's act holds many segments, so the reader had the far run's first place (its share 0.83 to 0.89) while
    /// the switch stayed shut there (ρ under a half at 88 to 116 of 120 such places) and opened over form, where the joined write cost 0.277
    /// bits a place against her face's 0.209; fitted on the worked world's training rows and read on the held chains at E1's second step
    /// (`s1_switch.py`), a key over her read at the place with no running sum codes them at 5.92 nats a step against 9.53 as built, the
    /// far run's first place at 0.162 bits against 1.072 and the form at 0.187 against 0.288.
    pub placed: bool,
    /// [definition; the lead, December 2, the formal thread's G13] **The switch's own gain**: the key's covariance `P` over `θ = (a′, b)`,
    /// its upper triangle by rows on the key's own grain squared (`θ`'s entries are counts on `2^(−24)` and `2^(−16)`, so `P_ij` is a count
    /// of their product), empty where the key deposits at the line's rate. Where it stands the key leaves the deposit's moments, and each
    /// act a section reads takes one Laplace step ([`FoveaRows::gain_step`]): its information `I` at the key along `x = (q̄/2^24, 1)` joins
    /// the precision, `P ← P − I v vᵀ/(1 + I xᵀv)` (`v = P x`, Sherman–Morrison), and the key moves `θ ← θ − G v/(1 + I xᵀv)` by the act's
    /// covector `G` at its log-odds, so a store told little takes the act's news at a large step and a store told much at a small one (G4's
    /// law on the switch). `P₀` is the founding fit's inverse Hessian of the joint code (`tools/switch_ruler.py found=… gain=…`). Written
    /// `gained` last on the fovea's line, its line after the switch's. Why: at the line's rate `2^(−12)` a key moves too little in an arm
    /// to follow its own evidence (the formal thread, 06:56 UTC), and with the switch run along the act the key's prior at a lowercase
    /// reversal's first item is 0.36 of its first three items' code on FWS's mean (G20).
    pub gain: Vec<i64>,
}

/// [the lead, December 2, the formal thread's G13] **An act's terms for the key's gain** ([`FoveaRows::gain`]): the act's covector at the
/// key's log-odds, `G = Σ_t δsw_t` over its places (on `2^(−24)` nats a nat of log-odds), and the question's mean read it stands on, `q̄`
/// (on `2^(−16)`), in the order the section read its acts.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SwitchRow {
    pub g: i128,
    pub question: Vec<i32>,
}

/// [the lead, December 2] One place's read by the fovea ([`FoveaRows::hypotheses`]): its shares, its top evidence, and each centre of the
/// prior relative to her act standing at the place, `(h, the class it reads, its share on 2^(−16))`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FoveaRead {
    pub shares: Vec<(usize, i64)>,
    pub top: i64,
    pub priors: Vec<(usize, usize, i64)>,
    /// Where the hypotheses are weighed by her state: the held lags' and the mirrors' shares by class (on `2^(−16)`, class order).
    pub kinds: Vec<Vec<(usize, i64)>>,
    /// The kind of the first hypothesis whose evidence is the top (none where the top is held at zero): the budget's gate reads the top
    /// evidence, and that kind's log-weight moves it.
    pub top_kind: Option<usize>,
    /// Where the fovea compares its own face ([`FoveaRows::own`]): each kind's covector of its own code of the place's symbol, on
    /// `2^(−24)` bits a bit (the held lags', the mirrors', each centre's).
    pub own: Vec<i128>,
    /// And its own code of the place's symbol, `−log₂ q_f(x)` on the code's grain (zero where it does not compare its own face): a reading
    /// of the fovea as a receiver.
    pub own_code: i64,
    /// [the formal thread's F2] Each address standing at the place, `(j, the class it reads, its share on 2^(−16))`: its covector goes to
    /// its three grades ([`fig_grades`]).
    pub figs: Vec<(usize, usize, i64)>,
}

/// A hypothesis's kind: a held lag (with its lag), a mirror, a centre of the prior relative to her act, or (the formal thread's E1) a
/// unit's edge `u` units behind: its first place or its last.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Held(usize),
    Mirror,
    Prior(usize),
    Begin(usize),
    End(usize),
    EdgeRun,
    Key,
    Slip,
    /// [the formal thread's F2] An address: the edge `e` of the `k`-th figure from the end of the `u`-th unit behind, `j = ((u − 1)
    /// FIG_DEPTH + k − 1) 2 + e` (`e` 0 the first place, 1 the last).
    Fig(usize),
    /// [the formal thread's F2] A held run begun at a figure's address.
    FigRun,
}

/// [definition; the formal thread's F2, the lead's order of December 3 12:16 UTC] **How many figures from a unit's end an address
/// counts**: six, the figures a state line holds (`D X * m + c`, the operand, the sign, the multiplier, the plus and the carry); past
/// the sixth from the end no address stands.
pub const FIG_DEPTH: usize = 6;

/// [the formal thread's F2] The grades whose terms add into an address's log-weight: a unit's (`UNIT_DEPTH`), a figure's (`FIG_DEPTH`) and
/// an edge's (two).
pub const FIG_GRADES: usize = UNIT_DEPTH + FIG_DEPTH + 2;

/// [the formal thread's F2] The weighed kinds the figures add: the grades and the run begun at a figure.
pub const FIG_KINDS: usize = FIG_GRADES + 1;

/// [the formal thread's F2] The addresses a place reads: each unit's figures' two edges.
pub const FIG_ADDRESSES: usize = 2 * UNIT_DEPTH * FIG_DEPTH;

/// [the formal thread's F2] An address's three grades, `(unit, figure, edge)` as grade indices `0..FIG_GRADES`.
pub fn fig_grades(j: usize) -> [usize; 3] {
    let (e, uk) = (j % 2, j / 2);
    let (u, k) = (uk / FIG_DEPTH, uk % FIG_DEPTH);
    [u, UNIT_DEPTH + k, UNIT_DEPTH + FIG_DEPTH + e]
}

/// The weighed kinds' layout a place's hypotheses are indexed by: the first unit edge's kind, and which of the key, the slip and the
/// figures stand.
#[derive(Clone, Copy, Debug)]
struct Lay {
    ub: usize,
    keyed: bool,
    slipped: bool,
    figs: bool,
}

impl Lay {
    /// [the formal thread's F2] The first grade's kind, after the units' edges.
    fn grade(self, g: usize) -> usize {
        self.ub + 2 * UNIT_DEPTH + g
    }

    /// The run begun at a unit's edge, after the grades where the figures stand.
    fn edge_run(self) -> usize {
        self.ub + 2 * UNIT_DEPTH + if self.figs { FIG_GRADES } else { 0 }
    }
}

/// [the formal thread's E1, 22:16 UTC] The unit kinds: each edge's first and last place `UNIT_DEPTH` units back, and the run begun at an
/// edge (one kind of its own: from a run's second place the fixed read and the run read neighbouring places, and one log-weight cannot
/// open the one and close the other).
pub const UNIT_KINDS: usize = 2 * UNIT_DEPTH + 1;

/// [definition; the formal thread's E1 of 22:11 UTC] **How many units behind a place the edges' prior reaches**: four, the term's own
/// (`u = 1..4`), counted in units and never in places.
pub const UNIT_DEPTH: usize = 4;

/// A kind's index among the weighed kinds: the held lags, the mirrors, the centres and the close and the run from the head edge, then the
/// units' first edges and last edges from `unit_base` ([`FoveaRows::unit_base`]).
/// [the formal thread's F2] Where the figures stand their grades come after the units' edges' kinds and the runs' kinds after them, the
/// run begun at a figure the last; an address has no kind of its own (its three grades take its covector), and it is indexed here by its
/// unit's grade, the kind the top's path names.
fn kind_ix(k: Kind, lay: Lay) -> usize {
    let unit_base = lay.ub;
    match k {
        Kind::Held(_) => 0,
        Kind::Mirror => 1,
        Kind::Prior(h) => 2 + h,
        Kind::Begin(u) => unit_base + u - 1,
        Kind::End(u) => unit_base + UNIT_DEPTH + u - 1,
        Kind::EdgeRun => lay.edge_run(),
        Kind::Key => lay.edge_run() + 1,
        // ([the formal thread's F1] after the key where it stands)
        Kind::Slip => lay.edge_run() + 1 + usize::from(lay.keyed),
        Kind::FigRun => lay.edge_run() + 1 + usize::from(lay.keyed) + usize::from(lay.slipped),
        Kind::Fig(j) => lay.grade(fig_grades(j)[0]),
    }
}

/// [definition; the formal thread's F2] **The figures' addresses behind place `p`**, `marks` the unit marks before the region's end,
/// ascending, `ground` the chart's ground: for `u = 1..=UNIT_DEPTH` the `u`-th unit behind (as [`unit_edges`] reads it), its figures (the
/// maximal runs of places in it that are not the ground) counted from its end, `k = 1..=FIG_DEPTH`, and each figure's first place then
/// its last, `(read place, address j)` in the order `u`, `k`, `e`.
fn fig_addresses(classes: &[usize], marks: &[usize], p: usize, ground: usize) -> Vec<(usize, usize)> {
    let n = marks.partition_point(|&m| m < p);
    let mut out = Vec::new();
    for u in 1..=UNIT_DEPTH.min(n) {
        let close = marks[n - u];
        let open = if n > u { marks[n - u - 1] + 1 } else { 0 };
        let (mut q, mut k) = (close, 0);
        while q > open && k < FIG_DEPTH {
            // the figure's last place: the nearest place before `q` that is not the ground
            while q > open && classes[q - 1] == ground {
                q -= 1;
            }
            if q == open {
                break;
            }
            let last = q - 1;
            while q > open && classes[q - 1] != ground {
                q -= 1;
            }
            let base = ((u - 1) * FIG_DEPTH + k) * 2;
            out.push((q, base));
            out.push((last, base + 1));
            k += 1;
        }
    }
    out
}

/// [definition; the formal thread's E1] **The edges of the units behind place `p`**, `marks` the places of the unit mark before the
/// region's end, ascending: for `u = 1..=UNIT_DEPTH` the first place of the `u`-th unit behind (`Begin(u)`, the place after the mark
/// before it, the passage's first where none stands) and its last (`End(u)`, the place before its closing mark), each where the unit
/// holds a place.
fn unit_edges(marks: &[usize], p: usize) -> Vec<(usize, Kind)> {
    let n = marks.partition_point(|&m| m < p);
    let mut out = Vec::with_capacity(2 * UNIT_DEPTH);
    for u in 1..=UNIT_DEPTH.min(n) {
        let close = marks[n - u];
        let open = if n > u { marks[n - u - 1] + 1 } else { 0 };
        if open < close {
            out.push((open, Kind::Begin(u)));
            out.push((close - 1, Kind::End(u)));
        }
    }
    out
}

/// [the lead, December 2, the formal thread's G61] The read place of a close at a question that opens the passage: no place of the passage,
/// the boundary chart's opening unit ([`FoveaRows::opening`]); a hypothesis reading it reads that class, and its source has no place
/// before it.
pub const OPENING_AT: usize = usize::MAX;

impl FoveaRows {
    /// The class a hypothesis reading `at` reads: the passage's symbol there, or the opening unit's class at [`OPENING_AT`].
    pub fn class_read(classes: &[usize], opening: Option<usize>, at: usize) -> usize {
        if at == OPENING_AT { opening.unwrap_or(0) } else { classes[at] }
    }

    /// Founded at zero: every face is the field's before it, bit for bit.
    pub fn founded(alphabet: usize, width: usize) -> Self {
        Self { alphabet, width, k: vec![0; width * width], mirror: false, prior: Vec::new(), weigh: Vec::new(), own: false, asked: false, question_only: false, head: false, edged: false, head_face: false, switch_head: false, head_edge: false, opening: None, units: false, keyed: false, slipped: false, figured: false, ground: None, own_centres: false, meet: false, switch: Vec::new(), running: false, placed: false, gain: Vec::new() }
    }

    /// The kinds of hypothesis her state weighs: the held lags, the mirrors and each centre of the prior.
    pub fn kinds(&self) -> usize {
        self.unit_base() + if self.units { UNIT_KINDS } else { 0 } + usize::from(self.keyed) + usize::from(self.slipped) + if self.figured { FIG_KINDS } else { 0 }
    }

    /// [the formal thread's F2] The first grade's kind where the figures stand ([`FoveaRows::figured`]): after the units' edges'.
    pub fn grade_base(&self) -> Option<usize> {
        self.figured.then(|| self.unit_base() + 2 * UNIT_DEPTH)
    }

    fn lay(&self) -> Lay {
        Lay { ub: self.unit_base(), keyed: self.keyed, slipped: self.slipped, figs: self.figured }
    }

    /// The index of the first unit edge's kind ([`FoveaRows::units`]): after the held lags, the mirrors, the centres, the close and the run
    /// from the head edge.
    pub fn unit_base(&self) -> usize {
        2 + self.prior.len() + usize::from(self.edged) + usize::from(self.head_edge)
    }

    /// The weighing's biases after the kinds' rows: the held lags', the mirrors', the run from the head edge's, then each unit edge's.
    pub fn bias_count(&self) -> usize {
        2 + usize::from(self.head_edge) + if self.units { UNIT_KINDS } else { 0 } + usize::from(self.keyed) + usize::from(self.slipped) + if self.figured { FIG_KINDS } else { 0 }
    }

    /// The hypotheses weighed by her state laid at zero ([`FoveaRows::weigh`]). Refused without the mirror, or where they are weighed
    /// already.
    pub fn with_weigh(&self) -> Result<Self> {
        if !self.mirror || !self.weigh.is_empty() {
            return refuse("hypotheses weighed by her state on a fovea with no mirror, or weighed already");
        }
        let mut out = self.clone();
        out.weigh = vec![0; self.kinds() * self.width + 2];
        Ok(out)
    }

    /// A kind's slopes' width: her read's, and the question's beside it where the kinds read the question ([`FoveaRows::asked`]).
    pub fn slope_width(&self) -> usize {
        if self.asked { 2 * self.width } else { self.width }
    }

    /// The hypotheses weighed by her state with their slopes widened to read the question at zero ([`FoveaRows::asked`]), and the map
    /// from each new entry of the weighing to the old one it carries (none where founded). Refused where unweighed or asked already.
    pub fn with_asked(&self) -> Result<(Self, Vec<Option<usize>>)> {
        if self.weigh.is_empty() || self.asked {
            return refuse("a question read on a fovea whose hypotheses are not weighed, or read already");
        }
        let (k, dw) = (self.kinds(), self.width);
        let mut out = self.clone();
        out.asked = true;
        let mut from = Vec::with_capacity(k * 2 * dw + 2);
        for kk in 0..k {
            from.extend((0..dw).map(|j| Some(kk * dw + j)));
            from.extend(std::iter::repeat_n(None, dw));
        }
        from.extend([Some(k * dw), Some(k * dw + 1)]);
        out.weigh = from.iter().map(|o| o.map_or(0, |i| self.weigh[i])).collect();
        Ok((out, from))
    }

    /// [the lead, December 2, the formal thread's G33] The act's edges laid on a weighed fovea ([`FoveaRows::edged`]): the close's row of
    /// slopes after the kinds' at zero, and the map from each new entry of the weighing to the old one it carries. Refused where unweighed or
    /// edged already.
    pub fn with_edged(&self) -> Result<(Self, Vec<Option<usize>>)> {
        if self.weigh.is_empty() || self.edged {
            return refuse("a fovea's edges on hypotheses that are not weighed, or edged already");
        }
        let (k, sw) = (self.kinds(), self.slope_width());
        let mut out = self.clone();
        out.edged = true;
        let mut from: Vec<Option<usize>> = (0..k * sw).map(Some).collect();
        from.extend(std::iter::repeat_n(None, sw));
        from.extend([Some(k * sw), Some(k * sw + 1)]);
        out.weigh = from.iter().map(|o| o.map_or(0, |i| self.weigh[i])).collect();
        Ok((out, from))
    }

    /// [the lead, December 2, the formal thread's G53] The run from the head edge laid at zero ([`FoveaRows::head_edge`]): a kind's row more
    /// in the weighing, after the close's. Refused where the edges do not stand, or where it stands already.
    pub fn with_head_edge(&self) -> Result<(Self, Vec<Option<usize>>)> {
        if !self.edged || self.head_edge {
            return refuse("a run from the head edge where the edges do not stand, or where it stands already");
        }
        let (k, sw) = (self.kinds(), self.slope_width());
        let mut out = self.clone();
        out.head_edge = true;
        let mut from: Vec<Option<usize>> = (0..k * sw).map(Some).collect();
        from.extend(std::iter::repeat_n(None, sw));
        from.extend([Some(k * sw), Some(k * sw + 1), None]);
        out.weigh = from.iter().map(|o| o.map_or(0, |i| self.weigh[i])).collect();
        Ok((out, from))
    }

    /// [the lead, December 2, the formal thread's E1] The units' edges laid at zero ([`FoveaRows::units`]): `2 · UNIT_DEPTH` kinds' rows
    /// more in the weighing and their biases after the others'. Refused where the edges do not stand, where no opening unit is declared,
    /// or where they stand already.
    pub fn with_units(&self) -> Result<(Self, Vec<Option<usize>>)> {
        if !self.edged || self.opening.is_none() || self.units || self.weigh.is_empty() {
            return refuse("the units' edges where the acts' edges do not stand, no opening unit is declared, or they stand already");
        }
        let (k, sw, b) = (self.kinds(), self.slope_width(), self.bias_count());
        let mut out = self.clone();
        out.units = true;
        let mut from: Vec<Option<usize>> = (0..k * sw).map(Some).collect();
        from.extend(std::iter::repeat_n(None, UNIT_KINDS * sw));
        from.extend((0..b).map(|j| Some(k * sw + j)));
        from.extend(std::iter::repeat_n(None, UNIT_KINDS));
        out.weigh = from.iter().map(|o| o.map_or(0, |i| self.weigh[i])).collect();
        Ok((out, from))
    }

    /// [the lead, December 2, the formal thread's V1] The key laid at zero ([`FoveaRows::keyed`]): a kind's row more in the weighing after
    /// the units', and its bias after theirs. Refused where the units do not stand, or where it stands already.
    pub fn with_key(&self) -> Result<(Self, Vec<Option<usize>>)> {
        if !self.units || self.keyed || self.slipped || self.figured || self.weigh.is_empty() {
            return refuse("a key where the units' edges do not stand, where it stands already, or after the slip or the figures");
        }
        let (k, sw, b) = (self.kinds(), self.slope_width(), self.bias_count());
        let mut out = self.clone();
        out.keyed = true;
        let mut from: Vec<Option<usize>> = (0..k * sw).map(Some).collect();
        from.extend(std::iter::repeat_n(None, sw));
        from.extend((0..b).map(|j| Some(k * sw + j)));
        from.push(None);
        out.weigh = from.iter().map(|o| o.map_or(0, |i| self.weigh[i])).collect();
        Ok((out, from))
    }

    /// [the lead, December 3, the formal thread's F2] The figures laid at zero ([`FoveaRows::figured`]), the chart's ground `ground` declared
    /// (or the slip's where it stands): the grades' rows and biases after the units' edges' (before the run begun at an edge's), the run begun
    /// at a figure's row and bias the last. Refused where the units do not stand, where they stand already, or a ground that is no class, is
    /// the opening or differs from the slip's.
    pub fn with_figured(&self, ground: usize) -> Result<(Self, Vec<Option<usize>>)> {
        if !self.units || self.figured || self.weigh.is_empty() || ground >= self.alphabet || Some(ground) == self.opening || self.ground.is_some_and(|g| g != ground) {
            return refuse("figures where the units' edges do not stand, where they stand already, or a ground that is no class, is the opening or is not the slip's");
        }
        let (k, sw, b) = (self.kinds(), self.slope_width(), self.bias_count());
        let lay = self.lay();
        // the rows before the run begun at an edge's, the grades', the rest, the run begun at a figure's
        let er = lay.edge_run();
        let mut from: Vec<Option<usize>> = (0..er * sw).map(Some).collect();
        from.extend(std::iter::repeat_n(None, FIG_GRADES * sw));
        from.extend((er * sw..k * sw).map(Some));
        from.extend(std::iter::repeat_n(None, sw));
        // the biases likewise: the run begun at an edge's bias is the unit kinds' (`2 + headedge + 2 UNIT_DEPTH`)
        let eb = 2 + usize::from(self.head_edge) + 2 * UNIT_DEPTH;
        from.extend((0..eb).map(|j| Some(k * sw + j)));
        from.extend(std::iter::repeat_n(None, FIG_GRADES));
        from.extend((eb..b).map(|j| Some(k * sw + j)));
        from.push(None);
        let mut out = self.clone();
        out.figured = true;
        out.ground = Some(ground);
        out.weigh = from.iter().map(|o| o.map_or(0, |i| self.weigh[i])).collect();
        Ok((out, from))
    }

    /// [the lead, December 2, the formal thread's F1] The slip laid at zero ([`FoveaRows::slipped`]), the chart's ground `ground` declared: a
    /// kind's row more in the weighing after the units' (and the key's), and its bias after theirs. Refused where the units do not stand, or
    /// where it stands already.
    pub fn with_slip(&self, ground: usize) -> Result<(Self, Vec<Option<usize>>)> {
        if !self.units || self.slipped || self.figured || self.weigh.is_empty() || ground >= self.alphabet || Some(ground) == self.opening {
            return refuse("a slip where the units' edges do not stand, where it or the figures stand already, or a ground that is no class or is the opening");
        }
        let (k, sw, b) = (self.kinds(), self.slope_width(), self.bias_count());
        let mut out = self.clone();
        out.slipped = true;
        out.ground = Some(ground);
        let mut from: Vec<Option<usize>> = (0..k * sw).map(Some).collect();
        from.extend(std::iter::repeat_n(None, sw));
        from.extend((0..b).map(|j| Some(k * sw + j)));
        from.push(None);
        out.weigh = from.iter().map(|o| o.map_or(0, |i| self.weigh[i])).collect();
        Ok((out, from))
    }

    /// [definition; the lead, December 2, the formal thread's G17 and G28] **Where a question's head ends**: over the question's places `q + 1`
    /// to `a − 1` (`q` its first place, `a` her act's), the split into two runs whose mean news most separates as a rise (`codes[t]` her face's
    /// code of each written symbol on `2^(−20)` bits; the separation `n1 n2 (m2 − m1)²/n` with `m2 > m1`, compared as rationals, each
    /// difference read at half the code's places so the square stays in its word): the first place of the later run, the operand's,
    /// and `0` where no split rises (the head then reads nothing). The landmark law applied to her news, the place where the template she
    /// codes cheaply gives way to the operand's symbols.
    pub fn head_end(codes: &[i64], q: usize, a: usize) -> usize {
        let places: Vec<i128> = (q + 1..a.min(codes.len())).map(|t| i128::from(codes[t])).collect();
        Self::rise_split(&places).map_or(0, |k| q + 1 + k)
    }

    /// [measurement; the lead, December 2, the formal thread's G31] **Where a question's operand ends**, read from the act's side: the same
    /// split over the question's places taken from `a − 1` back to `q + 1`, the first place of the template that follows the operand (the
    /// operand's end), and `a` where no split rises.
    pub fn tail_start(codes: &[i64], q: usize, a: usize) -> usize {
        let places: Vec<i128> = (q + 1..a.min(codes.len())).rev().map(|t| i128::from(codes[t])).collect();
        Self::rise_split(&places).map_or(a, |k| a.min(codes.len()) - k)
    }

    /// [definition; the lead, December 2, the formal thread's tail law of 09:49 UTC] **An act's operand read off an earlier act of the same
    /// template**: a move maps a unit onto a unit, so an earlier act whose answer is known shows both ends of its own operand. Over the acts
    /// before act `k` (latest first), a run that agrees over the earlier act's whole answer (its places before its line end), reading inside
    /// that act's question: a held lag `d` (`u_j = u_(j−d)`) or a mirror about `c` (`u_j = u_(c−j)`), the first found; its source
    /// `[s0′, s1′)` gives the head `H = s0′ − q′` and the tail `L = a′ − s1′`, and where act `k`'s question's first `H` places and last `L`
    /// equal that act's, act `k`'s operand is `[q + H, a − L)`. None where no earlier act maps whole or the templates disagree (the news
    /// change points then stand: [`FoveaRows::head_end`], [`FoveaRows::tail_start`]). It reads places, never a class's meaning.
    pub fn span_by_earlier_act(classes: &[usize], acts: &[(usize, usize, usize)], k: usize) -> Option<(usize, usize)> {
        let &(q, a, _) = acts.get(k)?;
        for &(q2, a2, b2) in acts[..k].iter().rev() {
            // the earlier answer's places before its line end
            let last = b2.min(classes.len()).checked_sub(1)?;
            if last <= a2 || a2 <= q2 {
                continue;
            }
            let answer = a2..last;
            let inside = |p: usize| q2 <= p && p < a2;
            let mut source: Option<(usize, usize)> = None;
            for d in 1..=a2 - q2 {
                if answer.clone().all(|j| j >= d && inside(j - d) && classes[j] == classes[j - d]) {
                    source = Some((a2 - d, last - d));
                    break;
                }
            }
            if source.is_none() {
                for c in a2..2 * a2 {
                    if answer.clone().all(|j| c >= j && inside(c - j) && classes[j] == classes[c - j]) {
                        source = Some((c + 1 - last, c - a2 + 1));
                        break;
                    }
                }
            }
            let Some((s0, s1)) = source else { continue };
            let (h, l) = (s0.checked_sub(q2)?, a2.checked_sub(s1)?);
            if q + h >= a || l > a - q || q + h > a - l {
                continue;
            }
            let head_agrees = (0..h).all(|p| classes.get(q + p) == classes.get(q2 + p));
            let tail_agrees = (1..=l).all(|p| classes.get(a - p) == classes.get(a2 - p));
            if head_agrees && tail_agrees {
                return Some((q + h, a - l));
            }
        }
        None
    }

    /// The split of a run of codes into two runs whose mean news most separates as a rise: the left run's length, none where no split rises.
    fn rise_split(places: &[i128]) -> Option<usize> {
        let total: i128 = places.iter().sum();
        let n = places.len() as i128;
        let mut best = (0i128, 1i128, None);
        let mut left = 0i128;
        for k in 1..places.len() {
            left += places[k - 1];
            let (n1, n2) = (k as i128, n - k as i128);
            let diff = (total - left) * n1 - left * n2;
            if diff <= 0 {
                continue;
            }
            // (the difference read at half the code's places, so its square stays in its word)
            let (num, den) = ((diff >> (READ_BITS / 2)) * (diff >> (READ_BITS / 2)), n * n1 * n2);
            if num * best.1 > best.0 * den {
                best = (num, den, Some(k));
            }
        }
        best.2
    }

    /// [the lead, December 2] **The question's mean read**: her reads at the open places strictly between the question's first place `q`
    /// and her act's `a`, summed and divided to the nearest (`[D]` on `2^(−16)`; zeros where the question holds no such place).
    pub fn question_mean(reads: &[Vec<i32>], q: usize, a: usize, width: usize) -> Vec<i32> {
        let places = (q + 1..a).filter(|&p| p < reads.len()).count() as i128;
        (0..width)
            .map(|j| if places == 0 { 0 } else { crate::field::div_nearest((q + 1..a).filter(|&p| p < reads.len()).map(|p| i128::from(reads[p][j])).sum(), places) as i32 })
            .collect()
    }

    /// Each kind's log-weight at a place from her read there, on `2^(−16)` bits: `rel(⟨a_k, r̂⟩, 24)`, with the held lags' and the mirrors'
    /// biases (a centre's bias is its `π_h`, added apart), and where the kinds read the question, `⟨a'_k, q̄⟩` in the same release (`q̄`
    /// zero where `None`). Zeros where the hypotheses are not weighed.
    pub fn kind_terms(&self, read: &[i32], question: Option<&[i32]>) -> Vec<i64> {
        let (k, w) = (self.kinds(), self.slope_width());
        if self.weigh.is_empty() {
            return vec![0; k];
        }
        let dw = self.width;
        (0..k)
            .map(|kk| {
                let row = &self.weigh[kk * w..(kk + 1) * w];
                let mut sum: i128 = row[..dw].iter().zip(read).map(|(&a, &r)| i128::from(a) * i128::from(r)).sum();
                if let (true, Some(q)) = (self.asked, question) {
                    sum += row[dw..].iter().zip(q).map(|(&a, &r)| i128::from(a) * i128::from(r)).sum::<i128>();
                }
                // the run from the head edge carries its bias after the two ([`FoveaRows::head_edge`]), and each unit edge its own after it
                let ub = self.unit_base();
                let bias = if kk < 2 {
                    i64::from(self.weigh[k * w + kk])
                } else if self.head_edge && kk + 1 == ub {
                    i64::from(self.weigh[k * w + 2])
                } else if self.units && kk >= ub {
                    i64::from(self.weigh[k * w + 2 + usize::from(self.head_edge) + kk - ub])
                } else {
                    0
                };
                release(sum, MATERIAL_BITS) as i64 + bias
            })
            .collect()
    }

    /// The prior relative to her act laid at zero, `count` centres ([`FoveaRows::prior`]). Refused without the mirror (the prior's
    /// hypotheses are mirrors) or where it holds one already.
    pub fn with_prior(&self, count: usize) -> Result<Self> {
        if !self.mirror || !self.prior.is_empty() || count == 0 {
            return refuse("a prior relative to her act on a fovea with no mirror, one that holds a prior, or of no centre");
        }
        let mut out = self.clone();
        out.prior = vec![0; count];
        Ok(out)
    }

    /// The fovea's entries in the material: its map's, then its prior's.
    pub fn len(&self) -> usize {
        self.k.len() + self.prior.len() + self.weigh.len() + self.switch.len()
    }

    /// The switch's log-odds at a place from the question's mean read there (`None` outside every act), on `2^(−16)` bits.
    pub fn switch_logit(&self, question: Option<&[i32]>) -> i64 {
        let dw = self.width;
        let nb = self.switch_biases();
        if nb != 1 && nb != 2 {
            return 0;
        }
        let slope = question.map_or(0, |q| release(self.switch[..dw].iter().zip(q).map(|(&a, &r)| i128::from(a) * i128::from(r)).sum(), MATERIAL_BITS) as i64);
        // [the lead, December 2, the formal thread's G22] where the bias is split, the act's own inside every act, the other alone outside
        let bias = if question.is_none() && nb == 2 { self.switch[dw + 1] } else { self.switch[dw] };
        slope + i64::from(bias)
    }

    /// The switch's biases: one, or two where split (the act's, then the one outside every act); none where no switch stands.
    pub fn switch_biases(&self) -> usize {
        match (self.switch.is_empty(), self.placed) {
            (true, _) => 0,
            (false, false) => self.switch.len().saturating_sub(self.width),
            (false, true) => self.switch.len().saturating_sub(2 * self.width + 1),
        }
    }

    /// [the formal thread's S1] The switch's term from her read at a place inside an act ([`FoveaRows::placed`]): `rel(⟨a, r̂⟩, 24)` on
    /// `2^(−16)` bits, zero where the switch is not read at each place.
    pub fn switch_read(&self, read: &[i32]) -> i64 {
        if !self.placed {
            return 0;
        }
        let a0 = self.width + self.switch_biases();
        release(self.switch[a0..a0 + self.width].iter().zip(read).map(|(&a, &r)| i128::from(a) * i128::from(r)).sum(), MATERIAL_BITS) as i64
    }

    /// [the formal thread's S1] The gain through which the running sum is heard, on `2^(−16)` ([`FoveaRows::placed`]; one where the switch is
    /// not read at each place).
    pub fn run_gain(&self) -> i64 {
        if self.placed { self.switch.last().map_or(0, |&g| i64::from(g)) } else { 1 << FACE_BITS }
    }

    /// [the formal thread's S1] The switch read at each place laid in ([`FoveaRows::placed`]): her read's slopes at zero and the running
    /// sum's gain at one after the biases, and the map from each new entry of the switch to the old one it carries. Refused with no switch,
    /// or where it stands already.
    pub fn with_placed(&self) -> Result<(Self, Vec<Option<usize>>)> {
        if self.switch.is_empty() || self.placed {
            return refuse("a switch read at each place where no switch stands, or where it stands already");
        }
        let mut out = self.clone();
        out.placed = true;
        out.switch.extend(std::iter::repeat_n(0, self.width));
        out.switch.push(1 << FACE_BITS);
        let from: Vec<Option<usize>> = (0..self.switch.len()).map(Some).chain(std::iter::repeat_n(None, self.width + 1)).collect();
        Ok((out, from))
    }

    /// [the lead, December 2] The weighing's entries that take no covector where the kinds' key reads the question alone (each kind's
    /// slopes over her read), as offsets into the weighing.
    pub fn held_read_slopes(&self) -> Vec<std::ops::Range<usize>> {
        if !(self.question_only && self.asked) || self.weigh.is_empty() {
            return Vec::new();
        }
        let w = self.slope_width();
        // [the formal thread's E1] the unit kinds read her read at the place, and their question's slopes are the ones held
        let ub = self.unit_base();
        (0..self.kinds()).map(|k| if self.units && k >= ub { k * w + self.width..(k + 1) * w } else { k * w..k * w + self.width }).collect()
    }

    /// The entries of the key's gain, the upper triangle of a square of `D + 1`.
    pub fn gain_len(&self) -> usize {
        let n = self.width + 1;
        n * (n + 1) / 2
    }

    /// [definition; the lead, December 2, the formal thread's G13 as fixed for G22 at 08:18 UTC] **One act's Laplace step on the key**
    /// ([`FoveaRows::gain`]): `x = (q̄/2^24, 1)` the act's direction on the log-odds' grain, `v = P x`, `V = xᵀ v` (counts of the log-odds'
    /// grain squared), `g = Σ_t δsw_t` the act's covector at its log-odds (bits of code a bit of log-odds, on `2^(−24)`), and its
    /// information the covector squared, `I = ln 2 · g²` (the act's regime is a hidden label, so its Fisher information is its expected
    /// squared score: `ρ₀(1 − ρ₀)` where acts reveal it, less where they do not; never negative, zero on an act that left the switch where
    /// it was): `d = 1 + I V 2^(−32)`, `P ← P − I v vᵀ 2^(−32)/d` and `θ ← θ − g 2^(−16) v/d`, each entry released once to its count. In
    /// the passage's order, one act at a time. `ln 2` enters once, in `I` (in bits of code and log-odds the covector carries none and the
    /// curvature one, as a Bernoulli's `ln 2 ρ(1 − ρ)`). Refused where an entry outgrows its word.
    pub fn gain_step(&mut self, g: i128, question: &[i32], ln2: i128) -> Result<()> {
        let n = self.width + 1;
        if self.gain.len() != self.gain_len() || self.switch_biases() != 2 || question.len() != self.width {
            return refuse("a key's gain step on a fovea with no gain or split bias, or a question of another width");
        }
        let at = |i: usize, j: usize| -> usize {
            let (i, j) = if i <= j { (i, j) } else { (j, i) };
            i * (2 * n - i + 1) / 2 + (j - i)
        };
        let p = |i: usize, j: usize| -> i128 { i128::from(self.gain[at(i, j)]) };
        let carrier = || crate::field::TowerError::Refused("a key's gain step that outgrew its carrier");
        // v = P x, x = (q/2^24, 1)
        let v: Vec<i128> = (0..n)
            .map(|i| -> Result<i128> {
                let mut acc = 0i128;
                for (j, &qj) in question.iter().enumerate() {
                    acc = acc.checked_add(p(i, j).checked_mul(i128::from(qj)).ok_or_else(carrier)?).ok_or_else(carrier)?;
                }
                Ok(release(acc, MATERIAL_BITS) + p(i, self.width))
            })
            .collect::<Result<_>>()?;
        let mut xv = 0i128;
        for (j, &qj) in question.iter().enumerate() {
            xv = xv.checked_add(v[j].checked_mul(i128::from(qj)).ok_or_else(carrier)?).ok_or_else(carrier)?;
        }
        let big_v = release(xv, MATERIAL_BITS) + v[self.width];
        // I = ln 2 g² on 2^-48 (g² on 2^-48, ln 2 on 2^-30 released once)
        let k48 = release(ln2.checked_mul(g.checked_mul(g).ok_or_else(carrier)?).ok_or_else(carrier)?, crate::field::LN2_BITS);
        // (the information's grain, the covector's squared; the precision's, the log-odds' squared)
        let (info_bits, d_bits) = (2 * COVECTOR_BITS, 2 * FACE_BITS);
        // d on 2^-32: 2^32 + I V
        let d32 = (1i128 << d_bits) + release(k48.checked_mul(big_v).ok_or_else(carrier)?, info_bits);
        if d32 <= 0 {
            return refuse("a key's gain step whose precision did not grow");
        }
        // P_ij -= u_i v_j / d32 with u_i = I v_i; theta_i -= g v_i / (2^8 d32)
        for i in 0..n {
            let u = release(v[i].checked_mul(k48).ok_or_else(carrier)?, info_bits);
            for j in i..n {
                let dp = crate::field::div_nearest(u.checked_mul(v[j]).ok_or_else(carrier)?, d32);
                let slot = &mut self.gain[at(i, j)];
                *slot = i64::try_from(i128::from(*slot) - dp).map_err(|_| carrier())?;
            }
            let dt = crate::field::div_nearest(v[i].checked_mul(g).ok_or_else(carrier)?, d32 << (COVECTOR_BITS + FACE_BITS - d_bits));
            self.switch[i] = i32::try_from(i128::from(self.switch[i]) - dt).map_err(|_| carrier())?;
        }
        Ok(())
    }

    /// Whether it holds no entry (never, for a founded fovea).
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The parafovea's map `K₂` laid after `K` at zero: every face as it was, bit for bit. Refused where it previews already.
    pub fn with_preview(&self) -> Result<Self> {
        if self.previews() {
            return refuse("a fovea that previews already");
        }
        let mut out = self.clone();
        out.k.resize(2 * self.width * self.width, 0);
        Ok(out)
    }

    /// The text: `fovea A D[ mirror][ prior H][ weighed]`, then the map's line, the prior's and the weighing's.
    pub fn to_text(&self) -> String {
        let prior = if self.prior.is_empty() { String::new() } else { format!(" prior {}", self.prior.len()) };
        let weighed = if self.weigh.is_empty() {
            String::new()
        } else {
            format!(" weighed{}{}{}{}{}{}{}{}{}{}{}", if self.asked { " asked" } else { "" }, if self.question_only { " question" } else { "" }, if self.head { if self.head_face { if self.switch_head { " head headface headswitch" } else { " head headface" } } else { " head" } } else { "" }, if self.own { " own" } else { "" }, if self.own_centres { " own-centres" } else { "" }, if self.edged { match (self.head_edge, self.units) { (true, true) => " edged headedge units", (true, false) => " edged headedge", (false, true) => " edged units", (false, false) => " edged" } } else { "" }, if self.keyed { " keyed" } else { "" }, if self.slipped { " slip" } else { "" }, if self.figured { " figured" } else { "" }, self.opening.filter(|_| self.edged).map_or(String::new(), |o| format!(" opening {o}")), self.ground.filter(|_| self.slipped || self.figured).map_or(String::new(), |g| format!(" ground {g}")))
        };
        let line = |v: &[i32]| v.iter().map(i32::to_string).collect::<Vec<_>>().join(" ");
        let after = if self.prior.is_empty() { String::new() } else { format!("{}\n", line(&self.prior)) };
        let weigh = if self.weigh.is_empty() { String::new() } else { format!("{}\n", line(&self.weigh)) };
        let switch = if self.switch.is_empty() { String::new() } else { format!("{}\n", line(&self.switch)) };
        let gain = if self.gain.is_empty() { String::new() } else { format!("{}\n", self.gain.iter().map(i64::to_string).collect::<Vec<_>>().join(" ")) };
        let sw = if self.switch.is_empty() {
            String::new()
        } else {
            format!(" switched{}{}{}", if self.placed { " placed" } else { "" }, if self.running { " running" } else { "" }, if self.gain.is_empty() { "" } else { " gained" })
        };
        format!("fovea {} {}{}{}{}{}{}\n{}\n{}{}{}{}", self.alphabet, self.width, if self.mirror { " mirror" } else { "" }, prior, weighed, if self.meet { " meet" } else { "" }, sw, line(&self.k), after, weigh, switch, gain)
    }

    /// The fovea's shares at place `i` from the places' classes and the code her face gave each place's symbol (on `2^(−20)` bits,
    /// `codes[t]` at place `t`): `(class, share on 2^(−16))`, each class once, the classes in order of first meeting.
    pub fn shares(exponential: &crate::field::Exponential, classes: &[usize], codes: &[i64], i: usize) -> Vec<(usize, i64)> {
        Self::shares_and_evidence(exponential, classes, codes, i, None, false).0
    }

    /// [`FoveaRows::shares`] with the fovea's own evidence at the place: its top lag's `E_d` on `2^(−16)` bits (zero where no lag
    /// agrees), which the fovea's budget reads ([`crate::field::heard::HeardJoin::Fovea`]).
    ///
    /// [the lead, December 1 18:10 UTC] With `preview` (the alphabet `A`), each lag `d ≥ 2` also reads the source's next place,
    /// `u_(i−d+1)`, at its weight over the same total: the parafovea. Its shares follow the read's, each class offset by `A`. Why: at a
    /// copy's end the fovea's read is the source's space either way, and only the source's next place (an item, or the `=` that closes it)
    /// tells a copy that goes on from one that ends; on the line her long copies' cost stood in the band where her mix's copies end (items
    /// 7 to 12), and her writes closed there even with the fovea's evidence weighed at one bit of logit a bit (GUESS_F15).
    pub fn shares_and_evidence(exponential: &crate::field::Exponential, classes: &[usize], codes: &[i64], i: usize, preview: Option<usize>, mirror: bool) -> (Vec<(usize, i64)>, i64) {
        let read = Self::hypotheses(exponential, classes, codes, i, preview, mirror, None, &[], &[]);
        (read.shares, read.top)
    }

    /// [`FoveaRows::shares_and_evidence`] with the prior relative to her act ([`FoveaRows::prior`]): `act` the first place of the act the
    /// place stands in (none where the region names none, or before it), `prior` the centres' log-weights. Each centre `c = 2a − h − 2`
    /// standing at the place (`c ≥ i`) is a mirror hypothesis whatever its agreement, its evidence the agreement's less one bit plus `π_h`,
    /// and the plain mirror's loop leaves it to the prior. With `terms` ([`FoveaRows::kind_terms`] at the place, empty where the hypotheses
    /// are not weighed) each kind's log-weight is added to its hypotheses' evidence, and the read returns each kind's shares by class.
    #[allow(clippy::too_many_arguments)]
    pub fn hypotheses(exponential: &crate::field::Exponential, classes: &[usize], codes: &[i64], i: usize, preview: Option<usize>, mirror: bool, act: Option<usize>, prior: &[i32], terms: &[i64]) -> FoveaRead {
        Self::hypotheses_own(exponential, classes, codes, i, preview, mirror, act, prior, terms, None)
    }

    /// [measurement; the lead, December 2, the formal thread's G21] **Each hypothesis the fovea weighs at place `i`**, `(its read place, its
    /// evidence on the codes' grain, its kind)`, the kind `0` a held lag, `1` a mirror, `2 + h` a centre of the prior; with `terms` empty its
    /// evidence carries no kind's log-weight (a ruler refits the kinds' key over these: `tools/kind_ruler.py`).
    pub fn hypothesis_lags(classes: &[usize], codes: &[i64], i: usize, mirror: bool, act: Option<usize>, prior: &[i32], terms: &[i64]) -> Vec<(usize, i64, usize)> {
        let lay = Lay { ub: 2 + prior.len(), keyed: false, slipped: false, figs: false };
        Self::lags_of(classes, codes, i, mirror, act, prior, terms, None, false, None, None, false, None, None).into_iter().map(|(at, e, k)| (at, e, kind_ix(k, lay))).collect()
    }

    /// [measurement; the lead, December 2, the formal thread's G52] [`FoveaRows::hypothesis_lags`] with the act's edges where they stand
    /// (`span`, [`FoveaRows::edged`]): the engine's in-span set, its close (the kind after the centres) and its spent source, the
    /// hypotheses a fit of the kinds compares where the field reads with its edges.
    #[allow(clippy::too_many_arguments)]
    pub fn hypothesis_lags_spanned(classes: &[usize], codes: &[i64], i: usize, mirror: bool, act: Option<usize>, prior: &[i32], terms: &[i64], span: Option<(usize, usize, usize, usize)>, head_edge: bool, opening: Option<usize>, units: Option<usize>, keyed: bool, ground: Option<usize>, figured: Option<usize>) -> Vec<(usize, i64, usize)> {
        let ub = 2 + prior.len() + usize::from(span.is_some()) + usize::from(head_edge && span.is_some());
        let lay = Lay { ub, keyed, slipped: ground.is_some(), figs: figured.is_some() };
        // [the formal thread's F2] an address's kind past the weighed kinds: `kinds + j` (a ruler's fit reads its three grades from `j`)
        let kinds = ub + if units.is_some() { UNIT_KINDS + usize::from(keyed) + usize::from(ground.is_some()) + if figured.is_some() { FIG_KINDS } else { 0 } } else { 0 };
        Self::lags_of(classes, codes, i, mirror, act, prior, terms, span, head_edge, opening, units, keyed, ground, figured).into_iter().map(|(at, e, k)| (at, e, if let Kind::Fig(j) = k { kinds + j } else { kind_ix(k, lay) })).collect()
    }

    #[allow(clippy::too_many_arguments)]
    fn lags_of(classes: &[usize], codes: &[i64], i: usize, mirror: bool, act: Option<usize>, prior: &[i32], terms: &[i64], span: Option<(usize, usize, usize, usize)>, head_edge: bool, opening: Option<usize>, units: Option<usize>, keyed: bool, ground: Option<usize>, figured: Option<usize>) -> Vec<(usize, i64, Kind)> {
        let term = |k: usize| -> i64 { terms.get(k).copied().unwrap_or(0) << (READ_BITS - FACE_BITS) };
        // [the formal thread's E1] inside an act whose edges stand, the unit marks before the place, and the kinds' first unit edge's index
        let unit_base = 2 + prior.len() + usize::from(span.is_some()) + usize::from(head_edge && span.is_some());
        let lay = Lay { ub: unit_base, keyed, slipped: ground.is_some(), figs: figured.is_some() };
        let marks: Vec<usize> = match (units, span.filter(|&(_, a, _, _)| i >= a)) {
            (Some(mark), Some(_)) => (0..i).filter(|&t| classes[t] == mark).collect(),
            _ => Vec::new(),
        };
        let in_units = units.is_some() && span.is_some_and(|(_, a, _, _)| i >= a);
        // [the formal thread's V1] her unit's first place, and the code of her unit's places before hers (the key's evidence): a key stands
        // only once a place of her unit has been written
        let own_open = marks.last().map_or(0, |&m| m + 1);
        let keys_on = keyed && in_units && own_open < i;
        let key_code: i64 = if keys_on { codes[own_open..i].iter().sum() } else { 0 };
        let mark = units.unwrap_or(usize::MAX);
        // [the formal thread's F1] the chart's ground, where the slip stands
        let slip_on = in_units && ground.is_some();
        let gr = ground.unwrap_or(usize::MAX);
        // [the formal thread's F2] the chart's ground, where the figures stand
        let fig_on = in_units && figured.is_some();
        let fig_ground = figured.unwrap_or(usize::MAX);
        // each hypothesis: its read place, its evidence on the codes' grain, and (for a held lag) the lag
        let mut lags: Vec<(usize, i64, Kind)> = Vec::new();
        for d in 1..i {
            let mut e = 0i64;
            let mut k = 1;
            while k + d <= i && classes[i - k] == classes[i - k - d] {
                e += codes[i - k];
                k += 1;
            }
            // [the formal thread's F1] the run of lag `d + 1` that agreed up to the place before the run's first place `p` and would read there
            // a figure's last place `s = p − d − 1` (the ground after it): this run is its slip past that place, with its agreement
            let p = i + 1 - k;
            let slip = if slip_on && p >= d + 2 && classes[p - d] == gr && classes[p - d - 1] != gr && classes[p - 1] == classes[p - d - 2] {
                let (mut e0, mut k0) = (0i64, 1);
                while k0 + d + 1 <= p && classes[p - k0] == classes[p - k0 - d - 1] {
                    e0 += codes[p - k0];
                    k0 += 1;
                }
                Some(e0)
            } else {
                None
            };
            let keyed_run = k > 1 && keys_on && p <= own_open && d <= own_open && (own_open == d || classes[own_open - d - 1] == mark);
            if let (Some(e0), false) = (slip, keyed_run) {
                lags.push((i - d, e + e0 + term(kind_ix(Kind::Slip, lay)), Kind::Slip));
            } else if k > 1 {
                // [the formal thread's E1] a run whose first source place is a unit's edge (relative to the run's first place) keeps that
                // edge's kind and its log-weight while it stands
                let (p0, s) = (i + 1 - k, i + 1 - k - d);
                // [the formal thread's V1] a run that has agreed from her unit's first place, whose source there is an earlier unit's
                // first place, is the key's
                if keyed_run {
                    lags.push((i - d, key_code + term(kind_ix(Kind::Key, lay)), Kind::Key));
                } else if fig_on && fig_addresses(classes, &marks, p0, fig_ground).iter().any(|&(at, _)| at == s) {
                    // [the formal thread's F2] a run begun at a figure's address keeps its own kind while it stands
                    lags.push((i - d, e + term(kind_ix(Kind::FigRun, lay)), Kind::FigRun));
                } else if in_units && unit_edges(&marks, p0).iter().any(|&(at, _)| at == s) {
                    lags.push((i - d, e + term(kind_ix(Kind::EdgeRun, lay)), Kind::EdgeRun));
                } else {
                    lags.push((i - d, e + term(0), Kind::Held(d)));
                }
            }
        }
        // [the lead, December 1 23:00 UTC; the formal thread's buildable of 21:41 UTC] **A lag that grows by two a place**: the mirror about a
        // centre `c = 2a`, a place `j` read against `c − j`; its evidence the code of the places that agree back from `i − 1` while their
        // partners stand before them, and its read the place `c − i`, at half the weight of a held lag (one bit: the rate's own choice
        // between the two). Why: a move serving every set of symbols commutes with every change of their chart, so it may choose only
        // the place and never map one symbol's row to another's (Schur); a copy is the fovea at a held lag, a reversal the fovea whose lag
        // grows by two, both located by coincidence, and the symbol rides through whole.
        let one_bit = 1i64 << READ_BITS;
        // the agreement about a centre `c` back from `i − 1`, while each place's partner stands before it
        let agree = |c: usize| -> (i64, bool) {
            let mut e = 0i64;
            let mut k = 1;
            while k <= i && c >= i - k && c - (i - k) < i - k && classes[i - k] == classes[c - (i - k)] {
                e += codes[i - k];
                k += 1;
            }
            (e, k > 1)
        };
        // [the lead, December 2] the centre of the prior a centre `c` is, where the place stands in an act and the field holds a prior
        let of_prior = |c: usize| -> Option<usize> { act.filter(|&a| mirror && i >= a && c + 2 <= 2 * a).map(|a| 2 * a - c - 2).filter(|&h| h < prior.len()) };
        for c in (i..(2 * i).saturating_sub(2)).filter(|_| mirror) {
            if of_prior(c).is_some() {
                continue;
            }
            let (e, met) = agree(c);
            if met && c - i < i {
                lags.push((c - i, e - one_bit + term(1), Kind::Mirror));
            }
        }
        if let Some(a) = act.filter(|&a| mirror && i >= a) {
            for (h, &p) in prior.iter().enumerate() {
                let Some(c) = (2 * a).checked_sub(h + 2).filter(|&c| c >= i) else { continue };
                let (e, _) = agree(c);
                lags.push((c - i, e - one_bit + (i64::from(p) << (READ_BITS - FACE_BITS)) + term(2 + h), Kind::Prior(h)));
            }
        }
        // [the lead, December 2, the formal thread's G31 to G33] inside an act whose edges stand ([`FoveaRows::edged`]): only the operand's
        // places are read, and the run that mapped the act's first place onto the operand's opposite edge closes it, reading the place
        // before the question with its own evidence (its kind's log-weight given back, the close's own taken) as the last kind
        if let Some((q, a, end, tail)) = span.filter(|&(_, a, _, _)| i >= a) {
            let off = i - a;
            let close = 2 + prior.len();
            let kind_index = |k: Kind| kind_ix(k, lay);
            let mut kept = Vec::with_capacity(lags.len());
            // [the formal thread's E1] the units' edges and the runs that keep their kinds stand apart from the operand's filter and the
            // spent source: they read the region's last units wherever they stand
            let mut edges: Vec<(usize, i64, Kind)> = Vec::new();
            if in_units {
                lags.retain(|&(at, e, k)| {
                    let unit = matches!(k, Kind::Begin(_) | Kind::End(_) | Kind::EdgeRun | Kind::Key | Kind::Slip | Kind::FigRun | Kind::Fig(_));
                    if unit {
                        edges.push((at, e, k));
                    }
                    !unit
                });
                for (at, kind) in unit_edges(&marks, i) {
                    edges.push((at, term(kind_ix(kind, lay)), kind));
                }
                // [the formal thread's F2] each figure's address, its log-weight its three grades' terms
                if fig_on {
                    for (at, j) in fig_addresses(classes, &marks, i, fig_ground) {
                        let [gu, gk, ge] = fig_grades(j);
                        edges.push((at, term(lay.grade(gu)) + term(lay.grade(gk)) + term(lay.grade(ge)), Kind::Fig(j)));
                    }
                }
            }
            // [the formal thread's G53] the run from the head edge, the held lag `d₀ = a − end`, standing as its own kind
            let edge_at = (head_edge && end + off < tail && end + off < i).then_some(end + off);
            // (a run begun at an edge that is the run from the head edge's own lag stands as that run, as the card reads it)
            edges.retain(|&(at, _, k)| !(matches!(k, Kind::EdgeRun | Kind::Key | Kind::Slip | Kind::FigRun) && edge_at == Some(at)));
            if let Some(at) = edge_at {
                let d0 = i - at;
                let (mut e, mut k) = (0i64, 1);
                while k + d0 <= i && classes[i - k] == classes[i - k - d0] {
                    e += codes[i - k];
                    k += 1;
                }
                kept.push((at, e + term(3 + prior.len()), Kind::Prior(prior.len() + 1)));
            }
            for (at, e, k) in lags {
                if edge_at.is_some_and(|ea| k == Kind::Held(i - ea)) {
                    continue;
                }
                if end <= at && at < tail {
                    kept.push((at, e, k));
                    continue;
                }
                let closes = match k {
                    Kind::Held(_) => at == tail && at >= off && at - off == end,
                    Kind::Begin(_) | Kind::End(_) | Kind::EdgeRun | Kind::Key | Kind::Slip | Kind::FigRun | Kind::Fig(_) => false,
                    _ => at + 1 == end && at + off + 1 == tail,
                };
                // [the formal thread's G61] a question that opens the passage closes on the opening unit the boundary chart declares
                let before = if q >= 1 { Some(q - 1) } else { opening.map(|_| OPENING_AT) };
                if let Some(at) = before.filter(|_| closes) {
                    kept.push((at, e - term(kind_index(k)) + term(close), Kind::Prior(prior.len())));
                }
            }
            // [the formal thread's G35] a source read whole is spent: where the close stands, no hypothesis reads the operand (the
            // act is the source's image; held at the close's own place, `agent-inferred`: in a write that runs past it the operand is
            // read again)
            // [the formal thread's G59] and a source read whole is spent whether or not a close stands: from the place her act has written
            // as many places as the operand holds, no hypothesis reads the operand (the fovea holds the no-source weight alone where no close
            // stands, and her face writes what follows). Why: a plain row's question opens its passage, so no close stands there, and the
            // mirror and the centres read the operand again past its edge (`copy e w a = ` written `e w a a w e w a w e …` on Z5).
            if off >= tail.saturating_sub(end) || kept.iter().any(|&(_, _, k)| k == Kind::Prior(prior.len())) {
                kept.retain(|&(_, _, k)| k == Kind::Prior(prior.len()));
            }
            kept.extend(edges);
            return kept;
        }
        lags
    }

    /// [`FoveaRows::hypotheses`] with the fovea's own comparison at the place's own symbol where `alphabet` is given
    /// ([`FoveaRows::own`]): `δ_k = (w_k 2^24)/T − (w_k(x) A 2^24)/(W_x A + N)`, `w_k` the kind's weight, `w_k(x)` its weight on the
    /// symbol `x = classes[i]`, `W_x` every hypothesis's weight on it, `N` the no-source weight and `T` the total.
    #[allow(clippy::too_many_arguments)]
    pub fn hypotheses_own(exponential: &crate::field::Exponential, classes: &[usize], codes: &[i64], i: usize, preview: Option<usize>, mirror: bool, act: Option<usize>, prior: &[i32], terms: &[i64], alphabet: Option<usize>) -> FoveaRead {
        Self::hypotheses_spanned(exponential, classes, codes, i, preview, mirror, act, prior, terms, alphabet, None, false, None, None, false, None, None)
    }

    /// [`FoveaRows::hypotheses_own`] with the act's edges where they stand ([`FoveaRows::edged`]): `span` the act's question's first place,
    /// her act's first place, the head's end and the operand's end.
    #[allow(clippy::too_many_arguments)]
    pub fn hypotheses_spanned(exponential: &crate::field::Exponential, classes: &[usize], codes: &[i64], i: usize, preview: Option<usize>, mirror: bool, act: Option<usize>, prior: &[i32], terms: &[i64], alphabet: Option<usize>, span: Option<(usize, usize, usize, usize)>, head_edge: bool, opening: Option<usize>, units: Option<usize>, keyed: bool, ground: Option<usize>, figured: Option<usize>) -> FoveaRead {
        let lags = Self::lags_of(classes, codes, i, mirror, act, prior, terms, span, head_edge, opening, units, keyed, ground, figured);
        let ub = 2 + prior.len() + usize::from(span.is_some()) + usize::from(head_edge && span.is_some());
        let lay = Lay { ub, keyed, slipped: ground.is_some(), figs: figured.is_some() };
        let cls = |at: usize| -> usize { Self::class_read(classes, opening, at) };
        if lags.is_empty() {
            return FoveaRead::default();
        }
        // on the faces' grain (the codes' grain released), the weights relative to the largest
        let at_face = |e: i64| -> i128 { release(i128::from(e), READ_BITS - FACE_BITS) };
        let top = lags.iter().map(|&(_, e, _)| at_face(e)).max().unwrap_or(0).max(0);
        let weight = |x: i128| -> u128 { exponential.below_one(x - top) };
        let none = weight(0);
        let mut by: Vec<(usize, u128)> = Vec::new();
        for &(at, e, _) in &lags {
            let c = cls(at);
            let w = weight(at_face(e));
            match by.iter_mut().find(|(cc, _)| *cc == c) {
                Some(slot) => slot.1 += w,
                None => by.push((c, w)),
            }
        }
        let total = none + by.iter().map(|&(_, w)| w).sum::<u128>();
        let mut shares: Vec<(usize, i64)> = by.into_iter().map(|(c, w)| (c, ((w << FACE_BITS) / total) as i64)).filter(|&(_, s)| s > 0).collect();
        if let Some(a) = preview {
            let mut next: Vec<(usize, u128)> = Vec::new();
            // the source's next place: a held lag's `i − d + 1` (a lag past one); a mirror's runs the other way, `c − i − 1` (none past its start)
            for &(at, e, held) in &lags {
                let ahead = match held {
                    Kind::Held(d) if d >= 2 => i - d + 1,
                    Kind::Held(_) => continue,
                    Kind::Mirror | Kind::Prior(_) if at >= 1 && at != OPENING_AT => at - 1,
                    Kind::Mirror | Kind::Prior(_) | Kind::Begin(_) | Kind::End(_) | Kind::EdgeRun | Kind::Key | Kind::Slip | Kind::FigRun | Kind::Fig(_) => continue,
                };
                let c = classes[ahead];
                let w = weight(at_face(e));
                match next.iter_mut().find(|(cc, _)| *cc == c) {
                    Some(slot) => slot.1 += w,
                    None => next.push((c, w)),
                }
            }
            next.sort_unstable_by_key(|&(c, _)| c);
            shares.extend(next.into_iter().map(|(c, w)| (a + c, ((w << FACE_BITS) / total) as i64)).filter(|&(_, s)| s > 0));
        }
        // each centre once, and the close (the last, where the edges stand) with its runs' weights summed before its share is taken, as the
        // card keeps one slot for it
        let mut by_h: Vec<(usize, usize, u128)> = Vec::new();
        for &(at, e, kind) in &lags {
            // [the formal thread's E1] a unit's edge reads one place, so it stands among the centres by its kind's index
            let h = match kind {
                Kind::Prior(h) => Some(h),
                Kind::Begin(_) | Kind::End(_) => Some(kind_ix(kind, lay) - 2),
                _ => None,
            };
            if let Some(h) = h {
                match by_h.iter_mut().find(|(hh, _, _)| *hh == h) {
                    Some(slot) => slot.2 += weight(at_face(e)),
                    None => by_h.push((h, cls(at), weight(at_face(e)))),
                }
            }
        }
        let priors = by_h.into_iter().map(|(h, c, w)| (h, c, ((w << FACE_BITS) / total) as i64)).collect();
        // [the formal thread's F2] each address once, its share over the same total, its three grades take its covector
        let figs = lags.iter().filter_map(|&(at, e, kind)| if let Kind::Fig(j) = kind { Some((j, cls(at), ((weight(at_face(e)) << FACE_BITS) / total) as i64)) } else { None }).collect();
        // [the lead, December 2] each weighed kind's shares by class, in class order: the held lags', then the mirrors', and (the formal
        // thread's E1) the runs begun at an edge third, where the units stand
        let kinds = if terms.is_empty() {
            Vec::new()
        } else {
            // (and the keys fourth, where they stand)
            // ([the formal thread's F1] and the slips last, where they stand)
            let united = units.is_some() && span.is_some();
            // ([the formal thread's F2] and the runs begun at a figure after them, where the figures stand)
            let wanted: Vec<usize> = [(0, true), (1, true), (2, united), (3, united && keyed), (4, united && ground.is_some()), (5, united && figured.is_some())].iter().filter(|&&(_, on)| on).map(|&(k, _)| k).collect();
            wanted
                .iter()
                .map(|&kk| {
                    let mut by: Vec<(usize, u128)> = Vec::new();
                    for &(at, e, kind) in &lags {
                        let of = match kind {
                            Kind::Held(_) => 0,
                            Kind::Mirror => 1,
                            Kind::EdgeRun => 2,
                            Kind::Key => 3,
                            Kind::Slip => 4,
                            Kind::FigRun => 5,
                            _ => usize::MAX,
                        };
                        if of != kk {
                            continue;
                        }
                        let w = weight(at_face(e));
                        match by.iter_mut().find(|(cc, _)| *cc == cls(at)) {
                            Some(slot) => slot.1 += w,
                            None => by.push((cls(at), w)),
                        }
                    }
                    by.sort_unstable_by_key(|&(c, _)| c);
                    by.into_iter().map(|(c, w)| (c, ((w << FACE_BITS) / total) as i64)).filter(|&(_, s)| s > 0).collect()
                })
                .collect()
        };
        let kind_of = |k: Kind| kind_ix(k, lay);
        let top_kind = if top > 0 { lags.iter().find(|&&(_, e, _)| at_face(e) == top).map(|&(_, _, k)| kind_of(k)) } else { None };
        let mut own_code = 0i64;
        let own = match alphabet.filter(|_| i < classes.len()) {
            None => Vec::new(),
            Some(a) => {
                let x = classes[i];
                let kinds_n = ub + if units.is_some() && span.is_some() { UNIT_KINDS + usize::from(keyed) + usize::from(ground.is_some()) + if figured.is_some() { FIG_KINDS } else { 0 } } else { 0 };
                let (mut tot, mut on) = (vec![0u128; kinds_n], vec![0u128; kinds_n]);
                let mut wx = 0u128;
                for &(at, e, kind) in &lags {
                    let w = weight(at_face(e));
                    // [the formal thread's F2] an address's weight counts at each of its three grades
                    let ks: Vec<usize> = if let Kind::Fig(j) = kind { fig_grades(j).iter().map(|&g| lay.grade(g)).collect() } else { vec![kind_of(kind)] };
                    for k in ks {
                        tot[k] += w;
                        if cls(at) == x {
                            on[k] += w;
                        }
                    }
                    if cls(at) == x {
                        wx += w;
                    }
                }
                let den = wx * a as u128 + none;
                own_code = crate::field::ratio_code(den, total * a as u128);
                (0..kinds_n).map(|k| ((tot[k] << COVECTOR_BITS) / total) as i128 - ((on[k] * a as u128) << COVECTOR_BITS).checked_div(den).unwrap_or(0) as i128).collect()
            }
        };
        FoveaRead { shares, top: top as i64, priors, kinds, top_kind, own, own_code, figs }
    }

    /// The fovea's read at a place, `r = rel(Σ_c f(c) E(c), 16)` (`D`), from its shares and the encodings `enc` (`[A][D]` on
    /// `2^(−16)`, the rows her face reads each symbol with).
    pub fn read_of(&self, enc: &[i32], f: &[(usize, i64)]) -> Vec<i64> {
        let (dw, a) = (self.width, self.alphabet);
        (0..dw).map(|y| release(f.iter().filter(|&&(c, _)| c < a).map(|&(c, s)| i128::from(enc[c * dw + y]) * i128::from(s)).sum(), FACE_BITS) as i64).collect()
    }

    /// The parafovea's read, `r₂ = rel(Σ_c f₂(c) E(c), 16)` from the shares past the alphabet (the source's next places).
    pub fn preview_of(&self, enc: &[i32], f: &[(usize, i64)]) -> Vec<i64> {
        let (dw, a) = (self.width, self.alphabet);
        (0..dw).map(|y| release(f.iter().filter(|&&(c, _)| c >= a).map(|&(c, s)| i128::from(enc[(c - a) * dw + y]) * i128::from(s)).sum(), FACE_BITS) as i64).collect()
    }

    /// Whether the fovea reads the source's next place too (its map `[K | K₂]`, `2 D²` entries).
    pub fn previews(&self) -> bool {
        self.k.len() == 2 * self.width * self.width
    }

    /// The lift of a read, `y = rel(K r + K₂ r₂, 16)` (`D`; `K₂ r₂` only where the fovea previews), one release over both.
    pub fn lift(&self, r: &[i64], r2: &[i64]) -> Vec<i64> {
        let dw = self.width;
        let second = self.previews();
        (0..dw)
            .map(|x| {
                let mut sum: i128 = self.k[x * dw..(x + 1) * dw].iter().zip(r).map(|(&kv, &rv)| i128::from(kv) * i128::from(rv)).sum();
                if second {
                    sum += self.k[dw * dw + x * dw..dw * dw + (x + 1) * dw].iter().zip(r2).map(|(&kv, &rv)| i128::from(kv) * i128::from(rv)).sum::<i128>();
                }
                release(sum, FACE_BITS) as i64
            })
            .collect()
    }

    /// The fovea's term on the logits at a place: `rel(⟨E(a), y⟩, 16)` for every symbol `a`, `y` the lift of its read.
    pub fn logits(&self, enc: &[i32], f: &[(usize, i64)]) -> Vec<i64> {
        let dw = self.width;
        let y = self.lift(&self.read_of(enc, f), &self.preview_of(enc, f));
        (0..self.alphabet).map(|a| release(enc[a * dw..(a + 1) * dw].iter().zip(&y).map(|(&e, &v)| i128::from(e) * i128::from(v)).sum(), FACE_BITS) as i64).collect()
    }

    /// The map's covector at one place: `δy = rel(Σ_a δz(a) E(a), 16)`, then `δK[x][y] += rel(δy[x] r[y], 16)`.
    pub fn returned(&self, enc: &[i32], dz: &[i64], f: &[(usize, i64)], dk: &mut [i128]) {
        let dw = self.width;
        let r = self.read_of(enc, f);
        let r2 = self.preview_of(enc, f);
        let second = self.previews();
        let dy: Vec<i128> = (0..dw).map(|x| release(dz.iter().enumerate().map(|(a, &d)| i128::from(d) * i128::from(enc[a * dw + x])).sum(), FACE_BITS)).collect();
        for (x, &d) in dy.iter().enumerate() {
            if d == 0 {
                continue;
            }
            for (yy, &rv) in r.iter().enumerate() {
                dk[x * dw + yy] += release(d * i128::from(rv), FACE_BITS);
            }
            if second {
                for (yy, &rv) in r2.iter().enumerate() {
                    dk[dw * dw + x * dw + yy] += release(d * i128::from(rv), FACE_BITS);
                }
            }
        }
    }

    /// [definition; the lead, December 2] **The prior's covector at one place** under the fovea's budget: `shares` the fovea's at the place
    /// (`(class, share on 2^(−16))`, those past the alphabet the parafovea's and unread here), `dpi` the budget's covector of each read
    /// class's share (`δπ[u]`, bits of code a unit of share on `2^(−40)`, [`crate::field::Constitution::heard_second`]'s), and `priors`
    /// the centres standing at the place (`(h, the class it reads, its share w_h/T on 2^(−16))`). A centre's log-weight in bits moves each
    /// class's share by `ln 2 (w_h/T)([u_h = u] − f(u))`, so its covector is `ln 2 (w_h/T)(δπ[u_h] − Σ_u f(u) δπ[u])`, on the covector's
    /// `2^(−24)` bits a bit: `S = Σ_u f(u) δπ[u]` on `2^(−56)`, `D = δπ[u_h] 2^16 − S`, `rel(ln 2 · rel((w_h/T) D, 48), LN2)`. The read's
    /// path through the map `K` and the gate's through the top evidence are held (the budget's shares are where the prior meets her face).
    /// Refused past its carrier.
    pub fn prior_returned(shares: &[(usize, i64)], alphabet: usize, dpi: &[(usize, i128)], priors: &[(usize, usize, i64)], count: usize) -> Result<Vec<i128>> {
        let mut out = vec![0i128; count];
        if priors.is_empty() {
            return Ok(out);
        }
        let of = |u: usize| dpi.iter().find(|&&(c, _)| c == u).map_or(0, |&(_, d)| d);
        let carrier = |x: Option<i128>| x.ok_or(crate::field::TowerError::Refused("the fovea's prior's covector past its 128-bit carrier"));
        let mut sum = 0i128;
        for &(c, f) in shares.iter().filter(|&&(c, _)| c < alphabet) {
            sum = carrier(i128::from(f).checked_mul(of(c)).and_then(|v| sum.checked_add(v)))?;
        }
        let ln2 = crate::field::ln2_face();
        for &(h, u, w) in priors {
            let diff = carrier((of(u)).checked_mul(1 << FACE_BITS).and_then(|v| v.checked_sub(sum)))?;
            let term = release(carrier(i128::from(w).checked_mul(diff))?, 3 * FACE_BITS);
            let Some(slot) = out.get_mut(h) else { return refuse("a centre of the prior past its count") };
            *slot += release(carrier(ln2.checked_mul(term))?, crate::field::LN2_BITS);
        }
        Ok(out)
    }

    /// [definition; the lead, December 2] **Each kind's covector at one place** under the fovea's budget ([`FoveaRows::weigh`]): a kind's
    /// log-weight moves each class's share by `ln 2 Σ_(hyp ∈ k) (w/T)([u_hyp = u] − f(u))`, so its covector is `ln 2 (Σ_u F_k(u) δs[u] −
    /// W_k Σ_u f(u) δs[u])`, `F_k(u)` the kind's share of class `u` and `W_k` its whole share: `rel(ln 2 · rel(Σ_u F_k(u)(δs[u] 2^16 − S),
    /// 48), LN2)` for the held lags and the mirrors (`kinds`, their shares by class), and each centre's as [`FoveaRows::prior_returned`]
    /// gives it. `(2 + H)` entries on the covector's `2^(−24)` bits a bit.
    pub fn kinds_returned(shares: &[(usize, i64)], alphabet: usize, dpi: &[(usize, i128)], kinds: &[Vec<(usize, i64)>], priors: &[(usize, usize, i64)], count: usize, figs: &[(usize, usize, i64)], grade_base: Option<usize>) -> Result<Vec<i128>> {
        let mut out = vec![0i128; 2];
        let of = |u: usize| dpi.iter().find(|&&(c, _)| c == u).map_or(0, |&(_, d)| d);
        let carrier = |x: Option<i128>| x.ok_or(crate::field::TowerError::Refused("the fovea's kinds' covector past its 128-bit carrier"));
        let mut sum = 0i128;
        for &(c, f) in shares.iter().filter(|&&(c, _)| c < alphabet) {
            sum = carrier(i128::from(f).checked_mul(of(c)).and_then(|v| sum.checked_add(v)))?;
        }
        let ln2 = crate::field::ln2_face();
        for (slot, by) in out.iter_mut().zip(kinds) {
            let mut d = 0i128;
            for &(u, f) in by {
                let diff = carrier(of(u).checked_mul(1 << FACE_BITS).and_then(|v| v.checked_sub(sum)))?;
                d = carrier(i128::from(f).checked_mul(diff).and_then(|v| d.checked_add(v)))?;
            }
            *slot = release(carrier(ln2.checked_mul(release(d, 3 * FACE_BITS)))?, crate::field::LN2_BITS);
        }
        out.extend(Self::prior_returned(shares, alphabet, dpi, priors, count)?);
        // [the formal thread's F2] each address as a centre is, its covector at each of its three grades
        if let Some(gb) = grade_base {
            for &(j, u, w) in figs {
                let v = Self::prior_returned(shares, alphabet, dpi, &[(0, u, w)], 1)?[0];
                for g in fig_grades(j) {
                    out[gb + g] += v;
                }
            }
        }
        // [the formal thread's E1] the runs begun at an edge, the last kind (the one before it where the keys stand), by class as the held
        // lags are; [the formal thread's V1] and the keys, the last
        for (j, by) in kinds.iter().enumerate().skip(2) {
            let mut d = 0i128;
            for &(u, f) in by {
                let diff = carrier(of(u).checked_mul(1 << FACE_BITS).and_then(|v| v.checked_sub(sum)))?;
                d = carrier(i128::from(f).checked_mul(diff).and_then(|v| d.checked_add(v)))?;
            }
            let slot = out.len() + j - kinds.len();
            out[slot] += release(carrier(ln2.checked_mul(release(d, 3 * FACE_BITS)))?, crate::field::LN2_BITS);
        }
        Ok(out)
    }

    /// [definition; the lead, December 2] **Each kind's covector under the meet** at one place: `dz_m` the meet's covector `m − e_x` on
    /// `2^(−24)` (the comparison's), `fnum` the fovea's own face's numerators over `2^16 A`, `beta` the fovea's weight on `2^(−16)`: a
    /// kind's log-weight moves `log₂ f(u)` by `F_k(u)/f(u) − W_k` a bit, and the meet's logit by `β` of that, so its covector is `β Σ_u
    /// (m(u) − e_x(u)) F_k(u)/f(u)` (the `W_k` part cancels against `Σ_u (m(u) − e_x(u)) = 0`): `rel(β Σ_u div_nearest(dz_m(u) F_k(u) A,
    /// fnum(u)), 16)` for the held lags and the mirrors (`kinds`), and each centre's with its share, on the covector's `2^(−24)` bits a
    /// bit. `(2 + H)` entries.
    pub fn meet_returned(dz_m: &[i64], fnum: &[u128], beta: i128, kinds: &[Vec<(usize, i64)>], priors: &[(usize, usize, i64)], count: usize, figs: &[(usize, usize, i64)], grade_base: Option<usize>) -> Vec<i128> {
        let a = fnum.len() as i128;
        let term = |u: usize, f: i64| -> i128 { if u >= fnum.len() || fnum[u] == 0 { 0 } else { crate::field::div_nearest(i128::from(dz_m[u]) * i128::from(f) * a, fnum[u] as i128) } };
        let mut out: Vec<i128> = (0..2).map(|k| kinds.get(k).map_or(0, |by| release(beta * by.iter().map(|&(u, f)| term(u, f)).sum::<i128>(), FACE_BITS))).collect();
        out.extend(std::iter::repeat_n(0, count));
        for &(h, u, f) in priors {
            if let Some(slot) = out.get_mut(2 + h) {
                *slot += release(beta * term(u, f), FACE_BITS);
            }
        }
        // [the formal thread's F2] each address's at its three grades
        if let Some(gb) = grade_base {
            for &(j, u, f) in figs {
                let v = release(beta * term(u, f), FACE_BITS);
                for g in fig_grades(j) {
                    out[gb + g] += v;
                }
            }
        }
        // [the formal thread's E1] the runs begun at an edge, the last kind (the one before it where the keys stand, the last)
        for (j, by) in kinds.iter().enumerate().skip(2) {
            let slot = out.len() + j - kinds.len();
            out[slot] += release(beta * by.iter().map(|&(u, f)| term(u, f)).sum::<i128>(), FACE_BITS);
        }
        out
    }

    /// [definition; the lead, December 2] **The kinds' and the switch's covectors under the switched series** at one place: `c` the
    /// joined face's covector `m − e_x` (on `2^(−24)`), `fnum` the fovea's own face's numerators over `2^16 A`, `rho` the switch on
    /// `2^(−16)`. With `f′ = (1 − ρ) u + ρ f` (its numerators `(2^16 − ρ) 2^16 + ρ fnum` over `2^32 A`): a kind's log-weight moves `log₂
    /// f′(u)` by `ρ (F_k(u) − f(u) W_k)/f′(u)`, so its covector is `ρ (Σ_u c(u) F_k(u)/f′(u) − W_k Σ_u c(u) f(u)/f′(u))`; the switch's
    /// log-odds moves it by `ρ (1 − ρ)(f(u) − u)/f′(u)`, so its covector is `ρ (1 − ρ) Σ_u c(u)(f(u) − u)/f′(u)` (the formal thread's `π −
    /// r`). The ratios on `2^(−16)`, the sums on `2^(−40)`, each covector released to `2^(−24)` bits a bit. Returns `(the kinds' (2 + H),
    /// the switch's)`.
    pub fn switch_returned(c: &[i64], fnum: &[u128], rho: i128, kinds: &[Vec<(usize, i64)>], priors: &[(usize, usize, i64)], count: usize, figs: &[(usize, usize, i64)], grade_base: Option<usize>) -> (Vec<i128>, i128) {
        let a = fnum.len() as i128;
        let one = 1i128 << FACE_BITS;
        let fp: Vec<i128> = fnum.iter().map(|&f| ((one - rho) * one + rho * f as i128).max(1)).collect();
        // f(u)/f′(u) and u/f′(u) on 2^-16
        let ratio = |u: usize| -> i128 { crate::field::div_nearest(fnum[u] as i128 * one * one, fp[u]) };
        let uni = |u: usize| -> i128 { crate::field::div_nearest(one * one * one, fp[u]) };
        let share = |u: usize, f: i64| -> i128 { crate::field::div_nearest(i128::from(f) * one * one * a, fp[u]) };
        let s2: i128 = (0..fnum.len()).map(|u| i128::from(c[u]) * ratio(u)).sum();
        let kind = |by: &[(usize, i64)]| -> i128 {
            let w: i128 = by.iter().map(|&(_, f)| i128::from(f)).sum();
            let s1: i128 = by.iter().map(|&(u, f)| i128::from(c[u]) * share(u, f)).sum();
            release(rho * (s1 * one - w * s2), 3 * FACE_BITS)
        };
        let mut out: Vec<i128> = (0..2).map(|k| kinds.get(k).map_or(0, |by| kind(by))).collect();
        out.extend(std::iter::repeat_n(0, count));
        for &(h, u, f) in priors {
            if let Some(slot) = out.get_mut(2 + h) {
                *slot += kind(&[(u, f)]);
            }
        }
        // [the formal thread's F2] each address's, one quotient an address, at its three grades
        if let Some(gb) = grade_base {
            for &(j, u, f) in figs {
                let v = kind(&[(u, f)]);
                for g in fig_grades(j) {
                    out[gb + g] += v;
                }
            }
        }
        // [the formal thread's E1] the runs begun at an edge, the last kind (the one before it where the keys stand, the last)
        for (j, by) in kinds.iter().enumerate().skip(2) {
            let slot = out.len() + j - kinds.len();
            out[slot] += kind(by);
        }
        let sw: i128 = (0..fnum.len()).map(|u| i128::from(c[u]) * (ratio(u) - uni(u))).sum();
        (out, release(rho * (one - rho) * sw, 2 * FACE_BITS + FACE_BITS))
    }

    /// Read back from its text.
    #[allow(clippy::too_many_arguments)]
    pub fn read(alphabet: usize, width: usize, k: Vec<i32>, mirror: bool, prior: Vec<i32>, weigh: Vec<i32>, own: bool, asked: bool, own_centres: bool, meet: bool, switch: Vec<i32>) -> Result<Self> {
        // ([the formal thread's S1] or, read at each place, the slopes over her read and the gain after them: `placed`, declared after the
        // read and held to its length there)
        if !switch.is_empty() && (meet || ![width + 1, width + 2, 2 * width + 2, 2 * width + 3].contains(&switch.len())) {
            return refuse("a fovea's switch beside the meet, or not a slope over the question and a bias");
        }
        if (own || asked || own_centres) && weigh.is_empty() {
            return refuse("a fovea's own comparison or question read without its weighing");
        }
        if own && own_centres {
            return refuse("a fovea's own comparison at every kind and at the centres alone");
        }
        if k.len() != width * width && k.len() != 2 * width * width {
            return refuse("a fovea whose map is not the face width's square, or two of them");
        }
        if (!prior.is_empty() || !weigh.is_empty()) && !mirror {
            return refuse("a fovea's prior relative to her act or its weighing without its mirror");
        }
        // (a row more where the close stands, `edged`, and one more for the run from the head edge, `headedge`, declared after the read:
        // [`FoveaRows::edged`], [`FoveaRows::head_edge`])
        let row = width * if asked { 2 } else { 1 };
        // [the formal thread's E1] and the units' kinds with their biases after them, `units`
        let fits = |kinds: usize, biases: usize| weigh.len() == kinds * row + biases;
        // [the formal thread's V1] and the key's row and bias after them, `keyed`
        // ([the formal thread's F1] and the slip's after them, `slip`)
        // ([the formal thread's F2] and the figures' grades and run after them, `figured`)
        let units_fit = (0..=2).any(|key| [0, FIG_KINDS].iter().any(|&f| fits(4 + prior.len() + UNIT_KINDS + key + f, 3 + UNIT_KINDS + key + f) || fits(3 + prior.len() + UNIT_KINDS + key + f, 2 + UNIT_KINDS + key + f)));
        if !weigh.is_empty() && !fits(2 + prior.len(), 2) && !fits(3 + prior.len(), 2) && !fits(4 + prior.len(), 3) && !units_fit {
            return refuse("a fovea's weighing that is not a slope a kind and two biases");
        }
        Ok(Self { alphabet, width, k, mirror, prior, weigh, own, asked, question_only: false, head: false, edged: false, head_face: false, switch_head: false, head_edge: false, opening: None, units: false, keyed: false, slipped: false, figured: false, ground: None, own_centres, meet, switch, running: false, placed: false, gain: Vec::new() })
    }
}

#[cfg(test)]
mod tests {
    use super::{fig_grades, FoveaRows, FIG_DEPTH, UNIT_DEPTH};

    /// [definition; the lead, December 1] **A held lag and a lag that grows by two**: on a strand that copies, the fovea's shares stand on
    /// the copied symbol; on a strand that reverses about a mark, they stand on the mirrored symbol, which no held lag reads.
    #[test]
    fn the_fovea_reads_a_copy_by_a_held_lag_and_a_reversal_by_a_lag_that_grows_by_two() {
        let exponential = crate::field::Exponential::new(crate::field::FACE_BITS);
        let code = 3i64 << crate::field::READ_BITS;
        // a copy: 1 2 3 4 5 9 1 2 3 4 | 5
        let copy = [1usize, 2, 3, 4, 5, 9, 1, 2, 3, 4, 5];
        let codes = vec![code; copy.len()];
        let (shares, _) = FoveaRows::shares_and_evidence(&exponential, &copy, &codes, 10, None, true);
        let on = |s: &[(usize, i64)], c: usize| s.iter().filter(|&&(x, _)| x == c).map(|&(_, v)| v).sum::<i64>();
        assert!(on(&shares, 5) > (1 << crate::field::FACE_BITS) / 2, "a copy's next symbol holds the most of the fovea: {shares:?}");
        // a reversal about the mark 9: 1 2 3 4 5 9 5 4 3 | 2
        let rev = [1usize, 2, 3, 4, 5, 9, 5, 4, 3, 2];
        let codes = vec![code; rev.len()];
        let (shares, _) = FoveaRows::shares_and_evidence(&exponential, &rev, &codes, 9, None, true);
        assert!(on(&shares, 2) > (1 << crate::field::FACE_BITS) / 2, "a reversal's next symbol holds the most of the fovea: {shares:?}");
    }

    #[test]
    fn the_run_from_the_head_edge_stands_at_the_operands_first_place_whatever_its_agreement() {
        let code = 2i64 << crate::field::READ_BITS;
        // a question `7 3 a b c 9 9` then her act from place 8: the operand [2, 5), the run from its head edge reads 2, 3, 4 at places 8, 9, 10
        let classes = [7usize, 3, 1, 2, 3, 9, 9, 8, 5, 2, 3];
        let codes = vec![code; classes.len()];
        let span = Some((0, 8, 2, 5));
        let at = |i: usize| -> Vec<(usize, i64, usize)> { FoveaRows::hypothesis_lags_spanned(&classes, &codes, i, false, Some(8), &[], &[], span, true, None, None, false, None, None) };
        let edge = |v: &[(usize, i64, usize)]| v.iter().find(|&&(_, _, k)| k == 3).copied();
        // at her act's first place it stands with no agreement (the places before 8 and before 2 differ)
        assert_eq!(edge(&at(8)), Some((2, 0, 3)), "the run stands at the operand's first place: {:?}", at(8));
        // at place 9 the written 5 disagrees with 1, so it stands again with no agreement
        assert_eq!(edge(&at(9)), Some((3, 0, 3)));
        // at place 10 the written 2 agrees with place 3's 2: one place of agreement
        assert_eq!(edge(&at(10)), Some((4, code, 3)));
        // and without the word no such kind stands
        assert!(FoveaRows::hypothesis_lags_spanned(&classes, &codes, 10, false, Some(8), &[], &[], span, false, None, None, false, None, None).iter().all(|&(_, _, k)| k != 3));
    }

    #[test]
    fn a_move_s_first_place_has_a_prior_at_the_units_edges_and_a_run_begun_there_stands_as_its_own_kind() {
        let code = 2i64 << crate::field::READ_BITS;
        // units marked by class 1: `3 4 ⏎ 5 6 7 ⏎ 7 5` and place 9 after it; inside an act whose operand is spent, so only the units' kinds
        // stand: the edges of the two units behind place 9, and the held lag 5 whose run's first place (8) read the first place of the unit
        // behind it (3)
        let classes = [3usize, 4, 1, 5, 6, 7, 1, 7, 5, 0];
        let codes = vec![code; classes.len()];
        let span = Some((0, 3, 0, 2));
        let lags = FoveaRows::hypothesis_lags_spanned(&classes, &codes, 9, false, Some(3), &[], &[], span, false, None, Some(1), false, None, None);
        let mut got: Vec<(usize, usize)> = lags.iter().map(|&(at, _, k)| (at, k)).collect();
        got.sort_unstable();
        // kinds: the held lags 0, the mirrors 1, the close 2, Begin(1..4) 3 to 6, End(1..4) 7 to 10, the run begun at an edge 11
        assert_eq!(got, vec![(0, 4), (1, 8), (3, 3), (4, 11), (5, 7)], "{lags:?}");
        // and without the word no unit kind stands
        assert!(FoveaRows::hypothesis_lags_spanned(&classes, &codes, 9, false, Some(3), &[], &[], span, false, None, None, false, None, None).iter().all(|&(_, _, k)| k < 3));
    }

    #[test]
    fn a_question_that_opens_the_passage_closes_on_the_opening_unit() {
        let code = 2i64 << crate::field::READ_BITS;
        // a question `7 1 2 3 9` opening the passage, her act from place 5 copying the operand [1, 4): at place 8 the held lag 4 reads the
        // operand's end (place 4) having read its head (place 1) at her first place, so the copy closes
        let classes = [7usize, 1, 2, 3, 9, 1, 2, 3, 0];
        let codes = vec![code; classes.len()];
        let span = Some((0, 5, 1, 4));
        let at = |opening: Option<usize>| FoveaRows::hypothesis_lags_spanned(&classes, &codes, 8, false, Some(5), &[], &[], span, false, opening, None, false, None, None);
        // with the opening unit declared the close stands alone (the source is spent), reading the opening unit as the close's kind
        let closed = at(Some(10));
        assert_eq!(closed.len(), 1, "the close alone: {closed:?}");
        assert_eq!((closed[0].0, closed[0].2), (super::OPENING_AT, 2));
        assert_eq!(FoveaRows::class_read(&classes, Some(10), closed[0].0), 10);
        // with none declared nothing reads past the spent operand
        assert!(at(None).is_empty(), "{:?}", at(None));
        // and a question after the passage's first place closes on the place before it, whatever is declared
        let later = [4usize, 7, 1, 2, 3, 9, 1, 2, 3, 0];
        let codes = vec![code; later.len()];
        let lags = FoveaRows::hypothesis_lags_spanned(&later, &codes, 9, false, Some(6), &[], &[], Some((1, 6, 2, 5)), false, Some(10), None, false, None, None);
        assert_eq!(lags.iter().map(|&(a, _, k)| (a, k)).collect::<Vec<_>>(), vec![(0, 2)]);
    }

    #[test]
    fn a_key_maps_her_unit_s_first_place_onto_an_earlier_unit_s_first_place_at_any_distance() {
        let code = 2i64 << crate::field::READ_BITS;
        // units marked by class 1: `3 4 5 ⏎ 6 7 8 ⏎ 3 4` and place 10 after it, inside an act whose operand is spent: her unit's first
        // place (8) maps onto the passage's first (0) and its two places agree, so the run reads place 2 under the key's kind, its evidence
        // her unit's two places; without the word the same run is the one begun at an edge (`Begin(2)`, two units behind)
        let classes = [3usize, 4, 5, 1, 6, 7, 8, 1, 3, 4, 0];
        let codes = vec![code; classes.len()];
        let span = Some((0, 8, 0, 2));
        let at = |keyed: bool| {
            let mut v: Vec<(usize, i64, usize)> = FoveaRows::hypothesis_lags_spanned(&classes, &codes, 10, false, Some(8), &[], &[], span, false, None, Some(1), keyed, None, None);
            v.sort_unstable();
            v
        };
        // kinds: the held lags 0, the mirrors 1, the close 2, Begin(1..4) 3 to 6, End(1..4) 7 to 10, the run begun at an edge 11, the key 12
        assert_eq!(at(true).iter().map(|&(a, _, k)| (a, k)).collect::<Vec<_>>(), vec![(0, 4), (2, 8), (2, 12), (4, 3), (6, 7)], "{:?}", at(true));
        assert_eq!(at(true).iter().find(|&&(_, _, k)| k == 12).map(|&(_, e, _)| e), Some(2 * code));
        assert_eq!(at(false).iter().map(|&(a, _, k)| (a, k)).collect::<Vec<_>>(), vec![(0, 4), (2, 8), (2, 11), (4, 3), (6, 7)]);
        // six units back, past the edges' reach: the key alone reads the earlier unit's next place
        let far = [3usize, 4, 5, 1, 6, 1, 6, 1, 6, 1, 6, 1, 6, 1, 3, 4, 0];
        let codes = vec![code; far.len()];
        let keys = |keyed: bool| FoveaRows::hypothesis_lags_spanned(&far, &codes, 16, false, Some(14), &[], &[], Some((0, 14, 0, 2)), false, None, Some(1), keyed, None, None);
        assert_eq!(keys(true).iter().filter(|&&(_, _, k)| k == 12).map(|&(a, _, _)| a).collect::<Vec<_>>(), vec![2], "{:?}", keys(true));
        assert!(keys(false).iter().all(|&(a, _, _)| a != 2), "{:?}", keys(false));
        // and at her unit's first place, where nothing of it has been written, no key stands
        assert!(FoveaRows::hypothesis_lags_spanned(&far, &codes, 14, false, Some(14), &[], &[], Some((0, 14, 0, 2)), false, None, Some(1), true, None, None).iter().all(|&(_, _, k)| k != 12));
    }

    #[test]
    fn a_figure_s_edges_are_addresses_counted_from_its_unit_s_end_and_a_run_begun_at_one_keeps_its_own_kind() {
        let code = 2i64 << crate::field::READ_BITS;
        // units marked by class 1, the ground 9: the line `7 5 4 ⎵ 6 ⎵ 3 8 ⏎`, then her line `3 …`: its figures from the end are `3 8`
        // (places 6 and 7), `6` (4) and `7 5 4` (0 to 2)
        let classes = [7usize, 5, 4, 9, 6, 9, 3, 8, 1, 3, 8];
        let codes = vec![code; classes.len()];
        let span = Some((0, 9, 0, 2));
        let at = |i: usize, figured: Option<usize>| -> Vec<(usize, i64, usize)> {
            let mut v = FoveaRows::hypothesis_lags_spanned(&classes, &codes, i, false, Some(9), &[], &[], span, false, None, Some(1), false, None, figured);
            v.sort_unstable();
            v
        };
        // kinds: the held lags 0, the mirrors 1, the close 2, Begin(1..4) 3 to 6, End(1..4) 7 to 10, the grades 11 to 22, the run begun at
        // an edge 23, the run begun at a figure 24; an address `j` printed as kind `25 + j`
        let addresses = |v: &[(usize, i64, usize)]| v.iter().filter(|&&(_, _, k)| k >= 25).map(|&(a, e, k)| (a, k - 25, e)).collect::<Vec<_>>();
        let mut want = vec![(6, 0, 0), (7, 1, 0), (4, 2, 0), (4, 3, 0), (0, 4, 0), (2, 5, 0)];
        want.sort_unstable();
        assert_eq!(addresses(&at(9, Some(9))), want, "{:?}", at(9, Some(9)));
        assert_eq!(fig_grades(5), [0, UNIT_DEPTH + 2, UNIT_DEPTH + FIG_DEPTH + 1]);
        // her line's first place read the first figure's first place (lag 3): from her second place that run is the run begun at a figure
        assert!(at(10, Some(9)).iter().any(|&(a, e, k)| (a, e, k) == (7, code, 24)), "{:?}", at(10, Some(9)));
        // with no figures declared the same run is a held lag outside the operand, which the operand's filter drops, and no address stands
        assert!(!at(10, None).iter().any(|&(a, _, k)| (a, k) == (7, 0)) && addresses(&at(9, None)).is_empty(), "{:?}", at(10, None));
    }

    #[test]
    fn a_run_slips_past_a_figure_s_last_place_onto_the_ground_and_runs_on_from_there() {
        let code = 2i64 << crate::field::READ_BITS;
        // units marked by class 1, the ground class 9: `7 5 4 ⎵ 6 ⏎` then her line `7 5`: the run begun at the line's first place (lag 6)
        // would next read 4, the figure's last place; the run slipped past it (lag 5) reads the ground after it, with the run's agreement
        let classes = [7usize, 5, 4, 9, 6, 1, 7, 5, 9, 6, 0];
        let codes = vec![code; classes.len()];
        let span = Some((0, 6, 0, 2));
        let at = |i: usize, ground: Option<usize>| -> Vec<(usize, i64, usize)> {
            let mut v = FoveaRows::hypothesis_lags_spanned(&classes, &codes, i, false, Some(6), &[], &[], span, false, None, Some(1), false, ground, None);
            v.sort_unstable();
            v
        };
        // kinds: the held lags 0, the mirrors 1, the close 2, Begin(1..4) 3 to 6, End(1..4) 7 to 10, the run begun at an edge 11, the slip 12
        let slip = |v: &[(usize, i64, usize)]| v.iter().filter(|&&(_, _, k)| k == 12).map(|&(a, e, _)| (a, e)).collect::<Vec<_>>();
        assert_eq!(slip(&at(8, Some(9))), vec![(3, 2 * code)], "{:?}", at(8, Some(9)));
        assert!(at(8, Some(9)).iter().any(|&(a, _, k)| (a, k) == (2, 11)), "the standing run still offers the figure's last place");
        // once written, the slipped run runs on, its evidence both stretches' agreement
        assert_eq!(slip(&at(9, Some(9))), vec![(4, 3 * code)]);
        // with no ground declared no slip stands
        assert!(slip(&at(8, None)).is_empty() && slip(&at(9, None)).is_empty());
    }
}
