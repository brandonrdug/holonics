//! **The constitution: the store and its loci.**
//!
//! the material `θ` on `2^(−24)` by block, with the level's field and the glue where a level is grown; `to_text` and `from_text`
//! write and read it line by line (THE_ENGINE §5)
//!
//! Kind: the state every phase reads; no index of its own. Kernels: uploaded whole (`hnn/resident.rs`).
//! Lean: `Foundation/Standing` (retention as a quotient).
//! Atlas: `hnn.field-energy-opening-at-force`, `hnn.field-energy-width-law`, `tower.field-one-region`, `tower.field-pace`,
//! `tower.field-reach-on-clock`.
//! Records: `2026-11-01_THE_PROBLEM_IS_ONE_FIELD…`. The derivations' history is in the records; the items below keep their reasons.

#[allow(unused_imports)]
use crate::field::*;
#[allow(unused_imports)]
use rayon::prelude::*;

/// [definition; agent-inferred, November 1] **The field**: its declaration, its material `Θ`
/// (one vector, the families of [`Loci`] in order), the rings' resident faces and the
/// exponential's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Constitution {
    pub declaration: Declaration,
    pub theta: Vec<i32>,
    pub(crate) layout: Loci,
    /// Each turned slot's period and its ring's phasors on `2^(−30)` (the residues a region within
    /// the reach reads).
    pub(crate) rings: Vec<(usize, Vec<(i64, i64)>)>,
    /// Each turned slot's skin decay `e^(−2π d/n)` on `2^(−30)` at every distance `d` within the
    /// reach ([`skin_decay`]).
    pub(crate) decays: Vec<Vec<i64>>,
    pub(crate) exponential: Exponential,
    /// The exponential's navigator at the material's grain (`2^(−24)`), the temperatures' face (§16.12): its
    /// first sixteen roots are [`Constitution::exponential`]'s.
    pub(crate) fine: Exponential,
    /// The half turn on `2^(−46)`, the turn's faces' navigator.
    pub(crate) pi: i128,
    /// The packets' level of a tower of scales ([`Constitution::scaled_up`]), none for a field on one scale.
    pub scale: Option<Box<Scale>>,
    /// [definition; the lead, November 30] **The symbol's word at first order** ([`crate::field::symbol_word`]): the encoding tables'
    /// shared rows on coprime rings, laid last in the material after the level; none where the tables hold free rows alone.
    pub word: Option<crate::field::symbol_word::SymbolWord>,
    /// [definition; the lead, November 30] **The heard rows in the lift** ([`crate::field::heard`]): the tick and head whose rows carry
    /// their sources' encodings into an open place's lift under a gate, its entries laid last in the material after the word.
    pub heard: Option<crate::field::heard::HeardRows>,
    /// [definition; the lead, November 30, #1314] **The circle bank read through the symbols' chart** ([`crate::field::chart`]): its columns
    /// laid last in the material after the heard rows.
    pub chart: Option<crate::field::chart::ChartRows>,
    /// [definition; the lead, December 1] **The fovea** ([`crate::field::fovea`]): its value map, laid last in the material.
    pub fovea: Option<crate::field::fovea::FoveaRows>,
    /// [definition; the formal thread, December 3] **The walkers** ([`crate::field::walkers`]): the reader as one walk over the written
    /// passage, its rates' rows laid last in the material after the fovea. Where they stand the walk hands the join its shares and its
    /// mass in place of the fovea's hypotheses and switch, and her face votes among the walkers ([`Constitution::voted_terms`]).
    pub walkers: Option<crate::field::walkers::WalkerRows>,
    /// [definition; the Opus lead's order of December 3 (R1)] **The ring** ([`crate::field::ring`]): a closure on rings coprime to the
    /// radix over every place of every region, its rows laid last in the material after the walkers. Where it stands her face at each
    /// compared place is joined by its prediction of the open figure's closing residue.
    pub ring: Option<crate::field::ring::RingRows>,
    /// [measurement; agent-inferred, November 6] Where set, every silent place runs its own per-blank rate past the last arrival
    /// too (the clock before §16.47's one-rate stretch), a declared comparison; not part of the state.
    pub per_blank_clock: bool,
    /// [definition; agent-inferred, November 6, the unified-theory reading of 10:31] Where set, **past the last arrival a silent
    /// place runs at the bare rate** (`κ = 1`, §16.28) and returns nothing: nothing arrives there, so no guessed duration
    /// drives its clock; between arrivals each blank keeps its expected duration (§16.44). Not part of the state.
    pub bare_stretch: bool,
    /// [measurement; agent-inferred, November 13, G161] Where set, **the read's mirror at uniform strength** `s_h` a head on `2^(−16)`: after
    /// each tick but the last, `x_j ← x_j − release(s_h μ_j, 16)` summed over the heads ([`Constitution::mirror_route`], every head's mirror read from
    /// the state the tick left), a reading at finite strength before the stage is a law; not part of the state, and no reverse reads it.
    pub mirror_strength: Option<Vec<i64>>,
    /// [measurement; the lead, November 16 23:00Z; the record of the lock, §4.5] Where set, **an open row carries its lock along the ticks**:
    /// with `γ` on `2^(−30)`, a listener's lock on source `j` at unit gain is `S^(k) = s^(k) + release(γ S^(k−1), 30)` (its fresh lock and what
    /// the row carried of the same source from the tick before), read through the temperature and the falloff as the fresh lock is,
    /// `z = T S − falloff`. A reading at a set `γ` of what a row that keeps its evidence does, before the stage is a law: not part of the
    /// state, and no reverse reads it.
    pub lock_carry: Option<i64>,
    /// [measurement; the lead, November 21, the leak's founding record's reads B1 to B5] Where set, **a lane leak at a set strength** `δ = n 2^(−b)`
    /// (`(n, b)`): after each tick, `x ← x − release(n x_began, b)` over every entry, `x_began` the state the tick began from, so the tick is
    /// `x ← (1 − δ) x + g` (the law founded at `δ = 0` is the built tick). A ruler's read of the leak before its stage is built: not part of the
    /// state, and no reverse reads it.
    pub ruler_leak: Option<(i64, u32)>,
    /// [measurement; the lead, November 21, the formal thread's check of 02:52Z] Where set with [`Constitution::ruler_leak`], the ruler's leak holds
    /// the pass's opening, `x ← x − release(n (x_began − x⁰), b)`, as the lane leak's law does.
    pub ruler_leak_hold: bool,
    /// [measurement; the lead, November 21, the formal thread's reads S1 and S2] Where set, **the circles' scan carries its residue**: the chain's
    /// state is kept 48 bits finer than the operand (`Q*`, the orbit released once at each read, `release.transported-residue`), and each site's
    /// operand is that orbit released to `2^(−16)`. A ruler's read of the scan's per-step section: not part of the state, and no reverse reads it.
    pub ruler_scan_carry: bool,
    /// [measurement; the lead, November 21, the reach] Where set, **a head's friction of distance as a ruler sets it**: entry `2 h + kind` (kind
    /// one a listener) on `2^(−16)` bits an octave, so a source `d` places from its receiver scores `ψ ⌊log₂ d⌋` lower on top of the falloff
    /// that stands (a turned head's octave of distance, a still head's octave of its class's count), and an octave's crowd `ψ` times its
    /// level lower. The finite difference of a code under it is the slope a friction founded at zero would have (atlas
    /// `wave.matched-friction-reach`), read before the stage is a law: not part of the state, and no reverse reads it.
    pub ruler_friction: Option<Vec<i64>>,
    /// [measurement; the lead, November 24] Each turned slot's skin denominator where a ruler fades its rings
    /// ([`Constitution::set_ruler_fade`]); `None` at one e-fold a radian. Not part of the state.
    pub ruler_skin_k: Option<Vec<i128>>,
    /// [measurement; the lead, November 24, the calendar record §5 ("a turn that counts her units and a fade that forgets across them are
    /// one number today")] Where set, a paced head's pairs and crowds fade by their places' distance while their frames turn on her clock:
    /// the skin's argument parted from the turn's. A ruler's setting on a clone of the field (`read-reach`'s `skin:places`); the moments keep
    /// their paced skin. Not part of the state.
    pub ruler_skin_places: bool,
    /// [measurement; theory, November 25, what a region hands the next] **A ruler's cut of a passage read by two streams**: `(c, crosses)`.
    /// Every place from `c` on is read as a region that begins at `c` would read it (its heads meet no site before `c`, its strand
    /// contacts no mate before `c`, its circles start at rest at `c`, its moments, its opening and its level hold nothing before `c`),
    /// except for what `crosses` names, each kept as the whole passage's forward has it. Five stores: [`CUT_MOMENTS`], the rings'
    /// moments and the opening's rows of the places before; [`CUT_CIRCLES`], the carry circles' charges at the cut; [`CUT_NEAR`], the
    /// near field's sites and the strand mates across the cut; [`CUT_CROWDS`], the octave crowds before the cut that the law gives a
    /// definite receiver; [`CUT_LEVEL`], the level's epochs before the cut. Two ways of hearing a site before the cut one by one:
    /// [`CUT_CLASSES`], by address (the sites in the receiver's probed classes), and [`CUT_SHARP`], an open place hearing every site
    /// (the law's). [`CUT_OPEN_CROWDS`] gives an open place the octave crowds before the cut, which the law does not; and
    /// [`CUT_UNTENDED`] holds every site before the cut at its opening through the ticks, meeting no source: the passage before the cut
    /// as terrain. With none it is the region from `c` read alone, up to the rounding of a place's frame; with the five stores and
    /// [`CUT_SHARP`] it is the law, bit for bit (the two controls the read is held to). A reading of what carries what a place takes
    /// from before a cut, before anything is carried across one: not part of the state, forwards only, and no reverse reads it.
    pub ruler_cut: Option<(usize, u16)>,
    /// [definition; the lead, November 24] Each turned slot's skin denominator formed from the fade its material holds
    /// ([`Declaration::fade`], [`Constitution::refresh_fade`]); `None` on a field whose rings do not hold their fades. Derived from the
    /// material, so no part of the state's text.
    pub fade_skin_k: Option<Vec<i128>>,
    /// [definition; the lead, November 25] Each turned slot's second skin denominator and its decays at a whole distance, formed from the
    /// second fade the material holds ([`Declaration::twin`], [`Constitution::refresh_fade`]); empty on a field whose rings hold no second
    /// fade. Derived from the material, so no part of the state's text.
    pub twin_skin_k: Vec<i128>,
    pub(crate) twin_decays: Vec<Vec<i64>>,
    /// [measurement; the lead, November 21, the precision pass's G-W3] Where set, **every state rounded to `2^(−g)` after each tick** of a
    /// passage read by two streams: `x ← release(x, 16 − g) ≪ (16 − g)` over every site, `x` on the state's `2^(−16)`. A ruler's read of how
    /// many of the state's places the code reads: not part of the state, and no reverse reads it.
    pub ruler_state_grain: Option<u32>,
    /// [measurement; the lead, November 22, the second precision pass's G-R4] Where set to `(j, k, relative)`, **lane `j` of every site's
    /// state rounded after each tick** of a passage read by two streams, the other lanes kept: a lane is the `j`-th of the
    /// `Declaration::lanes` equal blocks of a site's `D` coordinates, the block the readout reads as a ratio to its own power. With
    /// `relative` the lane is rounded to the power of two `k` places under that site's own lane's root mean square at that tick; without
    /// it, `k` places are dropped from the state's `2^(−16)` (a place under the point, or over it past 16). A ruler's read of how many of a
    /// lane's places the code reads and from which unit they count: not part of the state, and no reverse reads it.
    pub ruler_lane_grain: Option<(usize, u32, bool)>,
    /// [measurement; the lead, November 18, the frontier record §5] **What an open receiver hears far, as a ruler reads it**: `0`, the law
    /// (every definite site past its near field, each sharply, [`crate::contact::ClassLists::support`]); `1`, as a definite receiver hears
    /// (the definite members of its probe's classes sharply and each octave's crowd at its mean word); `2`, its near field alone; `4`, the
    /// law's hearing in one read with the level unheard; `3`, as `4` with every site hearing only what stands before it (the moments' and
    /// the opening's after rows absent, the support, the crowds and the strand's contacts one side), each site keeping its kind. A reading of
    /// which sources carry what a place at the frontier takes from many known places, before a read that compares every place at its
    /// frontier is built: not part of the state, and no reverse reads it (a forward under `1` or `2` is never returned).
    /// [November 18, the known stream's trial] Two more split what `3` leaves out: `5`, the law's hearing in one read with the level heard
    /// (so `4` less `5` is the level's part and `5` less the law the second read's); `6`, as `3` with the field's second read kept (each
    /// silent site opened on the shares of the face its first read gave it, which under one-sided hearing changes the open places alone).
    /// Two more read what the strand's own contacts carry to the frontier in a known stream: `7`, as `3` with every carry circle at rest;
    /// `8`, as `3` with every plain strand contact unmet. Forwards only. And `9`, as `3` with the strand's odd contacts facing the past
    /// ([`crate::field::Region::past`]), the forward a card's batch of such regions runs under.
    pub ruler_far: u8,
    /// [measurement; the lead, November 18, the record of the two streams §10] **How a ruler's forward hears the level**, to read by which
    /// path the level reaches a place at the frontier before the level is made one-sided: `0`, as the law or [`Constitution::ruler_far`]
    /// has it. Under the law's hearing in one read with the level heard (`ruler_far` at `5`): `1`, no open place takes a prolonged row
    /// (the level reaches it through the known places' states alone); `2`, every place reads the epoch before its own, the first epoch's
    /// places none (the delay a one-sided level has, by itself); `3`, the open places alone read the epoch before their own. Under a
    /// known stream (`ruler_far` at `3`): `4`, **the level made one-sided, as designed**: the news is the retarded opening's, a place is
    /// a site where no earlier place within a section of news carries news as large ([`crate::field::level_anchors_before`]), the
    /// level's ticks hear only the epochs before, and every place reads the epoch before its own; `5`, the law's level (its cut and
    /// each place's own epoch) over the known stream's ticks, which no stream could run (a known place then reads places after it
    /// through its epoch) and which bounds what a one-sided level can hand the frontier on the state read. Forwards only: no reverse
    /// reads it, and it is not part of the state.
    pub ruler_level: u8,
    /// [measurement; the lead, December 2, the formal thread's G46] Where set, **an act's edges held at offsets** `(H, L)`: under the acts'
    /// edges ([`crate::field::fovea::FoveaRows::edged`]) an act with no earlier act to map it takes its operand as `[q + H, a − L)` in
    /// place of the news change points, `q` its question's first place and `a` its own. A ruler standing in for a held offset; never read
    /// from or written to a state.
    pub ruler_edges: Option<(usize, usize)>,
    /// [measurement; agent-inferred, November 13, G176; the ring record's §4] Where set, **the release marked in the opening at strength**
    /// `α` on `2^(−16)`: an open, silent site `s` with `marks[s]` (the face a read before gave it, its shares) opens on `E(∗) +
    /// release(α (release(Σ_c w_c E(c), 16) − E(∗)), 16)` in each encoding its row enters ([`Constitution::opening_term`]), and stays silent
    /// everywhere else (no voice, no moment, no clock of its own): the opening's part of the carried release, a ruler of the law's
    /// response along its strength before the strength is a part. Not part of the state, and no reverse reads it.
    pub mark: Option<(i64, Vec<Option<Shares>>)>,
}

impl Constitution {
    /// [the lead, November 30] Where the carry circles' biases stand in the material (`q_b` a circle, then `ℓ_b` a circle), for a founding's check.
    pub fn carry_bias_at(&self) -> usize {
        self.layout.carry_bias
    }

    /// [the lead, November 30] Where the carry circles' turn rows stand (then their leak rows), for a founding's rates.
    pub fn carry_rows_at(&self) -> usize {
        self.layout.carry
    }

    /// [the lead, November 30] Where the contacts' drives and readout stand: `a`, `a`'s biases, `b`, `b`'s biases and `W` (`W[r · f + e]`),
    /// for a founding's rates.
    pub fn contact_charts_at(&self) -> (usize, usize, usize, usize, usize) {
        let l = &self.layout;
        (l.a, l.a_bias, l.b, l.b_bias, l.w)
    }

    /// [the lead, November 30] Where a pumped field's pump rows and biases stand (`None` where the circles are not pumped).
    pub fn pump_at(&self) -> Option<(usize, usize)> {
        self.declaration.pump.then_some((self.layout.pump, self.layout.pump_bias))
    }

    /// **The founding configuration** (agent-inferred, November 1), read from a declared exterior
    /// key stream (four bytes a key, a signed 32-bit integer read as a uniform draw on `[−1, 1)`):
    /// the encoding and both strand contacts uniform on `[−1, 1)` at every class, their unresolved
    /// rows at zero (a site whose class has not arrived carries no word); the key chart `W_k`, the
    /// value chart `V`, both pair drives `W_a, W_b` and the probe chart `W_p` uniform on `±√(3/D)`,
    /// each its own keyed draw, so each read of a unit-power face opens at unit power and a probe is
    /// founded apart from the key it meets (the module doc); the moment's chart into the face `C` uniform on `±√(3/2T)`
    /// at the turned modes (§16.22), drawn last; the current's return `O`, the contact's return `W_c`, the
    /// readout and every bias at zero, so the field opens on the flat face and each tick on the
    /// identity.
    pub fn found(declaration: Declaration, keys: &[u8]) -> Result<Self> {
        declaration.admit()?;
        if declaration.carry > 0 {
            // [theory, November 11 17:25] The circles are grown onto a founded field, their `W` columns at zero ([`Constitution::with_carry`]).
            return refuse("a founding with carry circles (they are grown onto a founded field, Constitution::with_carry)");
        }
        if declaration.triads > 0 {
            // [theory, November 12, the triad record §4] The triads are grown onto a field, their return at zero ([`Constitution::with_triads`]).
            return refuse("a founding with triads (they are grown onto a founded field, Constitution::with_triads)");
        }
        let layout = Loci::new(&declaration);
        let mut theta = vec![0i32; layout.len];
        let mut cursor = 0usize;
        let mut draw = || -> Result<i64> {
            let word = keys.get(cursor..cursor + 4).ok_or(TowerError::Refused("fewer key bytes than the field's founding reads"))?;
            cursor += 4;
            Ok(i32::from_be_bytes([word[0], word[1], word[2], word[3]]) as i64)
        };
        let mut uniform = |slice: &mut [i32], num: u128, den: u128, bits: u32| -> Result<()> {
            for v in slice.iter_mut() {
                let k = draw()? as i128;
                let scaled = (k * ((num << bits) / den) as i128) >> 31;
                *v = fit32(scaled, "a founded value outgrew its 32-bit carrier")?;
            }
            Ok(())
        };
        let (dw, a) = (declaration.width, declaration.alphabet);
        let m2 = 2 * declaration.complex();
        let f = declaration.contacts;
        for start in [layout.enc, layout.before, layout.after] {
            uniform(&mut theta[start..start + a * dw], 1, 1, FACE_BITS)?;
        }
        // √(3/D) as (√3·2^16)/(√D·2^16), each square root on 2^(−16).
        let (three, dd) = chart_scale(dw);
        for start in [layout.q, layout.v] {
            uniform(&mut theta[start..start + m2 * dw], three, dd, MATERIAL_BITS)?;
        }
        for start in [layout.a, layout.b] {
            uniform(&mut theta[start..start + f * dw], three, dd, MATERIAL_BITS)?;
        }
        // [agent-inferred, November 2, §16.19] Every receiver's probe is its own keyed draw, after the key's, the value's
        // and the pair drives' (so their draws stand as before). Why not the key itself (the founding until
        // November 2): a probe equal to its key meets, from the founding, the sites whose word is its own, and so
        // the crowned contact was handed to the field rather than located by it.
        uniform(&mut theta[layout.probe..layout.probe + m2 * dw], three, dd, MATERIAL_BITS)?;
        // [agent-inferred, November 2, §16.22] The moment's chart into the face is a read of the moments, drawn last (so
        // every earlier draw stands) at `±√(3/2T)` over its `2T` moment reals, so a moment at unit power opens a unit-power
        // term; a still mode's column carries no moment and opens at zero. The moment encodings open at zero, so the
        // founding's faces are as before, and the chart gives the encodings a covector from the face's first deposit.
        let tm = declaration.moment_modes();
        if tm > 0 {
            let (three_m, dd_m) = chart_scale(2 * tm);
            let n = declaration.modes;
            let carries: Vec<bool> = (0..m2).map(|k| declaration.carries_moment((k % declaration.complex()) / n)).collect();
            for o in 0..dw {
                for (k, &on) in carries.iter().enumerate() {
                    if on {
                        uniform(&mut theta[layout.moment_face + o * m2 + k..layout.moment_face + o * m2 + k + 1], three_m, dd_m, MATERIAL_BITS)?;
                    }
                }
            }
        }
        // The temperatures open at their derived gains (§15.10), `T = 2^(−β)`, held as `log₂ T = −β` (§16.12).
        for h in 0..declaration.heads {
            for (kind, beta) in [(0usize, declaration.score_shift()), (1, declaration.listen_shift())] {
                theta[layout.temper + 2 * h + kind] = fit32((-beta as i128) << MATERIAL_BITS, "a founded temperature outgrew its 32-bit carrier")?;
            }
        }
        Ok(Self::with_theta(declaration, theta))
    }

    /// A head's temperature for a receiver of `kind` (0 a class receiver, 1 a listener) on `2^(−24)`, read from
    /// its logarithm ([`temperature_of`]).
    pub fn temper(&self, h: usize, listens: bool) -> Result<i128> {
        temperature_of(self.theta[self.layout.temper + 2 * h + usize::from(listens)], &self.fine)
    }

    /// [definition; the lead, November 21] **A head's friction of distance** for a receiver of `kind` (one a listener) on `2^(−16)` bits an
    /// octave ([`Declaration::friction`]; zero where the field has none), with a ruler's beside it where one is set
    /// ([`Constitution::ruler_friction`]).
    pub fn friction(&self, h: usize, listens: bool) -> i128 {
        let k = 2 * h + usize::from(listens);
        let law = if self.declaration.friction { i128::from(self.theta[self.layout.friction + k]) } else { 0 };
        law + self.ruler_friction.as_ref().map_or(0, |f| i128::from(f[k]))
    }

    /// Each turned slot's skin decay on `2^(−30)` at every distance within the reach (a
    /// realization's resident face).
    pub fn decays(&self) -> &[Vec<i64>] {
        &self.decays
    }

    /// [definition; agent-inferred, November 1] **The skin decay of local mode `l` of head `h` across
    /// `d` sites** (the dispersing field's §12) and the bits it is carried on: `e^(−2π d/n_m)` on
    /// `2^(−30)` in a turned head, one e-fold a radian of turn; in a still head (period infinite) the
    /// exact `1`, carried on no bits, so a still head's sums are the bare ones (the same integers a
    /// `2^30` on `2^(−30)` would release to).
    pub(crate) fn decay(&self, h: usize, l: usize, d: usize) -> (i128, u32) {
        let dd = &self.declaration;
        let set = h % dd.frames;
        if set < dd.still || dd.is_depth(h) {
            return (1, 0);
        }
        (self.decays[l * (dd.frames - dd.still) + set - dd.still][d] as i128, MOVE_BITS)
    }

    /// [definition; agent-inferred, November 2] **The skin across a pair** (§16, Law 1): local mode `l` of head
    /// `h` between sites `i` and `j`, `e^(−2π |σ_h(i) − σ_h(j)|/n)` on a head that reads a pace (its byte distance's
    /// [`Constitution::decay`] where the pace is plain), the exact `1` on a still head.
    pub(crate) fn pair_decay(&self, paces: &Paces, h: usize, l: usize, i: usize, j: usize) -> (i128, u32) {
        self.pair_decay_placed(paces, h, l, i, j, i.abs_diff(j))
    }

    /// [`Constitution::pair_decay`] of a pair whose clocks are `paces`' at `i` and `j` and whose places stand `gap` apart (their
    /// indices' distance, but for an open place of a strand's second stream).
    pub(crate) fn pair_decay_placed(&self, paces: &Paces, h: usize, l: usize, i: usize, j: usize, gap: usize) -> (i128, u32) {
        match paces.row.get(h).copied().flatten() {
            Some(p) if !paces.plain[p] && !self.declaration.is_depth(h) && !self.ruler_skin_places => (self.skin(self.slot(h, l), paces.sigma[p][i] as i128 - paces.sigma[p][j] as i128) as i128, MOVE_BITS),
            _ => self.decay(h, l, gap),
        }
    }

    /// [the boundary chart] The skin across a pair whose receiver `i` stands on the clock it holds before its own symbol arrives (`rx`) and
    /// whose source `j` stands on its own (`paces`): [`Constitution::pair_decay`] between the two clocks.
    pub(crate) fn pair_decay_between(&self, rx: &Paces, i: usize, paces: &Paces, j: usize, h: usize, l: usize) -> (i128, u32) {
        match paces.row.get(h).copied().flatten() {
            Some(p) if !paces.plain[p] && !self.declaration.is_depth(h) && !self.ruler_skin_places => (self.skin(self.slot(h, l), rx.sigma[p][i] as i128 - paces.sigma[p][j] as i128) as i128, MOVE_BITS),
            _ => self.decay(h, l, i.abs_diff(j)),
        }
    }

    /// The skin of an octave's crowd from site `i` (§14.10, §16): its byte distance `2^ℓ`'s, or on a paced head
    /// the skin to the place `2^ℓ` away on the crowd's side (inside the region wherever the octave is).
    pub(crate) fn octave_decay(&self, paces: &Paces, h: usize, l: usize, i: usize, level: u32, right: bool) -> (i128, u32) {
        match paces.row.get(h).copied().flatten() {
            Some(p) if !paces.plain[p] && !self.declaration.is_depth(h) && !self.ruler_skin_places => {
                let k = if right { i + (1 << level) } else { i - (1 << level) };
                (self.skin(self.slot(h, l), paces.sigma[p][i] as i128 - paces.sigma[p][k] as i128) as i128, MOVE_BITS)
            }
            _ => self.decay(h, l, 1 << level),
        }
    }

    /// The material's families, each `(start, len, grain)`.
    pub fn families(&self) -> &[(usize, usize, u32)] {
        &self.layout.families
    }

    /// The material's layout.
    /// [definition; the lead, December 2, the formal thread's G51] **A head's strand face** ([`crate::field::fovea::FoveaRows::head_face`]):
    /// `m = Σ_(q ≤ t < s₀) Ĝ(t − q)⁻¹ E(u_t)`, each turned mode's moment encoding of the symbol (the strands' `E⁺` row of its class)
    /// turned back by its ring's phase `t − q` places, the products released once a term to `2^(−16)`, read without the rings' fade (an
    /// epoch read whole at its close); `D` wide, its first `2T` coordinates the face's real parts then its imaginary parts, the rest zero.
    pub fn head_face(&self, classes: &[usize], q: usize, s0: usize) -> Vec<i32> {
        let d = &self.declaration;
        let (n, tm, dw) = (d.modes, d.moment_modes(), d.width);
        let mut out = vec![0i32; dw];
        if tm == 0 || 2 * tm > dw {
            return out;
        }
        let row = |u: usize| -> &[i32] { let at = self.layout.moment_before + u * 2 * tm; &self.theta[at..at + 2 * tm] };
        for h in (0..d.heads).filter(|&h| d.carries_moment(h) && !d.is_depth(h)) {
            for li in 0..n {
                let idx = d.moment_index(h) + li;
                let (period, ring) = &self.rings[self.slot(h, li)];
                let (mut re, mut im) = (0i128, 0i128);
                for t in q..s0.min(classes.len()) {
                    let e = row(classes[t]);
                    let k = (t - q) % (*period).max(1);
                    let Some(&(c, sn)) = ring.get(k) else { continue };
                    // conj(ring) · E: (c − i sn)(er + i ei)
                    let (er, ei) = (i128::from(e[idx]), i128::from(e[tm + idx]));
                    re += release(i128::from(c) * er + i128::from(sn) * ei, MOVE_BITS);
                    im += release(i128::from(c) * ei - i128::from(sn) * er, MOVE_BITS);
                }
                out[idx] = re.clamp(i128::from(i32::MIN), i128::from(i32::MAX)) as i32;
                out[tm + idx] = im.clamp(i128::from(i32::MIN), i128::from(i32::MAX)) as i32;
            }
        }
        out
    }

    pub fn layout(&self) -> &Loci {
        &self.layout
    }

    /// The field as text: its head line, then its material on one line.
    /// The field as text: its declaration and its material, each on one line; a level adds a line `level H split`, the
    /// level's field's lines and the glue's one.
    pub fn to_text(&self) -> String {
        let theta: Vec<String> = self.theta.iter().map(i32::to_string).collect();
        let mut out = format!("{}\n{}\n", self.declaration.to_text(), theta.join(" "));
        if let Some(s) = &self.scale {
            let glue: Vec<String> = s.glue.iter().map(i32::to_string).collect();
            let bank = if s.bank.is_empty() { String::new() } else { format!(" bank {}", s.bank.iter().map(u32::to_string).collect::<Vec<_>>().join(",")) };
            let face = s.face.map_or(String::new(), |p| format!(" face {} {}{}{}{}{}{}", p[0], p[1], if s.join { " join" } else { "" }, if s.face_through { " through" } else { "" }, if s.face_count { " count" } else { "" }, if s.face_bank { " bankface" } else { "" }, s.unit_bank.map_or(String::new(), |a| format!(" unitbank {a}"))));
            out.push_str(&format!("level {} {}{}{}{}{face}{bank}\n{}{}\n", s.harmonics, s.split, if s.strand { " strand" } else { "" }, if s.receipt { if s.inside { " receipt inside" } else { " receipt" } } else { "" }, if s.lane { if s.rowless { " lane rowless" } else { " lane" } } else if s.rowless { " rowless" } else { "" }, s.coarse.to_text(), glue.join(" ")));
            // [the lead, November 27] The level's founded units on their own lines after the glue, where it holds them ([`Scale::units`]).
            if let Some(u) = &s.units {
                out.push_str(&u.to_text());
            }
        }
        // [the lead, November 30] The symbol's word last, its periods' line and its rows' line ([`Constitution::word`]).
        if let Some(w) = &self.word {
            let rows: Vec<String> = w.rows.iter().map(i32::to_string).collect();
            out.push_str(&format!("word {}{}{}\n{}\n", w.periods.iter().map(usize::to_string).collect::<Vec<_>>().join(" "), match w.tables { 5 => " five", 6 => " six", _ => "" }, if w.pure { " pure" } else { "" }, rows.join(" ")));
            if let Some(k) = &w.key {
                out.push_str(&format!("key {}\n", k.iter().map(usize::to_string).collect::<Vec<_>>().join(" ")));
            }
        }
        // [the lead, November 30] The heard rows last ([`Constitution::heard`]).
        if let Some(h) = &self.heard {
            out.push_str(&h.to_text());
        }
        // [the lead, November 30] The chart last ([`Constitution::chart`]).
        if let Some(c) = &self.chart {
            out.push_str(&c.to_text());
        }
        // [the lead, December 1] The fovea last ([`Constitution::fovea`]).
        if let Some(f) = &self.fovea {
            out.push_str(&f.to_text());
        }
        // [the formal thread, December 3] The walkers last ([`Constitution::walkers`]).
        if let Some(w) = &self.walkers {
            out.push_str(&w.to_text());
        }
        // [the Opus lead's order of December 3 (R1)] The ring after them ([`Constitution::ring`]).
        if let Some(r) = &self.ring {
            if !out.ends_with('\n') {
                out.push('\n');
            }
            out.push_str(&r.to_text());
            // its last line ends the field's text: what a learner writes after the field begins a line of its own
            out.push('\n');
        }
        out
    }

    pub fn from_text(text: &str) -> Result<Self> {
        Self::from_lines(&mut text.lines().peekable())
    }

    /// A field read from its text's lines ([`Constitution::to_text`]), the lines after it left unread.
    pub fn from_lines<'a>(lines: &mut std::iter::Peekable<impl Iterator<Item = &'a str>>) -> Result<Self> {
        let d = Declaration::from_text(lines.next().unwrap_or(""))?;
        let theta = read_numbers::<i32>(lines.next())?;
        if theta.len() != Loci::new(&d).len {
            return refuse("a field's material that is not its declaration's length");
        }
        let mut field = Self::with_theta(d, theta);
        // [November 13, G145] A `scale` line held the packets of November 3, a superseded prototype: it is refused, never read as a level.
        if lines.peek().is_some_and(|l| l.starts_with("scale ")) {
            return refuse("a packets' scale (retired November 13 for the level above): found the level again");
        }
        if let Some(head) = lines.peek().copied().filter(|l| l.starts_with("level ")) {
            lines.next();
            // [the lead, November 23] The word `receipt` after the two counts, where the level is compared at its own grain ([`Scale::receipt`]).
            // [the lead, November 27] The word `bank` and its periods last, where the level holds a slow store ([`Scale::bank`]).
            let (head, bank) = match head.rsplit_once(" bank ") {
                Some((h, periods)) => (h, periods.split(',').map(|w| w.parse::<u32>().map_err(|_| TowerError::Refused("a level's bank that is not its periods"))).collect::<Result<Vec<u32>>>()?),
                None => (head, Vec::new()),
            };
            // [the lead, November 28] The word `face` and its two periods before `bank`, where the level has its face ([`Scale::face`]).
            // [the lead, November 28] The word `join` after the face's periods, where the level joins her face ([`Scale::join`]).
            // [the lead, November 28] The word `through` last after them, where the face's covector reaches the level's own loci
            // ([`Scale::face_through`]).
            // [the lead, November 29] The word `count` after them and before `bankface`, where the face counts the units met in the passage
            // ([`Scale::face_count`]).
            // [the lead, November 29] The words `unitbank A` last after them, where the unit bank joins her face ([`Scale::unit_bank`]).
            let (head, face, join, face_through, face_count, face_bank, unit_bank) = match head.rsplit_once(" face ") {
                Some((h, p)) => {
                    let (p, unit_bank) = match p.rsplit_once(" unitbank ") {
                        Some((q, a)) => (q, Some(a.parse::<usize>().map_err(|_| TowerError::Refused("a unit bank whose alphabet is not a count"))?)),
                        None => (p, None),
                    };
                    let face_bank = p.ends_with(" bankface");
                    let p = p.strip_suffix(" bankface").unwrap_or(p);
                    let face_count = p.ends_with(" count");
                    let p = p.strip_suffix(" count").unwrap_or(p);
                    let face_through = p.ends_with(" through");
                    let p = p.strip_suffix(" through").unwrap_or(p);
                    let join = p.ends_with(" join");
                    let p = p.strip_suffix(" join").unwrap_or(p);
                    let w: Vec<usize> = p.split(' ').map(|x| x.parse::<usize>().map_err(|_| TowerError::Refused("a level's face that is not two periods"))).collect::<Result<_>>()?;
                    let [p0, p1] = w[..] else { return refuse("a level's face that is not two periods") };
                    (h, Some([p0, p1]), join, face_through, face_count, face_bank, unit_bank)
                }
                None => (head, None, false, false, false, false, None),
            };
            // [the lead, November 24] The word `lane` last, where the fine field's last lane is the level's own ([`Scale::lane`]).
            // [the lead, November 28] The word `rowless` last before the face, where the row is out ([`Scale::rowless`]).
            let rowless = head.ends_with(" rowless");
            let head = head.strip_suffix(" rowless").unwrap_or(head);
            let lane = head.ends_with(" lane");
            let head = head.strip_suffix(" lane").unwrap_or(head);
            // [the lead, November 26] The word `inside` after `receipt`, where the receipt's pull stays in the level ([`Scale::inside`]).
            let inside = head.ends_with(" receipt inside");
            let head = head.strip_suffix(" inside").filter(|_| inside).unwrap_or(head);
            let receipt = head.ends_with(" receipt");
            let head = head.strip_suffix(" receipt").unwrap_or(head);
            // [the lead, November 27] The word `strand` after the two counts, where the level's unit is its epoch's strand face ([`Scale::strand`]).
            let strand = head.ends_with(" strand");
            let counts = head.strip_suffix(" strand").unwrap_or(head);
            let words: Vec<usize> = counts.split(' ').skip(1).map(|w| w.parse::<usize>().map_err(|_| TowerError::Refused("a level's line that is not two counts"))).collect::<Result<_>>()?;
            let [harmonics, split] = words[..] else { return refuse("a level's line that is not two counts") };
            let coarse = Self::from_lines(lines)?;
            let glue = read_numbers::<i32>(lines.next())?;
            let (.., len) = crate::field::scale::glue_len(harmonics, field.declaration.width, coarse.declaration.width);
            let before = crate::field::scale::glue_before_len(harmonics, field.declaration.width, coarse.declaration.width);
            let banked = crate::field::scale::glue_bank_len(harmonics, field.declaration.width, coarse.declaration.width, bank.len());
            let d1c = coarse.declaration.width;
            let faced = face.map_or(0, |p| crate::field::unit_face::face_len(p, d1c) + if join { crate::field::unit_join::JOIN_LEN } else { 0 } + if face_count { crate::field::unit_count::COUNT_OCTAVES } else { 0 } + if face_bank { d1c * 2 * bank.len() * d1c } else { 0 } + unit_bank.map_or(0, |a| crate::field::unit_bank::bank_len(p, d1c, a)));
            if (glue.len() != len && glue.len() != len + before + banked + faced) || ((banked > 0 || faced > 0) && glue.len() == len) || harmonics == 0 || split == 0 || split >= field.declaration.ticks || !field.declaration.opening {
                return refuse("a level's glue that is not its declaration's length, a split outside the ticks, or a field without the opening's block");
            }
            let units = if lines.peek().is_some_and(|l| l.starts_with("units ")) { Some(crate::field::units::Units::from_lines(lines)?) } else { None };
            if face.is_some() && units.as_ref().map(|u| u.periods) != face {
                return refuse("a level's face whose periods are not its unit store's rings");
            }
            field.scale = Some(Box::new(Scale { harmonics, split, coarse, glue, receipt, inside, strand, bank, lane, units, face, join, face_through, rowless, face_count, face_bank, unit_bank }));
        }
        // [the lead, November 30] The symbol's word after the level, where the field holds one ([`Constitution::word`]).
        if let Some(head) = lines.peek().copied().filter(|l| l.starts_with("word ")) {
            lines.next();
            let pure = head.ends_with(" pure");
            let head = head.strip_suffix(" pure").unwrap_or(head);
            let tables = if head.ends_with(" six") { 6 } else if head.ends_with(" five") { 5 } else { 3 };
            let head = head.strip_suffix(" six").or_else(|| head.strip_suffix(" five")).unwrap_or(head);
            let periods: Vec<usize> = head.split(' ').skip(1).map(|w| w.parse::<usize>().map_err(|_| TowerError::Refused("a word whose periods are not counts"))).collect::<Result<_>>()?;
            let rows = read_numbers::<i32>(lines.next())?;
            let widths: Vec<usize> = field.word_tables(tables).ok_or(TowerError::Refused("a word on six tables over a level with no unit bank"))?.iter().map(|t| t.1).collect();
            if !crate::field::symbol_word::periods_lawful(&periods) || rows.len() != crate::field::symbol_word::word_len(&periods, &widths) {
                return refuse("a word whose periods are not pairwise coprime or whose rows are not its periods' length");
            }
            let key = match lines.peek().copied().and_then(|l| l.strip_prefix("key ")) {
                Some(k) => {
                    lines.next();
                    let k: Vec<usize> = k.split(' ').map(|w| w.parse::<usize>().map_err(|_| TowerError::Refused("a word's key that is not residues"))).collect::<Result<_>>()?;
                    if !crate::field::symbol_word::key_lawful(&periods, field.declaration.alphabet, &k) {
                        return refuse("a word's key that is not a residue under each ring's period for every symbol");
                    }
                    Some(k)
                }
                None => None,
            };
            field.word = Some(crate::field::symbol_word::SymbolWord { periods, rows, pure, tables, key });
        }
        // [the lead, November 30] The heard rows after the word, where the field holds them ([`Constitution::heard`]).
        if let Some(head) = lines.peek().copied().filter(|l| l.starts_with("heard ")) {
            lines.next();
            // (a third word `shares` where the row joins as a second face, [`crate::field::heard::HeardJoin`])
            // (and after it `weave T:H …`, the strings woven with the block's own, [`crate::field::heard::HeardRows::weave`])
            let (head, weave) = match head.split_once(" weave ") {
                Some((h, w)) => (h, w.split(' ').map(|th| th.split_once(':').and_then(|(t, h)| Some((t.parse::<usize>().ok()?, h.parse::<usize>().ok()?))).ok_or(TowerError::Refused("a woven string that is not TICK:HEAD"))).collect::<Result<Vec<_>>>()?),
                None => (head, Vec::new()),
            };
            let (counts, join) = match (head.strip_suffix(" shares"), head.strip_suffix(" fovea")) {
                (Some(rest), _) => (rest, crate::field::heard::HeardJoin::Shares),
                (None, Some(rest)) => (rest, crate::field::heard::HeardJoin::Fovea),
                (None, None) => (head, crate::field::heard::HeardJoin::Rows),
            };
            let w: Vec<usize> = counts.split(' ').skip(1).map(|x| x.parse::<usize>().map_err(|_| TowerError::Refused("heard rows whose tick and head are not counts"))).collect::<Result<_>>()?;
            let [tick, h] = w[..] else { return refuse("heard rows that are not a tick and a head") };
            let gate = read_numbers::<i32>(lines.next())?;
            let (ticks, heads) = (field.declaration.ticks, field.declaration.heads);
            if tick >= ticks || h >= heads || gate.len() != crate::field::heard::HeardRows::len_for(field.declaration.width, join, weave.len()) || weave.iter().enumerate().any(|(i, &(t, hh))| t >= ticks || hh >= heads || (t, hh) == (tick, h) || weave[..i].contains(&(t, hh))) || (!weave.is_empty() && join != crate::field::heard::HeardJoin::Shares) {
                return refuse("heard rows outside the ticks or heads, a gate that is not the lift's width and one (and a grip a string), or a weave off the second face");
            }
            field.heard = Some(crate::field::heard::HeardRows { tick, head: h, gate, join, weave });
        }
        // [the lead, November 30] The chart after the heard rows ([`Constitution::chart`]).
        if let Some(head) = lines.peek().copied().filter(|l| l.starts_with("chart ")) {
            lines.next();
            let w: Vec<usize> = head.split(' ').skip(1).map(|x| x.parse::<usize>().map_err(|_| TowerError::Refused("a chart whose counts are not counts"))).collect::<Result<_>>()?;
            let [circles, width] = w[..] else { return refuse("a chart that is not a count of circles and a width") };
            let chi = read_numbers::<i32>(lines.next())?;
            let cols = read_numbers::<i32>(lines.next())?;
            if circles == 0 || circles > field.declaration.carry || width == 0 || chi.len() != field.declaration.alphabet * width || cols.len() != crate::field::chart::ChartRows::len(circles, width) {
                return refuse("a chart past the field's circles, of no width, or whose chart or columns are not the alphabet's and the bank's");
            }
            let mut chart = crate::field::chart::ChartRows { circles, width, chi, w: cols, periods: Vec::new(), bal: Vec::new() };
            // [the lead, December 1] the chart's balance, where it reads one
            if let Some(head) = lines.peek().copied().filter(|l| l.starts_with("balance ")) {
                lines.next();
                let periods: Vec<u32> = head.split(' ').skip(1).map(|x| x.parse::<u32>().map_err(|_| TowerError::Refused("a balance whose periods are not counts"))).collect::<Result<_>>()?;
                let bal = read_numbers::<i32>(lines.next())?;
                if periods.len() != circles || periods.contains(&0) || bal.len() != crate::field::chart::ChartRows::len(circles, width) {
                    return refuse("a balance that is not one period a circle and the columns' extent");
                }
                (chart.periods, chart.bal) = (periods, bal);
            }
            field.chart = Some(chart);
        }
        // [the lead, December 1] The fovea after the chart ([`Constitution::fovea`]).
        if let Some(head) = lines.peek().copied().filter(|l| l.starts_with("fovea ")) {
            lines.next();
            let a: usize = head.split(' ').nth(1).and_then(|x| x.parse().ok()).ok_or(TowerError::Refused("a fovea whose alphabet is not a count"))?;
            let dw: usize = head.split(' ').nth(2).and_then(|x| x.parse().ok()).ok_or(TowerError::Refused("a fovea whose width is not a count (a map of the alphabet's square is the retired table of December 1)"))?;
            if a != field.declaration.alphabet || dw != field.declaration.width {
                return refuse("a fovea that is not the field's alphabet's and width's");
            }
            let words: Vec<&str> = head.split(' ').skip(3).collect();
            // [the lead, December 2] `gained` last ([`crate::field::fovea::FoveaRows::gain`])
            let gained = words.last() == Some(&"gained");
            let words: Vec<&str> = if gained { words[..words.len() - 1].to_vec() } else { words };
            // [the lead, December 2] `switched running` last ([`crate::field::fovea::FoveaRows::running`])
            let running = words.last() == Some(&"running");
            let words: Vec<&str> = if running { words[..words.len() - 1].to_vec() } else { words };
            // [the lead, December 2, the formal thread's S1] `switched placed` ([`crate::field::fovea::FoveaRows::placed`])
            let placed = words.last() == Some(&"placed");
            let words: Vec<&str> = if placed { words[..words.len() - 1].to_vec() } else { words };
            if (running || gained || placed) && words.last() != Some(&"switched") {
                return refuse("a fovea's `placed`, `running` or `gained` not after `switched`");
            }
            // [the lead, December 2] `meet` or `switched` last ([`crate::field::fovea::FoveaRows::meet`], [`crate::field::fovea::FoveaRows::switch`])
            let meet = words.last() == Some(&"meet");
            let switched = words.last() == Some(&"switched");
            let words: Vec<&str> = if meet || switched { words[..words.len() - 1].to_vec() } else { words };
            // [the lead, December 2, the formal thread's F1] `ground G` after `opening C` ([`crate::field::fovea::FoveaRows::ground`])
            let ground = match words[..] {
                [.., "ground", g] => Some(g.parse::<usize>().ok().filter(|&g| g < a).ok_or(TowerError::Refused("a fovea's ground that is not a class of its alphabet"))?),
                _ => None,
            };
            let words: Vec<&str> = if ground.is_some() { words[..words.len() - 2].to_vec() } else { words };
            // [the lead, December 2, the formal thread's G61] `opening C` after `edged` and `headedge` ([`crate::field::fovea::FoveaRows::opening`])
            let opening = match words[..] {
                [.., "opening", c] => Some(c.parse::<usize>().ok().filter(|&c| c < a).ok_or(TowerError::Refused("a fovea's opening that is not a class of its alphabet"))?),
                _ => None,
            };
            let words: Vec<&str> = if opening.is_some() { words[..words.len() - 2].to_vec() } else { words };
            // [the lead, December 3, the formal thread's F2] `figured` after `keyed` and `slip` ([`crate::field::fovea::FoveaRows::figured`])
            let figured = words.last() == Some(&"figured");
            let words: Vec<&str> = if figured { words[..words.len() - 1].to_vec() } else { words };
            // [the lead, December 2, the formal thread's F1] `slip` after `keyed` or `units` ([`crate::field::fovea::FoveaRows::slipped`])
            let slipped = words.last() == Some(&"slip");
            let words: Vec<&str> = if slipped { words[..words.len() - 1].to_vec() } else { words };
            if (slipped || figured) != ground.is_some() {
                return refuse("a fovea's `slip` or `figured` without its ground, or a ground with neither");
            }
            // [the lead, December 2, the formal thread's V1] `keyed` after `units` ([`crate::field::fovea::FoveaRows::keyed`])
            let keyed = words.last() == Some(&"keyed");
            let words: Vec<&str> = if keyed { words[..words.len() - 1].to_vec() } else { words };
            // [the lead, December 2, the formal thread's E1] `units` after `edged` and `headedge` ([`crate::field::fovea::FoveaRows::units`])
            let units = words.last() == Some(&"units");
            if (keyed || slipped || figured) && !units {
                return refuse("a fovea's `keyed`, `slip` or `figured` not after `units`");
            }
            let words: Vec<&str> = if units { words[..words.len() - 1].to_vec() } else { words };
            if units && opening.is_none() {
                return refuse("a fovea's `units` with no opening unit to mark them");
            }
            // [the lead, December 2] `mirror`, then `prior H` ([`crate::field::fovea::FoveaRows::prior`]), its line after the map's
            // [the lead, December 2] then `weighed` ([`crate::field::fovea::FoveaRows::weigh`]), its line after the prior's
            // [the lead, December 2] and after it `asked`, then `own` or `own-centres` ([`crate::field::fovea::FoveaRows::own`])
            // [the lead, December 2] `edged` the weighing's last word ([`crate::field::fovea::FoveaRows::edged`])
            // [the lead, December 2, the formal thread's G53] `headedge` after `edged` ([`crate::field::fovea::FoveaRows::head_edge`])
            let head_edge = words.last() == Some(&"headedge");
            let words: Vec<&str> = if head_edge { words[..words.len() - 1].to_vec() } else { words };
            let edged = words.last() == Some(&"edged");
            if head_edge && !edged {
                return refuse("a fovea's `headedge` not after `edged`");
            }
            if opening.is_some() && !edged {
                return refuse("a fovea's `opening` not after `edged`");
            }
            let words: &[&str] = if edged { &words[..words.len() - 1] } else { &words[..] };
            let own = words.last() == Some(&"own");
            let own_centres = words.last() == Some(&"own-centres");
            let words = if own || own_centres { &words[..words.len() - 1] } else { words };
            // [the lead, December 2, the formal thread's G55] `headswitch` after `headface` ([`crate::field::fovea::FoveaRows::switch_head`])
            let switch_head = words.last() == Some(&"headswitch");
            let words = if switch_head { &words[..words.len() - 1] } else { words };
            // [the lead, December 2, the formal thread's G51] `headface` after `head` ([`crate::field::fovea::FoveaRows::head_face`])
            let head_face = words.last() == Some(&"headface");
            if switch_head && !head_face {
                return refuse("a fovea's `headswitch` not after `headface`");
            }
            let words = if head_face { &words[..words.len() - 1] } else { words };
            // [the lead, December 2] `head` after `asked` and `question` ([`crate::field::fovea::FoveaRows::head`])
            let head = words.last() == Some(&"head");
            if head_face && !head {
                return refuse("a fovea's `headface` not after `head`");
            }
            let words = if head { &words[..words.len() - 1] } else { words };
            // [the lead, December 2] `question` after `asked` ([`crate::field::fovea::FoveaRows::question_only`])
            let question_only = words.last() == Some(&"question");
            let words = if question_only { &words[..words.len() - 1] } else { words };
            let asked = words.last() == Some(&"asked");
            if (question_only || head) && !asked {
                return refuse("a fovea's `question` or `head` not after `asked`");
            }
            let words = if asked { &words[..words.len() - 1] } else { words };
            let weighed = words.last() == Some(&"weighed");
            if (own || own_centres || asked) && !weighed {
                return refuse("a fovea's `asked` or `own` not after `weighed`");
            }
            let words = if weighed { &words[..words.len() - 1] } else { words };
            let count = |h: &str| h.parse::<usize>().ok().filter(|&h| h > 0).ok_or(TowerError::Refused("a fovea's prior whose count is not a count of centres"));
            let (mirror, priors) = match words {
                [] => (false, 0),
                ["mirror"] => (true, 0),
                ["mirror", "prior", h] => (true, count(h)?),
                _ => return refuse("a fovea line's words after its width are not `mirror`, `mirror prior H` or either with `weighed`"),
            };
            let k = read_numbers::<i32>(lines.next())?;
            let prior = if priors > 0 { read_numbers::<i32>(lines.next())? } else { Vec::new() };
            if prior.len() != priors {
                return refuse("a fovea's prior line that is not its declared count of centres");
            }
            let weigh = if weighed { read_numbers::<i32>(lines.next())? } else { Vec::new() };
            let switch = if switched { read_numbers::<i32>(lines.next())? } else { Vec::new() };
            let gain = if gained { read_numbers::<i64>(lines.next())? } else { Vec::new() };
            let mut fovea = crate::field::fovea::FoveaRows::read(a, dw, k, mirror, prior, weigh, own, asked, own_centres, meet, switch)?;
            fovea.running = running;
            fovea.placed = placed;
            if switched && (placed != (fovea.switch.len() > 2 * dw)) {
                return refuse("a fovea's switch line whose length does not hold what `placed` declares");
            }
            fovea.question_only = question_only;
            fovea.head = head;
            fovea.head_face = head_face;
            fovea.switch_head = switch_head;
            fovea.edged = edged;
            fovea.head_edge = head_edge;
            fovea.opening = opening;
            fovea.units = units;
            fovea.keyed = keyed;
            fovea.slipped = slipped;
            fovea.figured = figured;
            fovea.ground = ground;
            if units && !edged {
                return refuse("a fovea's `units` not after `edged`");
            }
            // [the formal thread's E1] the units' kinds are built under the switched series alone
            if units && !switched {
                return refuse("a fovea's `units` beside a join other than the switched series");
            }
            if edged && (fovea.weigh.is_empty() || fovea.prior.is_empty() && fovea.kinds() < 3) {
                return refuse("a fovea's `edged` with no weighing");
            }
            if !fovea.weigh.is_empty() && fovea.weigh.len() != fovea.kinds() * fovea.slope_width() + fovea.bias_count() {
                return refuse("a fovea's weighing that is not a row a kind (the close's with `edged`) and two biases");
            }
            if gained && gain.len() != fovea.gain_len() {
                return refuse("a fovea's gain line that is not the upper triangle of its key's square");
            }
            // [the lead, December 2, the formal thread's G22 and G25] the gain only with a split bias (the act's and the one outside every act);
            // a split bias stands with or without it
            if gained && fovea.switch_biases() != 2 {
                return refuse("a fovea's gain without its split bias");
            }
            fovea.gain = gain;
            field.fovea = Some(fovea);
        }
        // [the formal thread, December 3] The walkers after the fovea ([`Constitution::walkers`]), only beside one.
        if let Some(head) = lines.peek().copied().filter(|l| l.starts_with("walkers ")) {
            lines.next();
            let walkers = crate::field::walkers::WalkerRows::from_text(head, lines)?;
            if field.fovea.as_ref().is_none_or(|f| f.width != walkers.width || f.alphabet != walkers.alphabet) {
                return refuse("walkers beside no fovea, or at another width or alphabet than the fovea's");
            }
            field.walkers = Some(walkers);
        }
        // [the Opus lead's order of December 3 (R1)] The ring last ([`Constitution::ring`]), over the field's alphabet.
        if let Some(head) = lines.peek().copied().filter(|l| l.starts_with("ring ")) {
            lines.next();
            let ring = crate::field::ring::RingRows::from_text(head, lines)?;
            if ring.alphabet != field.declaration.alphabet || ring.width != field.declaration.width {
                return refuse("a ring at another alphabet or width than the field's");
            }
            field.ring = Some(ring);
        }
        Ok(field)
    }
}

pub(crate) fn read_numbers<T: std::str::FromStr>(line: Option<&str>) -> Result<Vec<T>> {
    let line = line.ok_or(TowerError::Refused("a field's text ended before its material"))?;
    if line.is_empty() {
        return Ok(Vec::new());
    }
    line.split(' ').map(|w| w.parse::<T>().map_err(|_| TowerError::Refused("a field's material that is not a number"))).collect()
}
