//! The contact's unresolved solved-output coordinate at a complete native crossing.
//!
//! [definition; agent-inferred, October 13] The existing lattice feedback law is
//! `zeta_hat + rho_next = Xhat * right + rho_before`. `rho` is an executed output,
//! not an inverse residual or a right-hand side to solve again. Computational Word
//! boundaries do not emit it. Its decoder uses the same contact coordinate, `h`,
//! `G`, and wave grain. Its solved-coordinate cell is `h*q_wave`, from the
//! decoder `x=zeta/h`; supported C/K/D translations change the NEXT image only.
//! Canonical momentum and the new rate-opening remainder remain separate.
//!
//! This primal continuation does not differentiate the feedback codec. The existing
//! recorded contact return freezes the implicit constitutive defect and uses the
//! actual rounded midpoint, under its declared executed-linear conditional scope.
//! It does not claim the derivative obtained by freezing solved-output error.

use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
struct ContactFrame {
    ends: (usize, usize),
    channel: Vec<(usize, usize)>,
    conductance: Rat,
}

/// A fixed-shape present fibre, minted by an actual complete native Word. It holds
/// no earlier Words, pressures or images. Private coordinates prevent authored
/// feedback from being substituted for a producing carry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContactSolveFeedback {
    step: Rat,
    lattice: Option<Lattice>,
    frames: Vec<ContactFrame>,
    remainders: Vec<Vec<Rat>>,
}

impl ContactSolveFeedback {
    pub(super) fn of(word: &Word<'_>) -> Self {
        Self {
            step: word.operands.step().clone(),
            lattice: word.transient(),
            frames: word.operands.contacts().iter().map(|c| {
                let (from, to) = c.selection();
                ContactFrame { ends: c.ends(),
                    channel: from.iter().copied().zip(to.iter().copied()).collect(),
                    conductance: c.conductance().clone() }
            }).collect(),
            remainders: word.carried.solves.clone(),
        }
    }

    /// The signed, contact-indexed contemporary fibre; numerical zero remains a
    /// declared coordinate rather than an absent historical derivative.
    pub fn remainders(&self) -> &[Vec<Rat>] { &self.remainders }

    pub fn reading(&self) -> Remainders { Remainders::of(self.remainders.iter().flatten()) }

    pub(super) fn fits(&self, field: &Field) -> bool {
        self.step == *field.step() && self.step.is_positive()
            && self.frames.len() == field.contacts().len()
            && self.remainders.len() == self.frames.len()
            && self.frames.iter().zip(&self.remainders).zip(field.contacts())
                .all(|((frame, rho), c)| frame.ends == c.ends()
                    && frame.channel == c.selection(crate::hnn::field::End::From).into_iter()
                        .zip(c.selection(crate::hnn::field::End::To)).collect::<Vec<_>>()
                    && rho.len() == c.width() && frame.conductance.is_positive()
                    && match &self.lattice {
                        Some(lattice) => { let half = &self.step * lattice.unit() / crate::ratio::integer(2);
                            rho.iter().all(|r| r >= &(-&half) && r < &half) },
                        None => rho.iter().all(Zero::is_zero),
                    })
    }

    /// Restoring the signed output does not change the actual opening point or
    /// perform a source projection. Every check precedes the sole fibre write.
    pub(super) fn restore(&self, word: &mut Word<'_>, tick: usize) -> Result<(), HnnError> {
        let frames = Self::of(word);
        if word.ticks() != 0 || word.ended || word.opened_at != tick
            || !self.fits(word.field) || self.step != frames.step
            || self.lattice != frames.lattice || self.frames != frames.frames
        {
            return Err(HnnError::Unadmitted {
                reason: "contact feedback continues its actual full crossing, output coordinate, reference and grain",
            });
        }
        word.carried.solves = self.remainders.clone();
        word.carried.solves_continuing = true;
        Ok(())
    }

    /// Exact logical storage, including zero coordinates and the decoder/frame.
    /// Allocation/RSS is measured separately from this exact-bit reading.
    pub fn bits(&self) -> u64 {
        let integer_bits = |n: usize| u64::from(usize::BITS - n.leading_zeros()) + 1;
        let ratio_bits = |x: &Rat| x.numer().bits() + x.denom().bits() + 1;
        ratio_bits(&self.step) + 2
            + self.lattice.map_or(0, |l| integer_bits(l.exponent() as usize))
            + integer_bits(self.frames.len())
            + self.frames.iter().zip(&self.remainders).map(|(f, rho)|
                integer_bits(f.ends.0) + integer_bits(f.ends.1) + ratio_bits(&f.conductance)
                    + integer_bits(f.channel.len())
                    + f.channel.iter().map(|(a,b)| integer_bits(*a)+integer_bits(*b)).sum::<u64>()
                    + rho.iter().map(ratio_bits).sum::<u64>()).sum::<u64>()
    }

    pub(super) fn release_contact(&mut self, contact: usize) -> bool {
        let Some(rho) = self.remainders.get_mut(contact) else { return false; };
        let moved = rho.iter().any(|r| !r.is_zero());
        rho.fill(Rat::zero());
        moved
    }

    pub(super) fn write(&self, s: &mut String) {
        *s += &format!("contact-feedback wave-decoded {} {} {}\n", self.step,
            self.lattice.map_or("exact".to_string(), |l| l.exponent().to_string()), self.frames.len());
        for (frame, rho) in self.frames.iter().zip(&self.remainders) {
            *s += &format!("contact {} {} {} {}", frame.ends.0, frame.ends.1,
                frame.conductance, frame.channel.len());
            for (a,b) in &frame.channel { *s += &format!(" {a} {b}"); }
            s.push('\n');
            for (i, r) in rho.iter().enumerate() {
                if i != 0 { s.push(' '); } *s += &r.to_string();
            }
            s.push('\n');
        }
    }

    pub(super) fn read<'a>(head: &str,
        next: &mut dyn FnMut(&'static str) -> Result<&'a str, HnnError>) -> Result<Option<Self>, HnnError> {
        let refuse = || HnnError::ContinuingState { what: "the contact output-feedback fibre" };
        if head == "contact-feedback absent" { return Ok(None); }
        let w: Vec<_> = head.split_whitespace().collect();
        let ["contact-feedback", "wave-decoded", step, lattice, count] = w[..] else { return Err(refuse()); };
        let step: Rat = step.parse().map_err(|_| refuse())?;
        let lattice = if lattice == "exact" { None } else {
            Some(Lattice::new(lattice.parse().map_err(|_| refuse())?)) };
        let count: usize = count.parse().map_err(|_| refuse())?;
        let mut frames = Vec::new(); let mut remainders = Vec::new();
        for _ in 0..count {
            let words: Vec<_> = next("a feedback contact frame")?.split_whitespace().collect();
            if words.len() < 5 || words[0] != "contact" { return Err(refuse()); }
            let width: usize = words[4].parse().map_err(|_| refuse())?;
            if width.checked_mul(2).and_then(|n| n.checked_add(5)) != Some(words.len()) {
                return Err(refuse());
            }
            let channel = words[5..].chunks_exact(2).map(|p| Ok((
                p[0].parse().map_err(|_| refuse())?, p[1].parse().map_err(|_| refuse())?)))
                .collect::<Result<_, HnnError>>()?;
            frames.push(ContactFrame { ends: (words[1].parse().map_err(|_| refuse())?,
                words[2].parse().map_err(|_| refuse())?), channel,
                conductance: words[3].parse().map_err(|_| refuse())? });
            let rho = next("the signed contact feedback")?.split_whitespace()
                .map(|r| r.parse().map_err(|_| refuse())).collect::<Result<Vec<Rat>, _>>()?;
            if rho.len() != width { return Err(refuse()); }
            remainders.push(rho);
        }
        if !step.is_positive() { return Err(refuse()); }
        Ok(Some(Self { step, lattice, frames, remainders }))
    }
}

impl Word<'_> {
    pub(super) fn contact_solve_feedback(&self) -> Option<ContactSolveFeedback> {
        (self.is_recorded() && (self.native_source.is_some() || self.carried.solves_continuing) && !self.ended)
            .then(|| ContactSolveFeedback::of(self))
    }

    pub(super) fn restore_contact_solve_feedback(&mut self, carry: &ReceptionCarry) -> Result<(), HnnError> {
        if let Some(feedback) = &carry.contact_feedback { feedback.restore(self, carry.ticks)?; }
        Ok(())
    }

    /// The solve fibre stays in the continuing native point; the old ordinary
    /// Word's other release families retain their separately declared scopes.
    pub(super) fn released_feedback(&self) -> Remainders {
        if self.contact_solve_feedback().is_none() { return self.carried.released(); }
        Remainders::of(self.carried.anchors.iter().chain(&self.carried.storage)
            .chain(&self.carried.element_drive).flatten()
            .chain(self.carried.arrivals.iter().flatten().flatten())
            .chain(self.carried.states.iter().flatten().flatten()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hnn::wave::MatchedWave;
    use crate::ratio::{integer, rat};

    fn fixture() -> (Field, crate::hnn::constitution::Constitution, Current) {
        super::super::variation::recorded_lattice_tests::fixture()
    }

    fn word<'a>(field: &'a Field, theta: &crate::hnn::constitution::Constitution,
        current: &Current) -> Word<'a> {
        super::super::variation::recorded_lattice_tests::word(field, theta, current)
    }

    #[test]
    fn normalized_contact_cells_follow_the_exact_decoder_at_signed_ties() {
        let lattice = Lattice::new(11);
        let q = lattice.unit();
        // Non-dyadic clocks/references use the same exact encode/split/decode law.
        for (h, g) in [(rat(1,64), integer(2)), (rat(2,3), rat(5,7))] {
            for scale in [&h, &(&h * &g), &g] {
                for x in [rat(-5,2), -integer(1), rat(-1,2), Rat::zero(),
                    rat(1,2), integer(1), rat(5,2)] {
                    for incoming_rho in [Rat::zero(), scale * &q / integer(7)] {
                    let image = vec![scale * &q * &x];
                    let rho = vec![incoming_rho];
                    let (point, next) = split_coordinate(Some(&lattice), image.clone(), &rho, scale).unwrap();
                    let (quotient, rest) = lattice.div_rem(&((&image[0] + &rho[0]) / scale));
                    assert_eq!(point[0], scale * Rat::from_integer(quotient) * &q);
                    assert_eq!(next[0], scale * rest);
                    assert_eq!(&point[0] + &next[0], &image[0] + &rho[0]);
                    assert!(next[0] >= -(scale * &q / integer(2))
                        && next[0] < scale * &q / integer(2));
                    }
                }
            }
        }
        assert!(split_coordinate(Some(&lattice), vec![q.clone()], &[], &integer(1)).is_err());
        assert!(split_coordinate(Some(&lattice), vec![q.clone()], &[Rat::zero()], &Rat::zero()).is_err());
        // Attained wave outside its zero cell was hidden by the old raw solved mesh.
        let h=rat(1,64); let image=vec![&h * &q]; let zero=vec![Rat::zero()];
        let (old, _) = split(Some(&lattice), image.clone(), &zero);
        let (point, rho) = split_coordinate(Some(&lattice), image, &zero, &h).unwrap();
        assert!(old[0].is_zero()); assert_eq!(&point[0]/&h,q); assert!(rho[0].is_zero());
    }

    #[test]
    fn contact_opening_uses_the_same_wave_decoders_as_its_return_metric() {
        let (field, theta, current)=fixture(); let base=word(&field,&theta,&current);
        let q=base.transient().unwrap().unit(); let mut raw=base.change().unwrap();
        for (state,c) in raw.states.iter_mut().zip(base.operands.contacts()) {
            let [_, us, ws]=c.wave_scales(base.operands.step());
            state[0].fill(&us*&q*rat(5,7)); state[1].fill(&ws*&q*rat(-5,7));
        }
        let opened=Word::continuing(&field,base.operands.clone(),&raw,
            &field.rings().iter().map(|r|zeros(r.width())).collect::<Vec<_>>(),base.opened_at).unwrap();
        for (a,c) in base.operands.contacts().iter().enumerate() {
            let [_,us,ws]=c.wave_scales(base.operands.step());
            for (axis,scale) in [us,ws].into_iter().enumerate() {
                for ((point,rho),input) in opened.states[a][axis].iter()
                    .zip(&opened.carried.states[a][axis]).zip(&raw.states[a][axis]) {
                    assert_eq!(point+rho,*input);
                    assert!(lattice_coordinate(&opened,point,&scale));
                    assert!(rho >= &(-&scale*&q/integer(2)) && rho < &(&scale*&q/integer(2)));
                }
            }
        }
    }

    fn lattice_coordinate(word:&Word<'_>,x:&Rat,scale:&Rat)->bool {
        word.transient().unwrap().div_rem(&(x/scale)).1.is_zero()
    }

    #[test]
    fn solved_output_feedback_survives_arbitrary_computational_partitions() {
        let (field, theta, current) = fixture();
        let base = word(&field, &theta, &current);
        let unit = base.operands.step() * base.transient().unwrap().unit();
        let c = &base.operands.contacts()[0];
        // A fixed declared native solved-coordinate forcing. This is a contact
        // accounting/control fixture, not a whole-field repartition theorem.
        let desired = vec![&unit / integer(7); c.width()];
        let right = c.operator().apply(&desired).unwrap();
        let image = c.solve().unwrap().apply(&right).unwrap();
        assert!(image.iter().all(|v| v.is_positive() && v < &(&unit / integer(2))));
        let images = vec![image; 19];
        let execute = |parts: &[usize]| {
            let mut point = word(&field, &theta, &current);
            let mut output = Vec::new(); let mut at = 0;
            for &part in parts {
                for image in &images[at..at+part] {
                    let (zeta, next) = split_coordinate(point.transient().as_ref(), image.clone(),
                        &point.carried.solves[0], point.operands.step()).unwrap();
                    output.push(zeta);
                    point.carried.solves[0] = next;
                }
                at += part;
                let fibre = ContactSolveFeedback::of(&point);
                // This is a fixed-image codec partition, at ONE native coefficient
                // point. It advances no physical hop or pump phase; the actual
                // clocked native continuation is exercised in the next test.
                let mut next = Word::continuing(&field, point.operands.clone(),
                    &point.change().unwrap(), &field.rings().iter()
                        .map(|ring| vec![Rat::zero(); ring.width()]).collect::<Vec<_>>(), point.opened_at).unwrap();
                // The fixed contact subsystem's next actual coordinate and grain.
                fibre.restore(&mut next, point.opened_at).unwrap();
                point = next;
            }
            (output, point.carried.solves.clone())
        };
        let whole = execute(&[19]);
        for parts in [vec![1;19], vec![2,3,1,7,6], vec![7,1,11]] {
            assert_eq!(execute(&parts), whole);
        }
        assert!(whole.0.iter().flatten().any(|v| !v.is_zero()));
        for i in 0..c.width() {
            let sum: Rat = whole.0.iter().map(|v| v[i].clone()).sum();
            let incoming: Rat = images.iter().map(|v| v[i].clone()).sum();
            assert_eq!(sum + &whole.1[0][i], incoming);
        }
    }

    #[test]
    fn native_full_cut_save_and_reopen_keep_signed_contact_feedback() {
        let (field, theta, current) = fixture();
        let mut first = word(&field, &theta, &current);
        let law = first.operands.resonators()[0].as_ref().unwrap();
        let wave = MatchedWave::new(law.admittance().clone(), law.hop().clone(),
            (0..9).map(|n| rat((3*n%7) as i64-3,8)).collect()).unwrap();
        for n in 0..8 { first.receive_recorded(&wave,n).unwrap(); }
        let carry = first.reception_end().unwrap();
        let feedback = carry.contact_feedback.as_ref().unwrap();
        assert!(feedback.remainders().iter().flatten().any(|r| !r.is_zero()));
        assert_eq!(feedback.remainders(), first.solve_remainders());
        assert!(crate::hnn::reference::carry_bits(&carry) >= feedback.bits());
        let mut saved = String::new(); carry.write(&mut saved);
        let mut lines = saved.lines(); let head = lines.next().unwrap();
        let restored = ReceptionCarry::read(head, &mut |what| lines.next()
            .ok_or(HnnError::ContinuingState { what })).unwrap();
        assert_eq!(carry, restored); assert!(lines.next().is_none());
        let source = first.native_source.as_ref().unwrap().2.clone();
        let opening=WordOpening::Received { carry:carry.clone(),absorption:Absorption::Nothing };
        let mut charts=Charts::new(); let original_charts=charts.clone();
        assert!(Word::open_received(&field,&theta,&current,&source,&mut charts,&opening).is_err());
        assert!(Word::open_exact_received(&field,&theta,&current,&source,&opening).is_err());
        assert!(Word::open_charted_received(&field,&theta,&current,&source,&mut charts,&opening).is_err());
        assert_eq!(charts,original_charts);
        let recording = first.recording_carry().unwrap();
        let cut = first.contact_cut().unwrap();
        let mut next = cut.continue_free(&field,&current,&source).unwrap();
        assert_eq!(next.solve_remainders(), feedback.remainders());
        assert_eq!(next.recording_carry().unwrap(),recording);
        assert_eq!(next.reception_end().unwrap().contact_feedback,carry.contact_feedback);
        let unchanged=next.reception_end().unwrap();
        assert!(next.last_junction().is_err());
        assert_eq!(next.reception_end().unwrap(),unchanged);
        next.receive_recorded(&wave,8).unwrap();
        assert!(next.word_balance().unwrap().closes());
        let actual=next.carried.solves.clone();
        let released=next.release().unwrap();
        assert_eq!(released.contact_feedback.as_ref().unwrap().remainders(),actual);
    }

    #[test]
    fn a_foreign_feedback_coordinate_grain_reference_or_clock_refuses_before_write() {
        let (field,theta,current)=fixture();
        let mut point=word(&field,&theta,&current);
        let feedback=ContactSolveFeedback::of(&point);
        let original=point.carried.clone();
        let mut wrong=feedback.clone(); wrong.lattice=Some(Lattice::new(wrong.lattice.unwrap().exponent()+1));
        assert!(wrong.restore(&mut point,0).is_err());
        let mut wrong=feedback.clone(); wrong.frames[0].conductance*=integer(2);
        assert!(wrong.restore(&mut point,0).is_err());
        let mut wrong=feedback.clone(); wrong.frames[0].channel[0].0+=1;
        assert!(wrong.restore(&mut point,0).is_err());
        assert!(feedback.restore(&mut point,1).is_err());
        assert_eq!(point.carried,original);
    }

    #[test]
    fn keeping_and_resuming_a_native_fibre_does_not_grant_or_erase_its_source_role() {
        let (field,theta,current)=fixture();
        let point=word(&field,&theta,&current);
        let original=point.contact_solve_feedback().unwrap();
        assert!(original.remainders().iter().flatten().all(Zero::is_zero));
        let mut resumed=point.keep().resume(&field);
        assert!(resumed.native_source.is_none());
        assert!(resumed.contact_cut().is_err());
        assert_eq!(resumed.contact_solve_feedback().as_ref(),Some(&original));
        assert!(resumed.last_junction().is_err());
        let released=resumed.release().unwrap();
        assert_eq!(released.contact_feedback.as_ref(),Some(&original));
    }

    #[test]
    fn nonzero_output_feedback_does_not_change_the_declared_frozen_implicit_contact_return() {
        let (field,theta,current)=fixture();
        let mut point=word(&field,&theta,&current);
        let law=point.operands.resonators()[0].as_ref().unwrap();
        let wave=MatchedWave::new(law.admittance().clone(),law.hop().clone(),
            (0..9).map(|n| rat((3*n%7) as i64-3,8)).collect()).unwrap();
        for n in 0..8 { point.receive_recorded(&wave,n).unwrap(); }
        let before=point.carried.solves[0].clone();
        assert!(before.iter().any(|r| !r.is_zero()));
        point.receive_recorded(&wave,8).unwrap();
        let e=sub(&before,&point.carried.solves[0]);
        assert!(e.iter().any(|r| !r.is_zero()));
        let tick=point.last_executed().unwrap();
        let ops=tick.operands.clone().unsplit().unwrap();
        let coordinate=crate::hnn::word::variation::ContactCoordinate {
            contact:0,family:0,row:0,column:0 };
        let forms=crate::hnn::word::variation::coordinate_forms(&field,&theta,&coordinate).unwrap();
        let [dc,dk,dd]=&forms; let [u,w]=&tick.contact_states[0];
        let h=ops.step(); let g=ops.contacts()[0].conductance();
        let zeta:Vec<_>=tick.contact_midpoints[0].iter().map(|v|integer(2)*h*v/g).collect();
        let dr=sub(&dc.apply(w).unwrap().iter().map(|v|integer(2)*v).collect::<Vec<_>>(),
            &dk.apply(u).unwrap().iter().map(|v|h*v).collect::<Vec<_>>());
        let dm=dc.scaled(&(g/h)).add(&dd.scaled(&(g/integer(2)))).unwrap()
            .add(&dk.scaled(&(g*h/integer(4)))).unwrap();
        let x=ops.contacts()[0].solve().unwrap();
        let frozen=x.apply(&sub(&dr,&dm.apply(&zeta).unwrap())).unwrap();
        let output_frozen=x.apply(&sub(&dr,&dm.apply(&sub(&zeta,&e)).unwrap())).unwrap();
        assert_ne!(frozen,output_frozen,"output feedback identity is not a derivative proof");
        let zero=EndChange::rest(&field,&ops);
        let actual=tick.contact_variation(&zero,0,&forms).unwrap();
        let expected_u:Vec<_>=frozen.iter().map(|z|g*z/integer(2)).collect();
        let expected_w:Vec<_>=frozen.iter().map(|z|g*z/h).collect();
        assert_eq!(actual.states[0],[expected_u,expected_w]);
    }
}
