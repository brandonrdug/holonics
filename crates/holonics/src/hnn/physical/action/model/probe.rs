//! A prepared probe's coupled return on its admitted exact quadratic domain (Refs #73, #62).
//!
//! [agent-inferred] The native tick is linear on the unsplit domain admitted by
//! `ProspectiveFeature::controlled_word` and `ActionProducer::of`. Its source storage opens at
//! `m + B u`; at each native tick the emitted wave is answered by the key's actual Robin charts:
//! `b_t = P_t xi_t + Q_t a_t`, `xi_(t+1) = F_t xi_t + G_t a_t`. Therefore waves, native station
//! features/logits and declared raw faces satisfy `Y(u,h) = Y0 + A u + D h`. Unit columns below
//! come from THAT coupled native passage, with each tick's charts constructed once and shared.
//! One `h` moves every carrier together. The joint summed-column read is a guard, not a proof
//! replacing the native admission law. #62 retains the concrete affine-tick/decoder obligation.
//!
//! This is a transient numerical return owned only by the exclusive prepared probe. It retains
//! no completed Word, end carry or work balance: those are nonlinear readings and stay with
//! their existing execution owners. Every setup passage passes the existing closed-work guard.
//! Grain reading and release follow the raw image, without linearizing their quotient. Nothing
//! depends on a modality's exterior alphabet or supplies a task's answer routine (lessons 2/5).

use super::*;
use crate::hnn::word::action::ProspectiveFeature;

/// Predicted linear carriers at one admitted control of one prepared key. No execution,
/// comparison, observation or material authority is carried by this reading.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoupledProbeImage {
    pub tick: u64,
    pub key: usize,
    pub waves: Vec<(Vec<Rat>, Vec<Rat>)>,
    pub features: Vec<(usize, Vec<Rat>, Vec<Rat>)>,
    pub faces: Vec<(usize, Vec<Rat>)>,
    /// One coordinate per retained fibre direction, shared by all the carriers above.
    pub directions: Vec<CoupledChange>,
}

/// Actual setup work of this prepared borrow, together with its kept rational coefficients.
/// Process memory and elapsed time are separate apparatus readings, not coefficient bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoupledProbeSetup {
    pub tick: u64,
    pub keys: Vec<usize>,
    pub chart_constructions: usize,
    pub native_passages: usize,
    pub coefficient_values: usize,
    pub coefficient_bits: u64,
}

struct KeyReturn {
    key: usize,
    origin: Values,
    controls: Vec<CoupledChange>,
    directions: Vec<CoupledChange>,
}

/// Only the linear part of a native prospect; never an affine WordBalance or end carry.
struct Values {
    waves: Vec<(Vec<Rat>, Vec<Rat>)>,
    features: Vec<(usize, Vec<Rat>, Vec<Rat>)>,
    faces: Vec<(usize, Vec<Rat>)>,
}

impl Values {
    fn difference(&self, other: &Self) -> Result<CoupledChange, HnnError> {
        let zero = self.as_change();
        // Native setup has one common shape. Check it before subtracting any coordinate.
        zero.plus(&other.as_change())?;
        Ok(CoupledChange {
            waves: self
                .waves
                .iter()
                .zip(&other.waves)
                .map(|((a, b), (c, d))| (sub(a, c), sub(b, d)))
                .collect(),
            features: self
                .features
                .iter()
                .zip(&other.features)
                .map(|((at, f, l), (_, g, m))| (*at, sub(f, g), sub(l, m)))
                .collect(),
            faces: self
                .faces
                .iter()
                .zip(&other.faces)
                .map(|((at, f), (_, g))| (*at, sub(f, g)))
                .collect(),
        })
    }

    fn as_change(&self) -> CoupledChange {
        CoupledChange {
            waves: self.waves.clone(),
            features: self.features.clone(),
            faces: self.faces.clone(),
        }
    }
}

impl KeyReturn {
    fn evaluate(&self, tick: u64, control: &[Rat]) -> Result<CoupledProbeImage, HnnError> {
        if control.len() != self.controls.len() {
            return Err(HnnError::Shape {
                what: "the coupled return's source controls",
                expected: self.controls.len(),
                found: control.len(),
            });
        }
        let mut value = self.origin.as_change();
        for (column, weight) in self.controls.iter().zip(control) {
            if weight.is_zero() {
                continue;
            }
            let scale = |row: &[Rat]| row.iter().map(|x| x * weight).collect::<Vec<_>>();
            value = value.plus(&CoupledChange {
                waves: column
                    .waves
                    .iter()
                    .map(|(a, b)| (scale(a), scale(b)))
                    .collect(),
                features: column
                    .features
                    .iter()
                    .map(|(at, f, l)| (*at, scale(f), scale(l)))
                    .collect(),
                faces: column.faces.iter().map(|(at, f)| (*at, scale(f))).collect(),
            })?;
        }
        Ok(CoupledProbeImage {
            tick,
            key: self.key,
            waves: value.waves,
            features: value.features,
            faces: value.faces,
            directions: self.directions.clone(),
        })
    }
}

pub(in crate::hnn::physical::action) struct ProbeReturns {
    keys: Vec<KeyReturn>,
    setup: CoupledProbeSetup,
}

impl ProbeReturns {
    pub(in crate::hnn::physical::action) fn build(
        model: &WorldModel,
        word: &Word<'_>,
        feature: &ProspectiveFeature,
    ) -> Result<Self, HnnError> {
        if model
            .states
            .iter()
            .any(|state| matches!(state, KeyState::Held { .. }))
        {
            return Err(HnnError::Unadmitted {
                reason: "a World-key probe has no unresolved held key",
            });
        }
        let live: Vec<usize> = model
            .states
            .iter()
            .enumerate()
            .filter_map(|(key, state)| matches!(state, KeyState::Live(_)).then_some(key))
            .collect();
        if live.is_empty() {
            return Err(HnnError::Unadmitted {
                reason: "a World-key probe has at least one current compatible key",
            });
        }
        // Admission and the complete producer/opening equality precede chart construction.
        let zero = vec![Rat::zero(); feature.preparation().controls()];
        let baseline = feature.controlled_word(word, &zero)?;
        for &key in &live {
            if model.keys[key].face().is_none() {
                return Err(HnnError::Unadmitted {
                    reason: "every live key declares the compared World face of the probe",
                });
            }
        }
        let mut setup = CoupledProbeSetup {
            tick: model.tick,
            keys: live.clone(),
            chart_constructions: 0,
            native_passages: 0,
            coefficient_values: 0,
            coefficient_bits: 0,
        };
        let mut keys = Vec::with_capacity(live.len());
        for key in live {
            let (law, fibre) = model.live(key)?;
            let mut charts = Vec::with_capacity(feature.phases().junction_steps());
            for offset in 0..feature.phases().junction_steps() {
                let commit = model
                    .tick
                    .checked_add(u64::try_from(offset).map_err(|_| HnnError::CountOverflow)?)
                    .ok_or(HnnError::CountOverflow)?;
                charts.push(law.charts(commit)?);
                setup.chart_constructions = setup
                    .chart_constructions
                    .checked_add(1)
                    .ok_or(HnnError::CountOverflow)?;
            }
            let mut read = |opening: &Word<'_>, start: &[Rat]| {
                setup.native_passages = setup
                    .native_passages
                    .checked_add(1)
                    .ok_or(HnnError::CountOverflow)?;
                passage(law, &charts, start, opening, feature)
            };
            let origin = read(&baseline, &fibre.point)?;
            let mut controls = Vec::with_capacity(zero.len());
            for coordinate in 0..zero.len() {
                let mut unit = zero.clone();
                unit[coordinate] = Rat::one();
                controls.push(
                    read(&feature.controlled_word(word, &unit)?, &fibre.point)?
                        .difference(&origin)?,
                );
            }
            let mut directions = Vec::with_capacity(fibre.directions.len());
            for direction in &fibre.directions {
                directions
                    .push(read(&baseline, &add(&fibre.point, direction))?.difference(&origin)?);
            }
            // Joint guard covers source controls and the SAME fibre coordinates, including their
            // later feedback. Its energy is read by the native owner, never interpolated here.
            if let Some((first, rest)) = controls
                .iter()
                .chain(&directions)
                .collect::<Vec<_>>()
                .split_first()
            {
                let sum = rest
                    .iter()
                    .try_fold((**first).clone(), |sum, next| sum.plus(next))?;
                let start = fibre
                    .directions
                    .iter()
                    .fold(fibre.point.clone(), |x, d| add(&x, d));
                let opening = feature.controlled_word(word, &vec![Rat::one(); zero.len()])?;
                if read(&opening, &start)?.difference(&origin)? != sum {
                    return Err(HnnError::Unadmitted {
                        reason: "the coupled return is affine jointly in controls and model state",
                    });
                }
            }
            let returned = KeyReturn {
                key,
                origin,
                controls,
                directions,
            };
            for column in std::iter::once(returned.origin.as_change())
                .chain(returned.controls.iter().cloned())
                .chain(returned.directions.iter().cloned())
            {
                for value in column
                    .waves
                    .iter()
                    .flat_map(|(a, b)| a.iter().chain(b))
                    .chain(
                        column
                            .features
                            .iter()
                            .flat_map(|(_, f, l)| f.iter().chain(l)),
                    )
                    .chain(column.faces.iter().flat_map(|(_, f)| f.iter()))
                {
                    setup.coefficient_values = setup
                        .coefficient_values
                        .checked_add(1)
                        .ok_or(HnnError::CountOverflow)?;
                    setup.coefficient_bits = setup
                        .coefficient_bits
                        .checked_add(value_bits(value))
                        .ok_or(HnnError::CountOverflow)?;
                }
            }
            keys.push(returned);
        }
        Ok(Self { keys, setup })
    }

    pub(in crate::hnn::physical::action) fn setup(&self) -> &CoupledProbeSetup {
        &self.setup
    }

    pub(in crate::hnn::physical::action) fn image(
        &self,
        key: usize,
        control: &[Rat],
    ) -> Result<CoupledProbeImage, HnnError> {
        self.keys.iter().find(|returned| returned.key == key).ok_or(HnnError::Unadmitted {
            reason: "a coupled probe image names a current compatible key of its prepared family",
        })?.evaluate(self.setup.tick,control)
    }
}

/// The original native recurrence, sharing already constructed Robin charts at their actual
/// model commits. Post-step faces are read beside the returned Word, at the same station ranks
/// as `WorldModel::coupled_at_on`. The native owner checks all work/shape/admission laws.
fn passage(
    law: &ModelKey,
    charts: &[ModelCharts],
    start: &[Rat],
    word: &Word<'_>,
    feature: &ProspectiveFeature,
) -> Result<Values, HnnError> {
    let mut state = start.to_vec();
    let mut faces = Vec::new();
    if let Some(face) = law.face() {
        for (station, epoch) in feature.phases().epochs().enumerate() {
            if feature.compared()[station] && epoch == 0 {
                faces.push((station, face.read(&state)?));
            }
        }
    }
    let mut returns = |t: usize, incident: &[Rat]| {
        let at = charts
            .get(t.checked_sub(1).ok_or(HnnError::CountOverflow)?)
            .ok_or(HnnError::CountOverflow)?;
        let reflected = add(&at.p.apply(&state)?, &at.q.apply(incident)?);
        state = add(&at.f.apply(&state)?, &at.g.apply(incident)?);
        if let Some(face) = law.face() {
            for (station, epoch) in feature.phases().epochs().enumerate() {
                if feature.compared()[station] && epoch == t {
                    faces.push((station, face.read(&state)?));
                }
            }
        }
        Ok(reflected)
    };
    let (native, _) = word.prospective_coupled_passage(
        feature.preparation().ring(),
        feature.phases(),
        feature.compared(),
        &mut returns,
        &mut |_, _| Ok(()),
    )?;
    Ok(Values {
        waves: native.waves,
        features: native.features,
        faces,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hnn::tests::support::{contact, small_field};
    use crate::hnn::word::action::PortPreparation;
    use crate::hnn::{Constitution, Current, SourceMoment, WordOpening};
    use crate::holon::{Holon, PortHolon};
    use crate::ratio::{integer, linear::inertia::SymmetricForm};
    use std::sync::Arc;

    #[test]
    fn equal_valued_foreign_openings_are_refused_before_coupled_setup() {
        let field = small_field(&[2, 2], vec![contact(0, 1, 2, 0)], 1);
        let theta = Constitution::initial(&field, crate::hnn::constitution::CAMPAIGN_ONE_BUDGET)
            .unwrap()
            .with_ports(1, None, None, Some(ExactRatMatrix::identity(4).unwrap()))
            .unwrap();
        let current = Current::at_rest(&field);
        let moment = SourceMoment::open(&field, &current);
        let first = Word::open_source_exact_received(
            &field,
            &theta,
            &current,
            Arc::new(moment.clone()),
            &WordOpening::Rest,
        )
        .unwrap()
        .0;
        let foreign = Word::open_source_exact_received(
            &field,
            &theta,
            &current,
            Arc::new(moment),
            &WordOpening::Rest,
        )
        .unwrap()
        .0;
        assert_eq!(first.change().unwrap(), foreign.change().unwrap());
        assert_eq!(first.operands(), foreign.operands());
        assert_eq!(first.opened_at(), foreign.opened_at());
        let phases =
            ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let preparation = PortPreparation::new(
            &field,
            0,
            ExactRatMatrix::shaped(4, 0, vec![vec![]; 4]).unwrap(),
        )
        .unwrap();
        let feature = first
            .prospective_feature(&phases, &preparation, &[true])
            .unwrap();
        let holon = Holon::new(
            PortHolon::medium(
                &ExactRatMatrix::zero(4, 4).unwrap(),
                &ExactRatMatrix::zero(4, 4).unwrap(),
                SymmetricForm::from_rows(
                    (0..4)
                        .map(|i| {
                            (0..4)
                                .map(|j| if i == j { Rat::one() } else { Rat::zero() })
                                .collect()
                        })
                        .collect(),
                )
                .unwrap(),
                &ExactRatMatrix::identity(4).unwrap(),
                false,
            )
            .unwrap(),
        )
        .unwrap();
        let key = ModelKey::declare(
            ReferenceHolon::new(holon, integer(1), Scheme::Midpoint).unwrap(),
            vec![integer(2); 4],
        )
        .unwrap()
        .with_face(
            ReceiverFace::new(
                ExactRatMatrix::zero(4, 0).unwrap(),
                ExactRatMatrix::zero(4, 4).unwrap(),
                vec![Rat::zero(); 4],
                vec![Rat::zero(); 4],
            )
            .unwrap(),
            0,
        )
        .unwrap();
        let model = WorldModel::found(vec![key], 0).unwrap();
        let error = match ProbeReturns::build(&model, &foreign, &feature) {
            Err(error) => error,
            Ok(_) => panic!("equal coordinates do not confer a producing identity"),
        };
        assert!(matches!(error,HnnError::Unadmitted { reason } if reason ==
            "a prospective control reads its own whole unrun source opening"));
        assert_eq!(first.ticks(), 0);
        assert_eq!(foreign.ticks(), 0);
    }
}
