//! A current immutable resonator declaration beside the complete native passage.
//!
//! This is not a saved producing constitution. Learned values, Gram statistics,
//! carries, clocks and Arrived remain solely in the existing ContinuingState.
//! Restore reconstructs declared bases before invoking the native whole-state
//! consumer; it never re-founds learned laws or replays source observations.

use super::*;
use crate::hnn::constitution::{ContinuingState, text_residue};
use crate::hnn::ring::{PumpDeclaration, PumpStep, ResonatorMaterial};
use crate::hnn::state_text::{counted, keyed, line, refused, value};

/// A saved whole passage and its current immutable resonator bases. The caller
/// still supplies the same Field and other declared material. The exact Field
/// description and the native material identity must both match on restore.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContinuingConstruction {
    field: Vec<bool>,
    resonators: Vec<(usize, ResonatorMaterial)>,
    state: ContinuingState,
}

fn declaration(material: &ResonatorMaterial) -> Result<ResonatorMaterial, HnnError> {
    let (c, k, d, _) = material.gain_bases();
    let mut declared = ResonatorMaterial::new(
        c.clone(),
        k.clone(),
        d.clone(),
        material.base_pump().cloned(),
    )?;
    if let Some(law) = material.base_saturation() {
        declared = declared.with_symmetric_saturation(law.coefficient().clone())?;
    }
    Ok(declared)
}

impl Reference {
    /// Save an actual completed native passage, including present immutable
    /// resonator bases. All existing whole-state save guards remain in force.
    pub fn continuing_construction(
        &self,
        resident: &Resident,
        source: usize,
    ) -> Result<ContinuingConstruction, HnnError> {
        let _cost = crate::hnn::constitution::migration_profile::Span::begin("capture.continuing_construction", None);
        let state = resident.continuing_state(source)?;
        let mut resonators = Vec::new();
        for ring in 0..resident.field.rings().len() {
            if let Some(material) = resident.constitution.ring_resonator(ring) {
                resonators.push((ring, declaration(material)?));
            }
        }
        Ok(ContinuingConstruction {
            field: resident.field.describe(self.budget, self.pending_capacity),
            resonators,
            state,
        })
    }

    /// Reconstruct only immutable declarations, then use the SAME native
    /// mount_continued for all learned material, current, carry and Arrived.
    /// A conflicting predeclared resonator is refused rather than overwritten.
    pub fn mount_construction(
        &self,
        field: &Field,
        current: &Current,
        mut opening: Constitution,
        construction: &ContinuingConstruction,
    ) -> Result<Resident, HnnError> {
        if field.describe(self.budget, self.pending_capacity) != construction.field {
            return refused(
                "a continuing construction uses its exact declared Field and resource code",
            );
        }
        for (ring, material) in &construction.resonators {
            if *ring >= field.rings().len() {
                return refused("a declared resonator belongs to the continuing Field");
            }
            if let Some(existing) = opening.ring_resonator(*ring) {
                if declaration(existing)? != *material {
                    return refused(
                        "a continuing construction does not replace a conflicting immutable resonator",
                    );
                }
            } else {
                opening = opening.with_ring_resonator(field, *ring, material.clone())?;
            }
        }
        self.mount_continued(field, current, opening, &construction.state)
    }
}

struct Reader<'a> {
    rest: &'a str,
}
impl<'a> Reader<'a> {
    fn line(&mut self, what: &'static str) -> Result<&'a str, HnnError> {
        let (line, rest) = self
            .rest
            .split_once('\n')
            .ok_or(HnnError::ContinuingState { what })?;
        self.rest = rest;
        Ok(line)
    }
    fn number(&mut self, key: &str, what: &'static str) -> Result<usize, HnnError> {
        let values: Vec<usize> = counted(self.line(what)?, key, 1, what)?;
        Ok(values[0])
    }
    fn matrix(&mut self) -> Result<ExactRatMatrix, HnnError> {
        let shape: Vec<usize> = counted(
            self.line("a declared material form")?,
            "form",
            2,
            "a declared material form",
        )?;
        let [m, n] = [shape[0], shape[1]];
        m.checked_mul(n).ok_or(HnnError::CountOverflow)?;
        if m > self.rest.len() || n > self.rest.len() {
            return refused("a declared material form fits its remaining text");
        }
        let mut rows = Vec::new();
        rows.try_reserve_exact(m)
            .map_err(|_| HnnError::ContinuingState {
                what: "the declared form allocation",
            })?;
        for _ in 0..m {
            rows.push(counted(
                self.line("a declared form row")?,
                "row",
                n,
                "a declared form row",
            )?);
        }
        Ok(ExactRatMatrix::shaped(m, n, rows)?)
    }
}

impl ContinuingConstruction {
    /// The existing native whole state, without changing its serialization law.
    pub fn state(&self) -> &ContinuingState {
        &self.state
    }

    /// Current declared resonators; the gains here are founding units. Actual
    /// learned gains and all their statistics remain in state().
    pub fn declared_resonators(&self) -> &[(usize, ResonatorMaterial)] {
        &self.resonators
    }

    pub fn to_text(&self) -> String {
        let _cost = crate::hnn::constitution::migration_profile::Span::begin("capture.construction_to_text", None);
        let mut s = String::from("continuing-construction 1\n");
        let bits: String = self
            .field
            .iter()
            .map(|b| if *b { '1' } else { '0' })
            .collect();
        line(&mut s, "field", [bits]);
        line(&mut s, "resonators", [self.resonators.len()]);
        for (ring, material) in &self.resonators {
            line(&mut s, "ring", [*ring]);
            let (c, k, d, _) = material.gain_bases();
            for form in [c, k, d] {
                line(&mut s, "form", [form.rows(), form.columns()]);
                for row in form.to_rows() {
                    line(&mut s, "row", row);
                }
            }
            match material.base_pump() {
                None => line(&mut s, "pump", ["none".to_string()]),
                Some(pump) => {
                    let step = match pump.step() {
                        PumpStep::Stand => 0,
                        PumpStep::Quarter => 1,
                        PumpStep::Half => 2,
                        PumpStep::ThreeQuarters => 3,
                    };
                    line(
                        &mut s,
                        "pump",
                        [
                            pump.strength().to_string(),
                            pump.axis().cos().to_string(),
                            pump.axis().sin().to_string(),
                            step.to_string(),
                        ],
                    );
                }
            }
            line(
                &mut s,
                "quartic",
                [material
                    .base_saturation()
                    .map_or_else(|| "none".to_string(), |q| q.coefficient().to_string())],
            );
        }
        let native = self.state.to_text();
        line(&mut s, "native-state", [native.len()]);
        s += &native;
        let count = s.len();
        let residue = text_residue(&s);
        line(
            &mut s,
            "construction-check",
            [count.to_string(), residue.to_string()],
        );
        s
    }

    pub fn from_text(text: &str) -> Result<Self, HnnError> {
        let at = text
            .rfind("\nconstruction-check ")
            .ok_or(HnnError::ContinuingState {
                what: "the continuing construction check",
            })?
            + 1;
        let head = &text[..at];
        let check = keyed(
            text[at..].trim_end_matches('\n'),
            "construction-check",
            "the continuing construction check",
        )?;
        if check.len() != 2
            || value::<usize>(check.first(), "the construction length")? != head.len()
            || value::<u128>(check.get(1), "the construction residue")? != text_residue(head)
        {
            return refused("the continuing construction check differs");
        }
        let mut r = Reader { rest: head };
        if r.line("the construction version")? != "continuing-construction 1" {
            return refused("the continuing construction version");
        }
        let field_line = keyed(
            r.line("the construction Field")?,
            "field",
            "the construction Field",
        )?;
        let [field_bits] = field_line.as_slice() else {
            return refused("the construction Field code");
        };
        let field = field_bits
            .bytes()
            .map(|b| match b {
                b'0' => Ok(false),
                b'1' => Ok(true),
                _ => refused("a binary native Field description"),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let count = r.number("resonators", "the declared resonator count")?;
        if count > r.rest.len() {
            return refused("the declared resonators fit their text");
        }
        let mut resonators = Vec::new();
        for _ in 0..count {
            let ring = r.number("ring", "the declared resonator ring")?;
            if resonators
                .last()
                .is_some_and(|(previous, _)| *previous >= ring)
            {
                return refused("declared resonators have unique ascending rings");
            }
            let c = r.matrix()?;
            let k = r.matrix()?;
            let d = r.matrix()?;
            let fields = keyed(r.line("the declared pump")?, "pump", "the declared pump")?;
            let pump = match fields.as_slice() {
                ["none"] => None,
                [strength, cos, sin, step] => {
                    let step = match *step {
                        "0" => PumpStep::Stand,
                        "1" => PumpStep::Quarter,
                        "2" => PumpStep::Half,
                        "3" => PumpStep::ThreeQuarters,
                        _ => return refused("a declared finite pump step"),
                    };
                    let axis = crate::holon::parametron::Carrier::new(
                        value(Some(cos), "the declared pump cosine")?,
                        value(Some(sin), "the declared pump sine")?,
                    )?;
                    Some(PumpDeclaration::new(
                        value(Some(strength), "the declared pump strength")?,
                        axis,
                        step,
                    )?)
                }
                _ => return refused("the declared pump form"),
            };
            let mut material = ResonatorMaterial::new(c, k, d, pump)?;
            let quartic = keyed(
                r.line("the declared quartic")?,
                "quartic",
                "the declared quartic",
            )?;
            match quartic.as_slice() {
                ["none"] => {}
                [coefficient] => {
                    material = material.with_symmetric_saturation(value(
                        Some(coefficient),
                        "the declared quartic coefficient",
                    )?)?
                }
                _ => return refused("the declared quartic form"),
            }
            resonators.push((ring, material));
        }
        let bytes = r.number("native-state", "the complete native state length")?;
        if r.rest.len() != bytes {
            return refused("the complete native state extent");
        }
        let state = ContinuingState::from_text(r.rest)?;
        Ok(Self {
            field,
            resonators,
            state,
        })
    }
}
