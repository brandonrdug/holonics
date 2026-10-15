//! One shared receiving algebra for scored and hypothetical OUTPUT prefixes.
//! The wave is already produced. Tree overlays and the likelihood population
//! are detached; this owner advances no native Word, source or material.

use super::*;

mod enclosure;
pub use enclosure::{ConditionalReceivingEnclosure, ReceivingMapRelease, ReceivingWaveEnclosure};

/// One real population mass enclosure, with its actual code and deposition
/// operands. It does not invent a complex phase for a real mixture.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConditionalReceivingClass {
    pub model: ExactInterval,
    pub model_code: ExactInterval,
    pub tree_code: ExactInterval,
    pub step: ReceivingStep,
}

/// The elemental read used BOTH by actual scoring and a detached conditional
/// read. `PortPopulation` owns its exact enclosure and code, not a new log chart.
pub fn conditional_class(
    population: &PortPopulation,
    ring: usize,
    combined: &Face,
    tree: &LandmarkFace,
    class: usize,
) -> Result<ConditionalReceivingClass, HnnError> {
    let (step, model_code, tree_code) = score_class(population, ring, combined, tree, class)?;
    Ok(ConditionalReceivingClass {
        model: population
            .face_of(&step.faces())
            .map_err(population_refusal)?,
        model_code,
        tree_code,
        step,
    })
}

// Score and conditional selection share EXACTLY this step/code algebra. Score
// does not allocate an unused all-class mass vector or materialize a log of an
// outward face_of box: code_of retains its own existing enclosure realization.
pub(super) fn score_class(
    population: &PortPopulation,
    ring: usize,
    combined: &Face,
    tree: &LandmarkFace,
    class: usize,
) -> Result<(ReceivingStep, ExactInterval, ExactInterval), HnnError> {
    if tree.probabilities.len() != combined.cells().len() || tree.grain != combined.grain() {
        return Err(HnnError::Shape {
            what: "a conditional tree and combined face keep their full class domain and grain",
            expected: tree.probabilities.len(),
            found: combined.cells().len(),
        });
    }
    score_mass(
        population,
        ring,
        face_enclosure(combined, class)?,
        tree,
        class,
    )
}

fn score_mass(
    population: &PortPopulation,
    ring: usize,
    combined: ExactInterval,
    tree: &LandmarkFace,
    class: usize,
) -> Result<(ReceivingStep, ExactInterval, ExactInterval), HnnError> {
    let q_tree = tree
        .probabilities
        .get(class)
        .ok_or(HnnError::CellOutside {
            code: class,
            alphabet: tree.probabilities.len(),
        })?
        .clone();
    let step = ReceivingStep {
        ring,
        tree: q_tree,
        combined,
    };
    let code = population
        .code_of(&step.faces())
        .map_err(population_refusal)?;
    let tree_code = code_length(&step.tree)?;
    Ok((step, code, tree_code))
}

/// Counts of actual owner attempts. These are not a complete rational-operation,
/// memory, wall-time or native-forward count; native execution is not called here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConditionalReceivingWork {
    pub address_reads: usize,
    pub raw_face_checks: usize,
    pub tree_faces: usize,
    pub combined_faces: usize,
    pub class_reads: usize,
    pub population_receives: usize,
}

/// The original complex combined face remains separate from the REAL population
/// mass enclosures. `leaders` is a conservative enclosure fibre: a class stays
/// possible when its upper mass reaches the largest lower mass. Overlap or an
/// exact tie is not collapsed. A single class has strict separation from all
/// other upper bounds; multiple classes do not assert independent attainability.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConditionalReceivingRead {
    pub station: usize,
    pub tree: LandmarkFace,
    pub combined: ReceivingRead,
    pub combined_face: Face,
    /// The declared reference family, when a Map release enclosure was supplied.
    /// `combined` and `combined_face` remain the separately executed point reading.
    pub enclosure: Option<ConditionalReceivingEnclosure>,
    pub classes: Vec<ConditionalReceivingClass>,
    pub leaders: Vec<usize>,
    pub work: ConditionalReceivingWork,
}

fn possible_leaders(classes: &[ConditionalReceivingClass]) -> Result<Vec<usize>, HnnError> {
    let lower = classes
        .iter()
        .map(|class| &class.model.lower)
        .max()
        .ok_or(HnnError::Shape {
            what: "a conditional receiving face has a nonempty class domain",
            expected: 1,
            found: 0,
        })?;
    Ok(classes
        .iter()
        .enumerate()
        .filter_map(|(class, read)| (&read.model.upper >= lower).then_some(class))
        .collect())
}

impl ReceivingPhases {
    /// Read the next station after exactly this hypothetical OUTPUT prefix.
    /// It is independent of a prospective source placement. Only prefix classes
    /// are received on transient tree overlays/population copies AFTER their own
    /// readings. The next class, suffix and future target are not arguments.
    ///
    /// The caller owns the producing Word/source/current/clock binding. This
    /// pure numerical reading carries no pending, comparison or publish token.
    /// `ConstitutionRead` is required; lower-level `FieldMaterial` stays unable
    /// to read the tree or population. No blanket word family is constructed.
    pub fn conditional_read(
        &self,
        constitution: &impl ConstitutionRead,
        address: &ActiveAddress,
        raw_waves: &Faces,
        output_prefix: &[usize],
    ) -> Result<ConditionalReceivingRead, HnnError> {
        self.conditional_read_with_enclosures(constitution, address, raw_waves, output_prefix, None)
    }

    fn conditional_read_with_enclosures(
        &self,
        constitution: &impl ConstitutionRead,
        address: &ActiveAddress,
        raw_waves: &Faces,
        output_prefix: &[usize],
        enclosures: Option<&[ReceivingWaveEnclosure]>,
    ) -> Result<ConditionalReceivingRead, HnnError> {
        let station = output_prefix.len();
        if station >= self.aperture
            || raw_waves.logits.len() != self.aperture
            || raw_waves.faces.len() != self.aperture
            || raw_waves
                .faces
                .iter()
                .any(|face| face.grain() != self.grain)
        {
            return Err(HnnError::Shape {
                what: "a conditional read keeps the complete producing wave partition and a strict earlier prefix",
                expected: self.aperture,
                found: raw_waves.logits.len(),
            });
        }
        let tree = constitution
            .landmarks(self.ring)
            .ok_or(HnnError::MissingReceivingMap { ring: self.ring })?;
        let width = tree
            .declaration()
            .alphabet
            .checked_mul(2)
            .ok_or(HnnError::CountOverflow)?;
        for (logits, face) in raw_waves.logits.iter().zip(&raw_waves.faces) {
            if logits.len() != width
                || Face::of_read(
                    &ReceivingRead::of_logits(logits.clone(), self.grain),
                    self.grain,
                )? != *face
            {
                return Err(HnnError::Shape {
                    what: "every producing raw station has the complete class/phase/fibre realization",
                    expected: width,
                    found: logits.len(),
                });
            }
        }
        let mut population = constitution
            .population(self.ring)
            .ok_or(HnnError::MissingReceivingMap { ring: self.ring })?
            .clone();
        let addresses = self.addresses(address, output_prefix)?;
        // Only the prefix and CURRENT station are needed, not unknown suffix
        // faces. Existing Window consumes only earlier classes before each face.
        let trees = window_faces(tree, &addresses[..station + 1], output_prefix, self.grain)?;
        let mut class_reads = 0usize;
        for (j, &class) in output_prefix.iter().enumerate() {
            let combined =
                ReceivingRead::combined(raw_waves.logits[j].clone(), &trees[j], self.grain)?;
            let face = Face::of_read(&combined, self.grain)?;
            let reading = match enclosures {
                Some(enclosures) => {
                    let enclosure = enclosures[j].combined(&trees[j])?;
                    enclosed_class(&population, self.ring, &enclosure, &trees[j], class)?
                }
                None => conditional_class(&population, self.ring, &face, &trees[j], class)?,
            };
            population
                .receive(&reading.step.faces())
                .map_err(population_refusal)?;
            class_reads = class_reads.checked_add(1).ok_or(HnnError::CountOverflow)?;
        }
        let tree = trees[station].clone();
        let combined =
            ReceivingRead::combined(raw_waves.logits[station].clone(), &tree, self.grain)?;
        let combined_face = Face::of_read(&combined, self.grain)?;
        let enclosure = enclosures
            .map(|enclosures| enclosures[station].combined(&tree))
            .transpose()?;
        let classes = (0..tree.probabilities.len())
            .map(|class| match &enclosure {
                Some(enclosure) => enclosed_class(&population, self.ring, enclosure, &tree, class),
                None => conditional_class(&population, self.ring, &combined_face, &tree, class),
            })
            .collect::<Result<Vec<_>, HnnError>>()?;
        let leaders = possible_leaders(&classes)?;
        class_reads = class_reads
            .checked_add(classes.len())
            .ok_or(HnnError::CountOverflow)?;
        Ok(ConditionalReceivingRead {
            station,
            tree,
            combined,
            combined_face,
            enclosure,
            classes,
            leaders,
            work: ConditionalReceivingWork {
                tree_faces: station + 1,
                combined_faces: station + 1,
                address_reads: self.aperture,
                raw_face_checks: self.aperture,
                class_reads,
                population_receives: station,
            },
        })
    }
}

fn enclosed_class(
    population: &PortPopulation,
    ring: usize,
    enclosure: &ConditionalReceivingEnclosure,
    tree: &LandmarkFace,
    class: usize,
) -> Result<ConditionalReceivingClass, HnnError> {
    let mass = enclosure.masses.get(class).ok_or(HnnError::CellOutside {
        code: class,
        alphabet: enclosure.masses.len(),
    })?;
    let (step, model_code, tree_code) = score_mass(population, ring, mass.clone(), tree, class)?;
    Ok(ConditionalReceivingClass {
        model: population
            .face_of(&step.faces())
            .map_err(population_refusal)?,
        model_code,
        tree_code,
        step,
    })
}

#[cfg(test)]
mod tests;
