//! Two current native checkpoint operands at the exterior boundary.
//! Fixed declarations still use ContinuingState; a construction additionally
//! carries its present immutable resonator bases. No old passage decoder or
//! inferred missing current is introduced here.

use holonics::hnn::constitution::ContinuingState;
use holonics::hnn::reference::{ContinuingConstruction, PublicationImage, Reference, Resident};
use holonics::hnn::{Constitution, Current, Field, HnnError};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NativeCheckpoint {
    State(ContinuingState),
    Construction(ContinuingConstruction),
    Publication(PublicationImage),
}

impl NativeCheckpoint {
    pub fn from_text(text: &str) -> Result<Self, HnnError> {
        if text.starts_with("publication-current ") {
            text.parse().map(Self::Publication)
        } else if text.starts_with("continuing-construction ") {
            ContinuingConstruction::from_text(text).map(Self::Construction)
        } else {
            ContinuingState::from_text(text).map(Self::State)
        }
    }

    pub fn to_text(&self) -> String {
        match self {
            Self::Publication(image) => image.to_string(),
            Self::State(state) => state.to_text(),
            Self::Construction(construction) => construction.to_text(),
        }
    }

    pub fn mount(
        &self,
        reference: &Reference,
        field: &Field,
        opening: Constitution,
    ) -> Result<Resident, HnnError> {
        match self {
            Self::Publication(image) => {
                image.restore(reference, field, &Current::at_rest(field), opening)
            }
            Self::State(state) => {
                reference.mount_continued(field, &Current::at_rest(field), opening, state)
            }
            Self::Construction(construction) => {
                reference.mount_construction(field, &Current::at_rest(field), opening, construction)
            }
        }
    }
}
