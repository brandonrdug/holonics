//! Internal current-passage codec for already admitted translation charts.
//! Located encodings keep a refusal until their complete constraint codec exists.

use super::*;
use crate::hnn::{
    HnnError,
    state_text::{Next, keyed, line, value, values},
};

impl Encoded {
    pub(crate) fn write_passage(&self, s: &mut String, field: &Field) -> Result<(), HnnError> {
        field.admit(self)?;
        if self.chart.advances.is_some() || self.chart.founded.is_some() {
            return Err(HnnError::ContinuingState {
                what: "a located encoding needs its complete native constraint codec",
            });
        }
        match &self.chart.producer {
            Some(producer) if producer == field && self.chart.sources.len() == 1 => {
                let mut labels = self
                    .chart
                    .labels
                    .iter()
                    .enumerate()
                    .filter_map(|(class, label)| label.map(|l| (l, class)))
                    .collect::<Vec<_>>();
                labels.sort();
                if labels
                    .iter()
                    .enumerate()
                    .any(|(index, (label, _))| index != *label)
                {
                    return Err(HnnError::ContinuingState {
                        what: "a driven chart retains its declared label incidence",
                    });
                }
                line(
                    s,
                    "saved-encoded",
                    ["driven".to_owned(), self.chart.sources[0].0.to_string()],
                );
                line(
                    s,
                    "encoded-incidence",
                    labels.iter().map(|(_, class)| class),
                );
            }
            None => line(
                s,
                "saved-encoded",
                ["identity".to_owned(), self.chart.classes.to_string()],
            ),
            _ => {
                return Err(HnnError::ContinuingState {
                    what: "the saved encoding's producing Field",
                });
            }
        }
        line(s, "encoded-cells", self.classes_read());
        Ok(())
    }

    pub(crate) fn read_passage<'a>(field: &Field, next: Next<'_, 'a>) -> Result<Self, HnnError> {
        let what = "a saved native encoding";
        let header = keyed(next(what)?, "saved-encoded", what)?;
        let chart = match header.as_slice() {
            ["driven", ring] => {
                let ring = value(Some(ring), what)?;
                let incidence = values(&keyed(next(what)?, "encoded-incidence", what)?, what)?;
                DrivenEntrance::found(field, ring, BoundaryIncidence::declared(incidence)?)?.chart
            }
            ["identity", classes] => {
                let classes = value(Some(classes), what)?;
                if classes == 0 || classes > field.alphabet() {
                    return Err(HnnError::ContinuingState { what });
                }
                Arc::new(EncodedChart {
                    classes,
                    sources: holding_sources(field, classes)?,
                    decoder: ExactRatMatrix::identity(classes)?,
                    fibre: Vec::new(),
                    labels: (0..classes).map(Some).collect(),
                    advances: None,
                    founded: None,
                    producer: None,
                })
            }
            _ => return Err(HnnError::ContinuingState { what }),
        };
        let classes: Vec<usize> = values(&keyed(next(what)?, "encoded-cells", what)?, what)?;
        if classes.iter().any(|&class| class >= chart.classes) {
            return Err(HnnError::ContinuingState { what });
        }
        let encoded = Self {
            cells: classes
                .into_iter()
                .map(|class| PortCell { class })
                .collect(),
            chart,
        };
        field.admit(&encoded)?;
        Ok(encoded)
    }
}

pub(crate) fn saved_cells(classes: Vec<usize>, alphabet: usize) -> Result<Vec<PortCell>, HnnError> {
    if classes.iter().any(|&class| class >= alphabet) {
        return Err(HnnError::ContinuingState {
            what: "saved target cells belong to their actual alphabet",
        });
    }
    Ok(classes
        .into_iter()
        .map(|class| PortCell { class })
        .collect())
}
