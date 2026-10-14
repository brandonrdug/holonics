//! Selected incoming crossings of the same physical section. The native plan
//! owns the opening response and comparison; these are only its actual samples.
use super::*;
use holonics::hnn::word::variation::gain::{StationIncomingColumns, StationSectionSamples};

/// Only the numerical dependencies compiled by this sampler. The opaque native
/// plan's issuance and opening response stay with the fresh packet, not the graph.
#[derive(PartialEq, Eq)]
pub(super) struct SamplingLayout {
    receiver: usize,
    relative_ticks: Vec<usize>,
    coordinates: Vec<usize>,
    columns: bool,
    windows: Vec<Vec<bool>>,
}
impl SamplingLayout {
    pub(super) fn of(packet: &PhysicalSectionPacket<'_>) -> Result<Option<Self>, HnnError> {
        packet
            .station_plan()
            .map(|plan| {
                let relative_ticks = plan
                    .station_ticks()
                    .iter()
                    .map(|tick| {
                        tick.checked_sub(packet.opened_at()).filter(|t| *t < packet.ticks())
                    .ok_or(HnnError::Unadmitted {
                        reason: "station sample clocks lie inside this actual native section",
                    })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(Self {
                    receiver: plan.receiver(),
                    relative_ticks,
                    coordinates: plan.input_coordinates().to_vec(),
                    columns: plan.observes_columns(),
                    windows: plan.window_masks().to_vec(),
                })
            })
            .transpose()
    }
}

pub(super) struct Samples {
    anchors: Vec<Vec<Scalar>>,
    columns: Option<(Vec<Vec<Vec<Scalar>>>, Vec<Vec<Vec<Scalar>>>)>,
    windows: Vec<Option<[Scalar; 3]>>,
}
impl Samples {
    pub(super) fn new(packet: &PhysicalSectionPacket<'_>) -> Option<Self> {
        packet.station_plan().map(|plan| Self {
            anchors: Vec::new(),
            columns: plan.observes_columns().then(|| (Vec::new(), Vec::new())),
            windows: vec![None; plan.window_masks().len()],
        })
    }
    pub(super) fn capture(
        &mut self,
        z: &Scalar,
        packet: &PhysicalSectionPacket<'_>,
        local: usize,
        anchors: &[Vec<Scalar>],
        states: &[[Vec<Scalar>; 2]],
        omega: &[Vec<Scalar>],
        centers: &[Vec<Scalar>],
        radii: &[Vec<Scalar>],
    ) -> Result<(), HnnError> {
        let plan = packet.station_plan().ok_or(HnnError::Unadmitted {
            reason: "station samples consume their actual native before-motion plan",
        })?;
        let clock = packet
            .opened_at()
            .checked_add(local)
            .ok_or(HnnError::CountOverflow)?;
        if plan.station_ticks().contains(&clock) {
            self.anchors.push(
                anchors
                    .get(plan.receiver())
                    .cloned()
                    .ok_or(HnnError::CountOverflow)?,
            );
            if let Some((sample_centers, sample_radii)) = &mut self.columns {
                let select = |rows: &[Vec<Scalar>]| {
                    rows.iter()
                        .map(|row| {
                            plan.input_coordinates()
                                .iter()
                                .map(|&i| row.get(i).cloned().ok_or(HnnError::CountOverflow))
                                .collect::<Result<Vec<_>, _>>()
                        })
                        .collect::<Result<Vec<_>, _>>()
                };
                sample_centers.push(select(centers)?);
                sample_radii.push(select(radii)?);
            }
        }
        let half_h = packet.operands().step() / integer(2);
        for (a, (mask, window)) in plan
            .window_masks()
            .iter()
            .zip(&mut self.windows)
            .enumerate()
        {
            if !mask.get(local).copied().unwrap_or(false) {
                continue;
            }
            let [u, w] = states.get(a).ok_or(HnnError::CountOverflow)?;
            let rate = omega.get(a).ok_or(HnnError::CountOverflow)?;
            let slip = sub(w, rate);
            let strain = add(u, &scale(rate, &half_h));
            // The native window law: squared slip, midpoint strain and rate,
            // accumulated only through its declared original support mask.
            let terms = [
                dot(z, &slip, &slip),
                dot(z, &strain, &strain),
                dot(z, rate, rate),
            ];
            let accumulated =
                window.get_or_insert_with(|| std::array::from_fn(|_| z.c(Rat::zero())));
            for (sum, term) in accumulated.iter_mut().zip(terms) {
                *sum = sum.add(&term);
            }
        }
        Ok(())
    }
    pub(super) fn values(&self) -> Vec<Scalar> {
        let mut values: Vec<_> = self.anchors.iter().flatten().cloned().collect();
        if let Some((centers, radii)) = &self.columns {
            values.extend(centers.iter().chain(radii).flatten().flatten().cloned());
        }
        values.extend(self.windows.iter().flatten().flatten().cloned());
        values
    }
    pub(super) fn host_bits(&self) -> Result<u64, HnnError> {
        fn allocation<T>(xs: &Vec<T>) -> Result<usize, HnnError> {
            xs.capacity()
                .checked_mul(core::mem::size_of::<T>())
                .ok_or(HnnError::CountOverflow)
        }
        let mut bytes = core::mem::size_of::<Self>();
        bytes = bytes
            .checked_add(allocation(&self.anchors)?)
            .ok_or(HnnError::CountOverflow)?;
        for row in &self.anchors {
            bytes = bytes
                .checked_add(allocation(row)?)
                .ok_or(HnnError::CountOverflow)?;
        }
        if let Some((centers, radii)) = &self.columns {
            for stations in [centers, radii] {
                bytes = bytes
                    .checked_add(allocation(stations)?)
                    .ok_or(HnnError::CountOverflow)?;
                for station in stations {
                    bytes = bytes
                        .checked_add(allocation(station)?)
                        .ok_or(HnnError::CountOverflow)?;
                    for row in station {
                        bytes = bytes
                            .checked_add(allocation(row)?)
                            .ok_or(HnnError::CountOverflow)?;
                    }
                }
            }
        }
        bytes = bytes
            .checked_add(allocation(&self.windows)?)
            .ok_or(HnnError::CountOverflow)?;
        u64::try_from(bytes)
            .map_err(|_| HnnError::CountOverflow)?
            .checked_mul(8)
            .ok_or(HnnError::CountOverflow)
    }
    pub(super) fn decode(
        &self,
        packet: &PhysicalSectionPacket<'_>,
        values: &BTreeMap<usize, Rat>,
    ) -> Result<StationSectionSamples, HnnError> {
        let plan = packet.station_plan().ok_or(HnnError::Unadmitted {
            reason: "decoded station samples retain the contemporary native plan",
        })?;
        let row = |xs: &[Scalar]| {
            xs.iter()
                .map(|x| values.get(&x.id).cloned().ok_or(HnnError::CountOverflow))
                .collect::<Result<Vec<_>, _>>()
        };
        let columns = self
            .columns
            .as_ref()
            .map(|(centers, radii)| {
                let read = |xs: &[Vec<Vec<Scalar>>]| {
                    xs.iter()
                        .map(|station| {
                            station
                                .iter()
                                .map(|xs| row(xs))
                                .collect::<Result<Vec<_>, _>>()
                        })
                        .collect::<Result<Vec<_>, _>>()
                };
                Ok::<_, HnnError>(StationIncomingColumns {
                    centers: read(centers)?,
                    radii: read(radii)?,
                })
            })
            .transpose()?;
        let windows = self
            .windows
            .iter()
            .map(|x| {
                x.as_ref()
                    .map(|x| {
                        let values = row(x)?;
                        Ok::<_, HnnError>([values[0].clone(), values[1].clone(), values[2].clone()])
                    })
                    .transpose()
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(StationSectionSamples {
            station_ticks: plan.station_ticks().to_vec(),
            anchors: self
                .anchors
                .iter()
                .map(|xs| row(xs))
                .collect::<Result<Vec<_>, _>>()?,
            columns,
            window_energies: windows,
        })
    }
}
