//! Current in-flight operands, restored only under a fresh native issuer.
use super::*;
use crate::hnn::reference::section_binding::SectionSourceBinding;

fn id<H: Issued>(issuer: &Issuer, text: &str) -> Result<Option<H>, HnnError> {
    if text == "-" {
        return Ok(None);
    }
    let n = value(Some(&text), "a saved current handle")?;
    issuer.restored(n).map(Some)
}
fn write_binding(s: &mut String, b: &SectionSourceBinding, field: &Field) -> Result<(), HnnError> {
    line(s, "source-binding", [b.total, b.extent]);
    b.chart.write_passage(s, field)?;
    line(s, "binding-cut", b.cut.lift());
    line(s, "binding-opening", b.actual_opening.lift());
    line(s, "binding-at", b.actual_at.lift());
    Ok(())
}
fn read_binding<'a>(
    field: &Field,
    issuer: &Issuer,
    pending: PendingId,
    next: Next<'_, 'a>,
) -> Result<SectionSourceBinding, HnnError> {
    issuer.admit(&pending)?;
    let counts: Vec<usize> = counted(
        next("source binding")?,
        "source-binding",
        2,
        "source binding",
    )?;
    if counts[0] == 0 || counts[1] > counts[0] {
        return refused("the acknowledged source extent");
    }
    let chart = Encoded::read_passage(field, next)?;
    if !chart.is_empty() {
        return refused("a source binding retains its chart, not a source word");
    }
    let mut current = |key| -> Result<Current, HnnError> {
        Current::at(
            field,
            values(
                &keyed(next("source clock")?, key, "source clock")?,
                "source clock",
            )?,
        )
    };
    Ok(SectionSourceBinding {
        pending,
        chart,
        cut: current("binding-cut")?,
        actual_opening: current("binding-opening")?,
        actual_at: current("binding-at")?,
        total: counts[0],
        extent: counts[1],
    })
}

pub(super) fn write_slot(
    s: &mut String,
    slot: &PendingSlot,
    field: &Field,
) -> Result<(), HnnError> {
    slot.ratio.write_saved(s);
    write_opening(s, &slot.opening);
    write_recorded_passage(s, slot.recorded.as_ref());
    line(
        s,
        "slot-reception",
        [match slot.reception {
            Reception::Rest => "rest",
            Reception::Carry(Absorption::Nothing) => "carry",
            Reception::Carry(Absorption::Complete) => "absorbed",
        }],
    );
    line(
        s,
        "slot-origin",
        [
            slot.moment
                .map_or_else(|| "-".to_owned(), |h| h.number().to_string()),
            slot.founded
                .map_or_else(|| "-".to_owned(), |h| h.number().to_string()),
            u8::from(slot.committed).to_string(),
        ],
    );
    line(s, "emitted-rows", [slot.emitted.len()]);
    for row in &slot.emitted {
        line(s, "emitted", row);
    }
    line(
        s,
        "returned",
        [if slot.returned.is_some() {
            "some"
        } else {
            "none"
        }],
    );
    if let Some(r) = &slot.returned {
        line(s, "returned-cells", r.cells.iter().map(|c| c.class()));
        line(s, "returned-branch", [&r.phases.branch]);
        line(s, "returned-phases", &r.phases.phases);
        line(
            s,
            "returned-extent",
            [r.acknowledged
                .map_or_else(|| "-".to_owned(), |n| n.to_string())],
        );
    }
    line(
        s,
        "return-source",
        [if slot.return_source.is_some() {
            "some"
        } else {
            "none"
        }],
    );
    if let Some(b) = &slot.return_source {
        write_binding(s, b, field)?;
    }
    line(
        s,
        "emission",
        [if slot.emission.is_some() {
            "some"
        } else {
            "none"
        }],
    );
    if let Some(e) = &slot.emission {
        line(s, "emission-classes", &e.classes);
        line(s, "emission-extent", [e.extent]);
        line(
            s,
            "emission-incidence",
            (0..e.incidence.labels()).map(|l| e.incidence.class(l).expect("declared incidence")),
        );
        write_binding(s, &e.binding, field)?;
    }
    Ok(())
}

pub(super) fn read_slot<'a>(
    field: &Field,
    address: &ActiveAddress,
    issuer: &Issuer,
    pending: PendingId,
    next: Next<'_, 'a>,
    operands_for: &dyn Fn(usize) -> Result<crate::hnn::ring::ResonatorOperands, HnnError>,
) -> Result<PendingSlot, HnnError> {
    let ratio = PendingRatio::read_saved(field, address, next)?;
    let opening = read_word_opening(field, next)?;
    let recorded = read_recorded_passage(next, operands_for)?;
    let reception =
        match keyed(next("slot reception")?, "slot-reception", "slot reception")?.as_slice() {
            ["rest"] => Reception::Rest,
            ["carry"] => Reception::Carry(Absorption::Nothing),
            ["absorbed"] => Reception::Carry(Absorption::Complete),
            _ => return refused("the slot reception"),
        };
    let origin = keyed(next("slot origin")?, "slot-origin", "slot origin")?;
    let [moment, founded, committed] = origin.as_slice() else {
        return refused("the slot origin");
    };
    let committed = match *committed {
        "0" => false,
        "1" => true,
        _ => return refused("the committed action flag"),
    };
    let count: Vec<usize> = counted(next("emitted rows")?, "emitted-rows", 1, "emitted rows")?;
    let emitted = (0..count[0])
        .map(|_| {
            values(
                &keyed(next("emitted row")?, "emitted", "emitted row")?,
                "emitted row",
            )
        })
        .collect::<Result<Vec<Vec<Rat>>, HnnError>>()?;
    if emitted.len() != ratio.phases().aperture()
        || emitted.iter().any(|r| r.len() != 2 * field.alphabet())
    {
        return refused("the emitted rows against their native receiver");
    }
    let returned = match keyed(next("returned target")?, "returned", "returned target")?.as_slice()
    {
        ["none"] => None,
        ["some"] => {
            let classes = values(
                &keyed(next("returned cells")?, "returned-cells", "returned cells")?,
                "returned cells",
            )?;
            let cells = crate::hnn::encoding::saved_cells(classes, field.alphabet())?;
            let branch = counted::<BigInt>(
                next("returned branch")?,
                "returned-branch",
                1,
                "returned branch",
            )?[0]
                .clone();
            let phases = values(
                &keyed(
                    next("returned phases")?,
                    "returned-phases",
                    "returned phases",
                )?,
                "returned phases",
            )?;
            let extent = keyed(
                next("returned extent")?,
                "returned-extent",
                "returned extent",
            )?;
            let [extent] = extent.as_slice() else {
                return refused("returned extent");
            };
            let acknowledged = if *extent == "-" {
                None
            } else {
                Some(value(Some(extent), "returned extent")?)
            };
            if cells.len() != ratio.phases().aperture()
                || phases.len() != cells.len()
                || acknowledged.is_some_and(|n| n > cells.len())
            {
                return refused("the returned target shape and extent");
            }
            Some(ReturnedTarget {
                cells,
                phases: TargetPhases { branch, phases },
                acknowledged,
            })
        }
        _ => return refused("the returned target"),
    };
    let return_source =
        match keyed(next("return source")?, "return-source", "return source")?.as_slice() {
            ["none"] => None,
            ["some"] => Some(read_binding(field, issuer, pending, next)?),
            _ => return refused("the return source"),
        };
    let emission = match keyed(next("emission")?, "emission", "emission")?.as_slice() {
        ["none"] => None,
        ["some"] => {
            let classes: Vec<usize> = values(
                &keyed(
                    next("emission classes")?,
                    "emission-classes",
                    "emission classes",
                )?,
                "emission classes",
            )?;
            let extent = counted::<usize>(
                next("emission extent")?,
                "emission-extent",
                1,
                "emission extent",
            )?[0];
            let incidence = crate::hnn::encoding::BoundaryIncidence::declared(values(
                &keyed(
                    next("emission incidence")?,
                    "emission-incidence",
                    "emission incidence",
                )?,
                "emission incidence",
            )?)?;
            let binding = read_binding(field, issuer, pending, next)?;
            if extent > classes.len()
                || classes.len() != binding.total
                || extent != binding.extent
                || classes
                    .iter()
                    .any(|&c| c >= field.alphabet() || incidence.label(c).is_none())
            {
                return refused("the current action and its acknowledged extent");
            }
            Some(generation::JointEmissionState {
                classes,
                extent,
                incidence,
                binding,
            })
        }
        _ => return refused("the emission"),
    };
    Ok(PendingSlot {
        ratio,
        emitted,
        kept: None,
        opening,
        reception,
        moment: id(issuer, moment)?,
        recorded,
        committed,
        emission,
        founded: id(issuer, founded)?,
        returned,
        return_source,
    })
}
