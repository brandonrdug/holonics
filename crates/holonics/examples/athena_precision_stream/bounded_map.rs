//! Exterior adoption of the existing native bounded Map declaration.
//! Migration ends at the same saved cursor, before any new issued request.

use super::*;
use holonics::hnn::constitution::response::{
    ConstitutiveResponseReading, LocalConsolidationReading,
};
use holonics::hnn::reference::ReceivingReleaseDeclaration;

pub(super) fn may_adopt_binding(expected: &str, actual: Option<&str>, adopt: bool) -> bool {
    adopt
        && expected.starts_with("bounded-map ")
        && actual.is_none_or(|line| !line.starts_with("bounded-map "))
}

pub(super) fn migrate(
    reference: &Reference,
    resident: &mut Resident,
    ring: usize,
    checkpoint: &mut BoundaryCheckpoint,
    path: &str,
    binding: &str,
) -> Result<ReceivingReleaseDeclaration, Box<dyn std::error::Error>> {
    if resident
        .constitution()
        .receiving_map_release(ring)?
        .is_some()
    {
        return Err(
            "bounded Map adoption is once-only; use the already declared continuation".into(),
        );
    }
    // Native declaration refuses outstanding pending/staged requests. It changes
    // only the material representation at the original current, not source intake.
    let _profile = migration_profile::Span::begin("cli.migration", None);
    let native_profile = migration_profile::Span::begin("cli.native_declaration", None);
    let declaration = reference.declare_receiving_map_release(resident, ring)?;
    drop(native_profile);
    let capture_profile = migration_profile::Span::begin("cli.native_capture", None);
    checkpoint.state = NativeCheckpoint::Construction(
        reference.continuing_construction(resident, resident.field().sources()[0])?,
    );
    drop(capture_profile);
    // No cursor, output or source field is advanced. The caller emits its ACK
    // only after the existing synchronized atomic replacement returns success.
    let save_profile = migration_profile::Span::begin("cli.complete_format_sync", None);
    save_boundary(path, checkpoint, binding, false)?;
    drop(save_profile);
    Ok(declaration)
}

pub(super) fn report_state(
    resident: &Resident,
    ring: usize,
    unit: usize,
    boundary: &str,
) -> Result<(), HnnError> {
    let law = resident
        .constitution()
        .receiving_law(ring)
        .ok_or(HnnError::MissingReceivingMap { ring })?;
    let state = law.receiving_release().ok_or(HnnError::Unadmitted {
        reason: "bounded Map telemetry reads an already declared native current",
    })?;
    let widths = |entries: &[Rat]| {
        entries
            .iter()
            .map(|x| (x.numer().bits(), x.denom().bits()))
            .collect::<Vec<_>>()
    };
    println!(
        "bounded_map_state unit={unit} boundary={boundary} ring={ring} commit={} origin_clock={} clock={} map_B={} gram_B={} migration_bound={} release_budget={} founding_mesh={:?} current_map_mesh={:?} map_width_series={:?} map_carry_width_series={:?} gram_carry_width_series={:?} carrier_parts={:?}",
        resident.constitution().commit(),
        state.origin_clock(),
        state.clock(),
        state.map_bound(),
        state.gram_bound(),
        state.migration_bound(),
        state.release_budget(),
        state.founding_mesh(), state.mesh(),
        widths(law.map().entries()),
        widths(law.map_remainder().entries()),
        widths(law.gram_remainder().entries()),
        resident.constitution().carrier_bits_by_locus()
    );
    Ok(())
}

pub(super) fn report_pending(
    reference: &Reference,
    resident: &Resident,
    pending: PendingId,
    unit: usize,
) -> Result<(), HnnError> {
    let waves = reference
        .receiving_map_enclosures(resident, &pending)?
        .ok_or(HnnError::Unadmitted {
            reason: "bounded Map observations keep their actual native station enclosures",
        })?;
    for (station, wave) in waves.iter().enumerate() {
        let widths = wave
            .reference()
            .iter()
            .map(|x| &x.upper - &x.lower)
            .collect::<Vec<_>>();
        println!(
            "bounded_map_station unit={unit} branch=actual station={station} ring={} clock={} B={} feature_norm={} release_radius={} logit_width_series={widths:?}",
            wave.ring(),
            wave.release().clock(),
            wave.release().radius(),
            wave.feature_norm(),
            wave.release_radius()
        );
    }
    // This is one additional, explicitly counted read-only observation of the
    // actual branch's deciding prefix. It is not all hypothetical source faces.
    let read = reference.conditional_receiving_read(resident, pending, &[])?;
    let enclosure = read.enclosure.ok_or(HnnError::Unadmitted {
        reason: "the deciding prefix consumes its native reference enclosure",
    })?;
    println!(
        "bounded_map_prefix unit={unit} branch=actual prefix_len=0 extra_observer_reads=1 station={} leaders={:?} class_mass_series={:?} phase_series={:?} class_cell_series={:?} logit_interval_series={:?}",
        read.station,
        read.leaders,
        read.classes.iter().map(|c| &c.model).collect::<Vec<_>>(),
        enclosure.phases,
        enclosure.cells,
        enclosure.logits
    );
    Ok(())
}

pub(super) fn report_publication(
    resident: &Resident,
    ring: usize,
    unit: usize,
    reading: &ConstitutiveResponseReading,
    held: &mut std::collections::BTreeMap<String, usize>,
) -> Result<(), HnnError> {
    if let Some(LocalConsolidationReading::Held { reason, .. }) = &reading.consolidation {
        let count = held.entry(format!("{reason:?}")).or_default();
        *count = count.checked_add(1).ok_or(HnnError::CountOverflow)?;
    }
    println!(
        "bounded_map_release unit={unit} released_series={:?} carried_before_series={:?} carried_after_series={:?} map_refinements={:?} consolidation_held_counts={held:?}",
        reading.released, reading.carry_before, reading.carries, reading.map_refinements
    );
    report_state(resident, ring, unit, "published")
}

#[cfg(test)]
#[allow(
    clippy::disallowed_methods,
    clippy::disallowed_types,
    reason = "exterior checkpoint fixtures verify explicit adoption and synchronized same-cursor capture; filesystem data never enters a native prediction"
)]
mod tests {
    use super::*;

    #[test]
    fn bounded_binding_adoption_is_explicit_and_never_replaces_an_existing_mode() {
        assert!(!may_adopt_binding("bounded-map 1", Some("decoded "), false));
        assert!(may_adopt_binding("bounded-map 1", Some("decoded "), true));
        assert!(!may_adopt_binding(
            "bounded-map 1",
            Some("bounded-map 0"),
            true
        ));
        assert!(!may_adopt_binding("source changed", Some("decoded "), true));
    }

    #[test]
    fn migration_saves_the_same_actual_cursor_and_next_read_uses_its_native_bound() {
        let directory =
            std::env::temp_dir().join(format!("holonics-bounded-cli-{}", std::process::id()));
        std::fs::create_dir(&directory).unwrap();
        let path = directory.join("boundary");
        let path = path.to_str().unwrap();
        let field = declared_field::field(1 << 16);
        let reference = Reference::new(8, 1 << 40).with_material_continuation();
        let opening = Constitution::initial(&field, 1 << 40).unwrap();
        let mut resident = reference
            .mount_with(&field, &Current::at_rest(&field), opening)
            .unwrap();
        let entrance =
            DrivenEntrance::found(&field, 0, BoundaryIncidence::declared(vec![0, 1]).unwrap())
                .unwrap();
        let bytes = include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../docs/THE_MACHINE.md"
        ));
        let source = bytes[..2].to_vec();
        let moment = enter_with(
            &reference,
            &mut resident,
            None,
            &packet(&field, &entrance, &bits(&source)[..8]),
        )
        .unwrap();
        let phases = resident.admitted()[0].clone();
        let ring = phases.ring();
        let old_binding = source_binding(&[(source, 1, 1)]);
        let binding = format!("{old_binding}bounded-map {ring}\n");
        let mut checkpoint = BoundaryCheckpoint {
            stream: 0,
            section: 0,
            complete: 0,
            seed_bits: 8,
            pair_sections: 0,
            released: 0,
            held: 0,
            decoded: vec![],
            residue: vec![],
            fragments: vec![],
            state: NativeCheckpoint::Construction(
                reference.continuing_construction(&resident, 0).unwrap(),
            ),
        };
        save_boundary(path, &checkpoint, &old_binding, false).unwrap();
        assert!(load_boundary(path, &binding, false, false, false, false).is_err());
        let before = load_boundary(path, &binding, false, false, false, true).unwrap();
        assert_eq!(
            (
                before.stream,
                before.section,
                before.complete,
                before.seed_bits
            ),
            (0, 0, 0, 8)
        );
        let current = resident.current().clone();
        let source = resident.moment(&moment).unwrap().clone();
        let declaration = migrate(
            &reference,
            &mut resident,
            ring,
            &mut checkpoint,
            path,
            &binding,
        )
        .unwrap();
        assert_eq!(declaration.commit, declaration.before_commit + 1);
        assert_eq!(resident.current(), &current);
        assert_eq!(resident.moment(&moment), Some(&source));
        let saved = load_boundary(path, &binding, false, false, false, false).unwrap();
        assert_eq!(
            (saved.stream, saved.section, saved.complete, saved.seed_bits),
            (0, 0, 0, 8)
        );
        assert_eq!((saved.pair_sections, saved.released, saved.held), (0, 0, 0));
        assert!(saved.decoded.is_empty() && saved.residue.is_empty() && saved.fragments.is_empty());
        let mut cold = saved
            .state
            .mount(
                &reference,
                &field,
                Constitution::initial(&field, 1 << 40).unwrap(),
            )
            .unwrap();
        assert_eq!(
            reference.continuing_construction(&cold, 0).unwrap(),
            reference.continuing_construction(&resident, 0).unwrap()
        );
        let text = std::fs::read(path).unwrap();
        assert!(
            migrate(
                &reference,
                &mut resident,
                ring,
                &mut checkpoint,
                path,
                &binding
            )
            .is_err()
        );
        assert_eq!(std::fs::read(path).unwrap(), text);
        let cold_moment = cold.moments().next().unwrap();
        let pending = reference
            .refine(&mut cold, &cold_moment, &phases)
            .unwrap()
            .0;
        assert!(
            reference
                .conditional_receiving_read(&cold, pending, &[])
                .unwrap()
                .enclosure
                .is_some()
        );
        std::fs::remove_file(path).unwrap();
        std::fs::remove_dir(directory).unwrap();
    }
}
