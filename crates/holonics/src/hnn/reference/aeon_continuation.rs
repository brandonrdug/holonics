//! The complete constitution is sufficient for a continuing learning future.
//! This is the identity retention at an actual aeon boundary, with the existing
//! source/current/carry/ledger transaction. It grants no compression or new
//! physical opening, and changes no comparison or deposition authority.

use super::Reference;

impl Reference {
    /// Keep the whole contemporary material across actual aeon closes.
    ///
    /// An admitted future may hear or teach a locus that the current receiving
    /// family does not read. This opt-in retains that locus and its exact bits,
    /// rather than using the ordinary structural erasure for a broader future.
    /// The common close still requires actual carry-out, admitted receivers and
    /// all original physical/ledger guards. Original staged deposits retain
    /// their own provenance; no new comparison or teacher is manufactured.
    ///
    /// A numerical boundary fold remains a separate opt-in with its own strict
    /// domain and decoder checks. This method does not make contacts, recording,
    /// World or an active differential admissible for that fold.
    pub fn with_material_continuation(mut self) -> Self {
        self.material_continuation = true;
        self
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
    use crate::hnn::reference::*;

    fn input(field: &Field, classes: &[usize]) -> Encoded {
        DrivenEntrance::found(
            field,
            field.sources()[0],
            BoundaryIncidence::declared((0..field.alphabet()).collect()).unwrap(),
        )
        .unwrap()
        .admit(field, &[classes.to_vec()])
        .unwrap()
        .remove(0)
    }

    #[test]
    fn actual_material_continuation_keeps_the_evolved_constitution_and_native_future() {
        let field = crate::hnn::tests::learning::chain();
        let reference = Reference::new(8, u64::MAX).with_material_continuation();
        let theta = Constitution::initial(&field, 1 << 32).unwrap();
        let mut resident = reference
            .mount_with(&field, &Current::at_rest(&field), theta)
            .unwrap();
        let seed = input(&field, &[0]);
        let (moment, first) = reference.ingest(&mut resident, None, &seed).unwrap();
        assert!(!first.forward.carry_out);
        let phases = resident.admitted()[0].clone();
        let (pending, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
        let target = input(&field, &[1, 2]);
        let (staged, _) = reference.compare(&mut resident, pending, &target).unwrap();
        reference.deposit(&mut resident, staged).unwrap();
        assert!(resident.constitution.commit() > 0);
        let before_refusal = format!("{resident:?}");
        assert!(matches!(
            reference.close_aeon(&mut resident, &[phases.clone()]),
            Err(HnnError::NotAtCarryOut)
        ));
        assert_eq!(format!("{resident:?}"), before_refusal);
        let arrival = input(&field, &vec![0; 64]);
        let (_, received) = reference
            .ingest(&mut resident, Some(&moment), &arrival)
            .unwrap();
        assert!(received.forward.carry_out);
        let material = resident.constitution.clone();
        let carry = resident.carried.clone();
        let source = resident.moments.clone();
        let current = resident.current.clone();
        let address = resident.address.clone();
        let closed = reference.close_aeon(&mut resident, &[phases]).unwrap();
        let Component::Present(boundary) = &closed.forward else {
            panic!("the actual close returns its boundary");
        };
        assert!(boundary.collapse.released.is_empty());
        assert_eq!(resident.constitution, material);
        assert_eq!(resident.carried, carry);
        assert_eq!(resident.moments, source);
        assert_eq!(resident.current, current);
        assert_eq!(resident.address, address);
        assert!(!resident.has_boundary_memory());
        assert!(
            resident
                .constitution
                .landmarks(field.receivers()[0].ring)
                .unwrap()
                .passed()
                > 0
        );
        // The original next source event still uses the native source owner.
        let next = input(&field, &[3]);
        let (_, accepted) = reference
            .ingest(&mut resident, Some(&moment), &next)
            .unwrap();
        assert_eq!(accepted.forward.cells, 1);
    }
}
