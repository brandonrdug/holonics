//! A declared native passive family indexed by the existing Farey address.
//!
//! Refs #73, #62. The LOAD belongs to the pole: with C=cI, D=dI and port Y,
//! gamma=(d+1/Y)/(2c), Omega=2t/h, K=c(gamma^2+Omega^2)I. The native midpoint
//! map has multipliers (2+h(-gamma +/- iOmega))/(2-h(-gamma +/- iOmega)).
//! A source locates an address elsewhere; this constructor supplies no teacher,
//! candidate preference, unknown-dynamics inference or publication authority.

use super::{Floquet, ResonatorMaterial, ResonatorOperands};
use crate::hnn::HnnError;
use crate::hnn::constitution::Lattice;
use crate::hnn::wave::WavePort;
use crate::navigator::address::LockAddress;
use crate::ratio::gaussian::GaussianRat;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::{Rat, integer};
use num_traits::{One, Signed, Zero};

fn refuse(reason: &'static str) -> HnnError {
    HnnError::Unadmitted { reason }
}

fn scalar_identity(form: &ExactRatMatrix) -> Result<Rat, HnnError> {
    let c = form.get(0, 0)?.clone();
    if form != &ExactRatMatrix::identity(form.rows())?.scaled(&c) {
        return Err(refuse(
            "this Cayley family inherits scalar identity capacity and dissipation; general material is not silently replaced",
        ));
    }
    Ok(c)
}

/// One native family, declared before its prospective actual observations.
/// Its immutable capacitive/dissipative bases and actual port/clock are inherited.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CayleyModeFamily {
    pub(crate) ring: usize,
    pub(crate) width: usize,
    pub(crate) capacity: Rat,
    pub(crate) dissipation: Rat,
    pub(crate) admittance: Rat,
    pub(crate) hop: Rat,
}

/// An addressed physical hypothesis with the native multiplier identity checked.
/// Its material uses unit gains; a nonsquare stiffness is in the base form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CayleyModeMember {
    address: LockAddress,
    tangent: Rat,
    decay: Rat,
    angular_rate: Rat,
    multiplier: GaussianRat,
    material: ResonatorMaterial,
    operands: ResonatorOperands,
}

impl CayleyModeFamily {
    /// The declaration's immutable bases, not a rate chosen from an attained score.
    pub fn inherited(
        ring: usize,
        declaration: &ResonatorMaterial,
        admittance: Rat,
        hop: Rat,
    ) -> Result<Self, HnnError> {
        if !admittance.is_positive() || !hop.is_positive() {
            return Err(HnnError::NonpositiveDeclaration);
        }
        if declaration.base_pump().is_some() || declaration.base_saturation().is_some() {
            return Err(refuse(
                "the declared Cayley family is unpumped and quadratic",
            ));
        }
        let (c, _, d, _) = declaration.gain_bases();
        let capacity = scalar_identity(c)?;
        let dissipation = scalar_identity(d)?;
        if !capacity.is_positive() || dissipation.is_negative() {
            return Err(refuse(
                "the inherited scalar capacity is positive and dissipation nonnegative",
            ));
        }
        Ok(Self {
            ring,
            width: declaration.width(),
            capacity,
            dissipation,
            admittance,
            hop,
        })
    }

    pub fn root(&self) -> Result<CayleyModeMember, HnnError> {
        self.member(
            &LockAddress::from_ratio(&1.into(), &1.into())
                .map_err(|_| refuse("a positive Farey root"))?,
        )
    }

    /// Actual left/right mediants from the existing address's unimodular matrix.
    /// No period list, task grain or source-specific address is declared here.
    pub fn children(&self, address: &LockAddress) -> Result<[CayleyModeMember; 2], HnnError> {
        let m = address
            .matrix()
            .map_err(|_| refuse("a valid Farey address"))?;
        let [[a, b], [c, d]] = m.rows();
        let left = LockAddress::from_ratio(&(a + 2 * b), &(c + 2 * d))
            .map_err(|_| refuse("a positive left mediant"))?;
        let right = LockAddress::from_ratio(&(2 * a + b), &(2 * c + d))
            .map_err(|_| refuse("a positive right mediant"))?;
        Ok([self.member(&left)?, self.member(&right)?])
    }

    pub fn member(&self, address: &LockAddress) -> Result<CayleyModeMember, HnnError> {
        let tangent = address
            .to_ratio()
            .map_err(|_| refuse("a positive mode address"))?;
        let decay =
            (&self.dissipation + Rat::one() / &self.admittance) / (integer(2) * &self.capacity);
        let angular_rate = integer(2) * &tangent / &self.hop;
        let stiffness = &self.capacity * (&decay * &decay + &angular_rate * &angular_rate);
        let id = ExactRatMatrix::identity(self.width)?;
        let material = ResonatorMaterial::new(
            id.scaled(&self.capacity),
            id.scaled(&stiffness),
            id.scaled(&self.dissipation),
            None,
        )?;
        let operands =
            ResonatorOperands::at_cut(self.ring, &material, &self.admittance, &self.hop, None)?;
        let pole = GaussianRat::new(-&decay, angular_rate.clone());
        let two = GaussianRat::from_i64(2, 0);
        let multiplier = two
            .add(&pole.scale(&self.hop))
            .div(&two.sub(&pole.scale(&self.hop)))
            .map_err(|_| refuse("the stable native Cayley pole has a nonzero denominator"))?;
        if multiplier.norm_sq() >= Rat::one() {
            return Err(refuse(
                "the loaded passive pole is strictly inside its Cayley circle",
            ));
        }
        let member = CayleyModeMember {
            address: address.clone(),
            tangent,
            decay,
            angular_rate,
            multiplier,
            material,
            operands,
        };
        member.check_native_multiplier()?;
        Ok(member)
    }
}

impl CayleyModeMember {
    pub fn address(&self) -> &LockAddress {
        &self.address
    }
    pub fn tangent(&self) -> &Rat {
        &self.tangent
    }
    pub fn decay(&self) -> &Rat {
        &self.decay
    }
    pub fn angular_rate(&self) -> &Rat {
        &self.angular_rate
    }
    pub fn multiplier(&self) -> &GaussianRat {
        &self.multiplier
    }
    pub fn material(&self) -> &ResonatorMaterial {
        &self.material
    }
    pub fn operands(&self) -> &ResonatorOperands {
        &self.operands
    }

    /// This is the existing bounded matched-port realization, not exact z^n.
    pub fn port_on_lattice(
        &self,
        coordinate: usize,
        lattice: Lattice,
    ) -> Result<WavePort, HnnError> {
        WavePort::on_lattice(self.operands.clone(), coordinate, lattice)
    }

    /// Check T(1,lambda)=z(1,lambda) against the ACTUAL loaded native map on every
    /// coordinate, including zero cross-coordinate entries. No spectral float.
    fn check_native_multiplier(&self) -> Result<(), HnnError> {
        let native = Floquet::of(&self.operands)?;
        let t = native.monodromy();
        let n = self.material.width();
        let pole = GaussianRat::new(-&self.decay, self.angular_rate.clone());
        for coordinate in 0..n {
            let mut re = vec![Rat::zero(); 2 * n];
            let mut im = re.clone();
            re[coordinate] = Rat::one();
            re[n + coordinate] = pole.re.clone();
            im[n + coordinate] = pole.im.clone();
            let actual_re = t.apply(&re)?;
            let actual_im = t.apply(&im)?;
            for k in 0..2 * n {
                let expected = self
                    .multiplier
                    .mul(&GaussianRat::new(re[k].clone(), im[k].clone()));
                if expected.re != actual_re[k] || expected.im != actual_im[k] {
                    return Err(refuse(
                        "the addressed Cayley multiplier must equal the complete native loaded step",
                    ));
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ratio::rat;
    fn family() -> CayleyModeFamily {
        let id = ExactRatMatrix::identity(2).unwrap();
        let base = ResonatorMaterial::new(
            id.scaled(&integer(2)),
            id.clone(),
            id.scaled(&Rat::zero()),
            None,
        )
        .unwrap();
        CayleyModeFamily::inherited(0, &base, integer(2), Rat::one()).unwrap()
    }

    #[test]
    fn native_loaded_poles_include_the_port_loss_and_unit_base_gains() {
        let member = family().root().unwrap();
        assert_eq!(member.decay(), &rat(1, 8));
        assert_eq!(member.angular_rate(), &integer(2));
        assert_eq!(
            member.material().forms().1.get(0, 0).unwrap(),
            &rat(257, 32)
        );
        assert!(member.material().gains().iter().all(One::is_one));
        assert!(member.multiplier().norm_sq() < Rat::one());
        member.check_native_multiplier().unwrap();
    }

    #[test]
    fn zero_onset_energy_does_not_claim_zero_driven_backreaction() {
        let member = family().root().unwrap();
        let zero = vec![Rat::zero(); 2];
        let step = member
            .operands()
            .step(
                0,
                &[Rat::one(), Rat::zero()],
                [&zero, &zero],
                &super::super::ResonatorRemainders::default(),
                None,
            )
            .unwrap();
        assert_eq!(step.before, Rat::zero());
        assert_eq!(step.rate[0], rat(64, 545));
        assert_eq!(step.output[0], rat(481, 545));
        assert_ne!(step.output[0], step.drive[0]);
        assert!(step.closes());
    }

    #[test]
    fn mediant_children_reuse_the_existing_address_law() {
        let f = family();
        let root = f.root().unwrap();
        let [left, right] = f.children(root.address()).unwrap();
        assert_eq!(left.tangent(), &rat(1, 2));
        assert_eq!(right.tangent(), &integer(2));
        let [ll, lr] = f.children(left.address()).unwrap();
        assert_eq!(ll.tangent(), &rat(1, 3));
        assert_eq!(lr.tangent(), &rat(2, 3));
        for m in [left, right, ll, lr] {
            m.check_native_multiplier().unwrap();
        }
    }

    #[test]
    fn an_inherited_nonscalar_capacity_is_not_silently_replaced() {
        let c = ExactRatMatrix::shaped(
            2,
            2,
            vec![vec![integer(2), Rat::zero()], vec![Rat::zero(), integer(3)]],
        )
        .unwrap();
        let id = ExactRatMatrix::identity(2).unwrap();
        let base = ResonatorMaterial::new(c, id.clone(), id.scaled(&Rat::zero()), None).unwrap();
        assert!(CayleyModeFamily::inherited(0, &base, integer(2), Rat::one()).is_err());
    }
}
