//! The installed receiving map follows its attained carry, at its own decoder.
//! This numerical candidate confers no comparison or publication authority.
//! Re-expression changes W (and thus its actual read), while W+r stays exact.

use super::*;

/// Prospectively admit the ordinary receiving point's CURRENT decoder before its first
/// actual nonzero local Map stroke. Nothing is resplit here: W, r, H, chart, phase and prior
/// remain exact. Historical gamma releases are not reconstructed. The next actual update
/// uses the existing exact Map carry owner, then owes the same metric/budget publication.
pub(in crate::hnn::constitution) fn start_native_map(
    law: &mut NormalLaw,
    stroke: &BudgetedCarry,
    rule: &ChartRule,
) -> Result<bool, HnnError> {
    if law.map_codec.is_some() {
        return Ok(false);
    }
    // This is the same unpaired Anchor receiving domain as the existing Map codec.
    // Other linear loci and carriers retain their explicitly different laws.
    if law.carrier != crate::hnn::receiving::ReceivingCarrier::Anchor
        || law.phase.is_none() || law.located.is_none() || law.symmetry.is_some()
    {
        return Ok(false);
    }
    if stroke.lattice() != rule.lattice()
        || stroke.staged.keys().any(|(carrier, _)| *carrier == Carrier::Map)
    {
        return refuse("native Map precision is admitted before its same-lattice Map stroke");
    }
    let codec = MapCodec {
        mesh: stroke.lattice(),
        grain: u64::try_from(rule.grain()).map_err(|_| HnnError::CountOverflow)?,
        rows: law.map.rows(), columns: law.map.columns(),
    };
    if !codec.admits(law) {
        return refuse("native Map precision preserves the complete current map and signed cell");
    }
    law.map_codec = Some(codec);
    Ok(true)
}

pub(in crate::hnn::constitution) struct AdaptiveMap {
    pub law: NormalLaw,
    pub stroke: BudgetedCarry,
    pub from: Lattice,
    pub to: Lattice,
    pub levels: u32,
    pub largest: Rat,
    pub landed: Vec<(usize, Rat)>,
    pub entries_split: usize,
    /// Logical helper payload and widest entry arithmetic, not whole-Resident RSS.
    pub workspace_bits: u64,
}

/// The first, least-level re-expression AFTER the complete native prox/phase/prior.
/// For the live exact Map stroke, Q' u' = Q u + (W'-W). All other carriers,
/// the Gram/chart lattice and the existing deposit clock stay unchanged.
pub(in crate::hnn::constitution) fn adaptive_map(
    law: &NormalLaw,
    stroke: &BudgetedCarry,
) -> Result<Option<AdaptiveMap>, HnnError> {
    adaptive_map_at(law, stroke, 0)
}

// Only an internally derived original-metric bound supplies extra levels.
// No public caller can select a map mesh or issue this numerical candidate.
pub(in crate::hnn::constitution) fn adaptive_map_at(
    law: &NormalLaw,
    stroke: &BudgetedCarry,
    metric_levels: u32,
) -> Result<Option<AdaptiveMap>, HnnError> {
    let Some(codec) = law.map_codec else {
        return Ok(None);
    };
    if !codec.admits(law) {
        return refuse(
            "adaptive Map precision starts from its actual admitted codec and signed carry",
        );
    }
    let extent = law.map.entries().len();
    if stroke
        .staged
        .iter()
        .any(|((carrier, i), (e, _))| *carrier == Carrier::Map && (*i >= extent || (law.receiving_release.is_none() && !e.is_zero())))
    {
        return refuse("adaptive Map precision transports an exact same-mode live Map stroke");
    }
    let largest = law
        .map_carry
        .0
        .values()
        .map(Signed::abs)
        .max()
        .unwrap_or_else(Rat::zero);
    if largest.is_zero() {
        return Ok(None);
    }
    if law.receiving_release.is_some() {
        let fine = codec.mesh.finer(stroke.precision()).ok_or(HnnError::CountOverflow)?;
        // Released sub-fine dust is not a nomination to chase a smaller mesh.
        // This bounds the retained coordinate denominator by the ACTUAL mesh+k,
        // not the future mesh exponent or all future retained bits.
        if largest <= fine.unit() / integer(2) { return Ok(None); }
    }
    let levels = codec
        .mesh
        .levels_to_land(&largest)
        .ok_or(HnnError::CountOverflow)?
        .max(metric_levels);
    let to = codec.mesh.finer(levels).ok_or(HnnError::CountOverflow)?;
    // The first exponent comes from a CURRENT remainder; extra levels come
    // only from the SAME original-rate metric's strict rounding margin,
    // never from a public caller integer. The consuming owner checks the full
    // proposed payload against B_Theta and keeps the coarse endpoint on refusal.
    let (image, wide) = encode(law, ReceivingPrecisionCell::Fixed(to), codec.mesh)?;
    let mut next = law.clone();
    next.map = image.decode_map()?;
    next.map_carry = Carry(
        image
            .carry
            .iter()
            .enumerate()
            .filter(|(_, r)| !r.is_zero())
            .map(|(i, r)| (i, r.clone()))
            .collect(),
    );
    next.map_codec = Some(MapCodec { mesh: to, ..codec });
    admit_restored_map_codec(&next)?;
    let mut next_stroke = stroke.clone();
    let mut landed = Vec::new();
    let mut workspace_bits = image.stored_bits()?;
    add(&mut workspace_bits, wide)?;
    add(&mut workspace_bits, next.carrier_bits().total())?;
    for i in 0..extent {
        let took = &next.map.entries()[i] - &law.map.entries()[i];
        if &next.map.entries()[i] + next.map_carry.at(i)
            != &law.map.entries()[i] + law.map_carry.at(i)
        {
            return refuse(
                "adaptive Map precision retains every complete map-plus-carry coordinate",
            );
        }
        let old_q = stroke
            .staged
            .get(&(Carrier::Map, i))
            .map_or_else(BigInt::zero, |(_, q)| q.clone());
        let scaled_took = &took * Rat::from_integer(to.scale());
        if !scaled_took.is_integer() {
            return refuse("adaptive Map precision lands in its own exact decoder mesh");
        }
        let q = (&old_q << levels as usize) + scaled_took.to_integer();
        if Rat::new(q.clone(), to.scale()) != Rat::new(old_q, codec.mesh.scale()) + &took {
            return refuse("adaptive Map precision keeps the live applied-coordinate accounting");
        }
        if !took.is_zero() || stroke.staged.contains_key(&(Carrier::Map, i)) {
            next_stroke
                .staged
                .insert((Carrier::Map, i), (
                    stroke.staged.get(&(Carrier::Map,i))
                        .map_or_else(Rat::zero, |(e,_)| e.clone()), q));
        }
        if !took.is_zero() {
            landed.push((i, took));
        }
    }
    if landed.is_empty() {
        return refuse(
            "the least strict half-cell refinement lands its nonzero attained Map carry",
        );
    }
    next_stroke.moved = true;
    for ((_, i), (e, q)) in &next_stroke.staged {
        add(&mut workspace_bits, natural(*i))?;
        add(&mut workspace_bits, bits(e))?;
        add(
            &mut workspace_bits,
            q.bits().checked_add(1).ok_or(HnnError::CountOverflow)?,
        )?;
    }
    Ok(Some(AdaptiveMap {
        law: next,
        stroke: next_stroke,
        from: codec.mesh,
        to,
        levels,
        largest,
        landed,
        entries_split: extent,
        workspace_bits,
    }))
}

/// S is the COMPLETE post-native total minus the original raw producer map.
/// With |error_ij| <= u'/2, Q_rounded <= Q_total + u' A + u'^2 B/4.
/// Since every installed dyadic u' <= 1, u' (A+B/4) is a sufficient bound.
/// Derive a finite mesh only from a STRICT current material-metric margin.
/// This is not a target/score search or a certificate of descent.
pub(in crate::hnn::constitution) fn excursion_levels(
    native: &NormalLaw,
    original: &ExactRatMatrix,
    metric: &[Vec<Rat>],
    excursion: &Rat,
) -> Result<Option<(u32, Rat, usize, u64)>, HnnError> {
    let Some(codec) = native.map_codec else {
        return Ok(None);
    };
    let (m, n) = (native.map.rows(), native.map.columns());
    if n == 0
        || (original.rows(), original.columns()) != (m, n)
        || metric.len() != n
        || metric.iter().any(|row| row.len() != n)
        || !excursion.is_positive()
    {
        return refuse("adaptive Map excursion uses the complete original raw map and rate metric");
    }
    let s = (0..m * n)
        .map(|i| &native.map.entries()[i] + native.map_carry.at(i) - &original.entries()[i])
        .collect::<Vec<_>>();
    let mut q = Rat::zero();
    let mut a = Rat::zero();
    let mut workspace = 0u64;
    for row in s.chunks_exact(n) {
        for j in 0..n {
            let mut sh = Rat::zero();
            for i in 0..n {
                let product = &row[i] * &metric[i][j];
                add(&mut workspace, bits(&product))?;
                sh += product;
                add(&mut workspace, bits(&sh))?;
            }
            a += sh.abs();
            let product = &row[j] * sh;
            add(&mut workspace, bits(&product))?;
            q += product;
            add(&mut workspace, bits(&q))?;
        }
    }
    if q.is_negative() {
        return refuse("adaptive Map total keeps its original positive rate metric");
    }
    if q >= *excursion {
        return Ok(None);
    }
    let b = integer(i64::try_from(m).map_err(|_| HnnError::CountOverflow)?)
        * metric.iter().flatten().map(Signed::abs).sum::<Rat>();
    let factor = &a + &b / integer(4);
    if !factor.is_positive() {
        return refuse("adaptive Map rate metric has a positive rounding bound");
    }
    let margin = excursion - &q;
    let levels = codec
        .mesh
        .levels_to_land(&(&margin / (integer(2) * &factor)))
        .ok_or(HnnError::CountOverflow)?;
    let unit = codec
        .mesh
        .finer(levels)
        .ok_or(HnnError::CountOverflow)?
        .unit();
    if &unit * &a + &unit * &unit * &b / integer(4) > margin {
        return refuse(
            "the derived receiving cell satisfies its exact original-metric error bound",
        );
    }
    for x in s.iter().chain([&a, &b, &factor, &margin, &unit]) {
        add(&mut workspace, bits(x))?;
    }
    let products = m
        .checked_mul(n)
        .and_then(|p| p.checked_mul(n + 1))
        .and_then(|p| p.checked_add(4))
        .ok_or(HnnError::CountOverflow)?;
    Ok(Some((levels, q, products, workspace)))
}

#[cfg(test)]
mod tests;
