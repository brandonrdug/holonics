//! Preserve a learned tower's function while adding capacity.
use holonics::hnn::tower::{TowerLearner, continuing::ContinuingTower};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let a: Vec<String> = std::env::args().skip(1).collect();
    if a.len() != 3 {
        return Err("athena_grow INPUT OUTPUT FACTOR".into());
    }
    let source = std::fs::read_to_string(&a[0])?;
    let factor: usize = a[2].parse()?;
    if std::path::Path::new(&a[1]).exists() {
        return Err("output already exists".into());
    }
    let output = if source.starts_with("athena-continuing-v1") {
        let mut body = ContinuingTower::from_text(&source)?;
        body.grow(factor, 20261028)?;
        eprintln!(
            "grown current: {:?}, material={}",
            body.learner.tower.declaration,
            body.learner.tower.theta.len()
        );
        body.to_text()
    } else {
        let learner = TowerLearner::from_text(&source)?.widened(factor, 20261028)?;
        eprintln!(
            "grown learner: {:?}, material={}",
            learner.tower.declaration,
            learner.tower.theta.len()
        );
        learner.to_text()
    };
    std::fs::write(&a[1], output)?;
    Ok(())
}
