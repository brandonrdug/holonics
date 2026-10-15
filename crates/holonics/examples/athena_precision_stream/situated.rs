//! Exterior evaluation records. Never loaded as native retained state or teachers.
//! Append before reveal; recovery appends a newly issued event and keeps old seals.

#[allow(
    clippy::disallowed_methods, clippy::disallowed_types,
    reason = "exterior immutable evaluation records are flushed before the actual target enters the native lifecycle"
)]
pub fn record(path: Option<&str>, event: &str) -> Result<(), Box<dyn std::error::Error>> {
    use std::io::Write;
    if let Some(path) = path {
        let created = !std::path::Path::new(path).exists();
        let mut file = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)?;
        writeln!(file, "{event}")?;
        file.sync_all()?;
        if created {
            let parent = std::path::Path::new(path)
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or_else(|| std::path::Path::new("."));
            std::fs::File::open(parent)?.sync_all()?;
        }
    }
    println!("{event}");
    std::io::stdout().flush()?;
    Ok(())
}
