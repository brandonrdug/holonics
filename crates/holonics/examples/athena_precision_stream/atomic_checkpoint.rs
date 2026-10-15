//! Exterior replacement of one complete current, cursor and output.
//! The native payload remains opaque here; no update history is retained.

#[allow(clippy::disallowed_types, reason = "filesystem handles belong only to this exterior complete-current sink")]
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::Path;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CaptureStep {
    Write,
    FileSync,
    Rename,
    DirectorySync,
}

pub(super) fn replace(path: &Path, bytes: &[u8]) -> io::Result<()> {
    replace_checked(path, bytes, |_| Ok(()))
}

#[allow(
    clippy::disallowed_methods, clippy::disallowed_types,
    reason = "exterior whole-current atomic persistence and exact retry"
)]
fn replace_checked(
    path: &Path,
    bytes: &[u8],
    mut step: impl FnMut(CaptureStep) -> io::Result<()>,
) -> io::Result<()> {
    let temporary = path.with_file_name(format!(
        "{}.new",
        path.file_name()
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "checkpoint file name"))?
            .to_string_lossy()
    ));
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let mut file = match OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&temporary)
    {
        Ok(mut file) => {
            // This invocation created the candidate. A refused/partial write
            // removes only that unfinished candidate; a complete candidate is
            // retained after sync/rename refusal for the SAME bytes on retry.
            if let Err(error) = step(CaptureStep::Write).and_then(|()| file.write_all(bytes)) {
                fs::remove_file(&temporary)?;
                return Err(error);
            }
            file
        }
        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
            if fs::read(&temporary)? != bytes {
                return Err(io::Error::new(
                    io::ErrorKind::AlreadyExists,
                    "a different unacknowledged complete current exists",
                ));
            }
            OpenOptions::new().write(true).open(&temporary)?
        }
        Err(error) => return Err(error),
    };
    step(CaptureStep::FileSync)?;
    file.flush()?;
    file.sync_all()?;
    drop(file);
    step(CaptureStep::Rename)?;
    fs::rename(&temporary, path)?;
    step(CaptureStep::DirectorySync)?;
    File::open(parent)?.sync_all()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static NEXT: AtomicUsize = AtomicUsize::new(0);

    #[allow(
        clippy::disallowed_methods,
        reason = "isolated exterior filesystem controls"
    )]
    fn directory() -> std::path::PathBuf {
        let path = std::env::temp_dir().join(format!(
            "holonics-complete-current-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        path
    }

    #[test]
    #[allow(
        clippy::disallowed_methods,
        reason = "isolated exterior filesystem control"
    )]
    fn complete_replacement_keeps_one_file_and_removes_the_candidate() {
        let root = directory();
        let path = root.join("current");
        fs::write(&path, b"old current and cursor").unwrap();
        replace(&path, b"new current, cursor and output").unwrap();
        assert_eq!(fs::read(&path).unwrap(), b"new current, cursor and output");
        assert!(!root.join("current.new").exists());
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    #[allow(
        clippy::disallowed_methods,
        reason = "isolated exterior filesystem refusal control"
    )]
    fn refused_rename_preserves_the_complete_candidate() {
        let root = directory();
        let path = root.join("current");
        fs::create_dir(&path).unwrap();
        fs::write(path.join("retained"), b"existing destination").unwrap();
        assert!(replace(&path, b"complete candidate current").is_err());
        assert_eq!(
            fs::read(root.join("current.new")).unwrap(),
            b"complete candidate current"
        );
        assert_eq!(
            fs::read(path.join("retained")).unwrap(),
            b"existing destination"
        );
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    #[allow(
        clippy::disallowed_methods,
        reason = "isolated exterior filesystem refusal control"
    )]
    fn an_interrupted_candidate_is_not_overwritten() {
        let root = directory();
        let path = root.join("current");
        fs::write(&path, b"old current").unwrap();
        fs::write(root.join("current.new"), b"unacknowledged candidate").unwrap();
        assert_eq!(
            replace(&path, b"another future").unwrap_err().kind(),
            io::ErrorKind::AlreadyExists
        );
        assert_eq!(fs::read(&path).unwrap(), b"old current");
        assert_eq!(
            fs::read(root.join("current.new")).unwrap(),
            b"unacknowledged candidate"
        );
        fs::remove_dir_all(root).unwrap();
    }
    #[test]
    #[allow(
        clippy::disallowed_methods,
        reason = "isolated exterior capture failure injection"
    )]
    fn every_capture_failure_retries_the_same_complete_image() {
        for failed_step in [
            CaptureStep::Write,
            CaptureStep::FileSync,
            CaptureStep::Rename,
            CaptureStep::DirectorySync,
        ] {
            let root = directory();
            let path = root.join("current");
            fs::write(&path, b"old current").unwrap();
            let bytes = b"same native material, cursor, output and uncertainty";
            let error = replace_checked(&path, bytes, |step| {
                if step == failed_step {
                    Err(io::Error::new(
                        io::ErrorKind::Interrupted,
                        "injected capture refusal",
                    ))
                } else {
                    Ok(())
                }
            });
            assert!(error.is_err());
            if failed_step != CaptureStep::DirectorySync {
                assert_eq!(fs::read(&path).unwrap(), b"old current");
            }
            replace(&path, bytes).unwrap();
            assert_eq!(fs::read(&path).unwrap(), bytes);
            assert!(!root.join("current.new").exists());
            fs::remove_dir_all(root).unwrap();
        }
    }
}
