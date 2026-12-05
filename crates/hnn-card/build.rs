//! Compile the level's kernels (`kernels/level.cu`) to PTX with `nvcc`, for the device present at build time (`compute_75` when
//! none answers). The image is rebuilt when the kernel source or this script changes; without `nvcc` the build still succeeds
//! with an empty image, and the commands refuse the card and say so.
#![allow(clippy::disallowed_methods, clippy::disallowed_types, reason = "the build script is the exterior boundary: it runs nvcc and writes the image")]

use std::env;
use std::path::PathBuf;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=kernels/level.cu");
    println!("cargo:rerun-if-changed=build.rs");
    let out = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR")).join("level.ptx");
    let arch = Command::new("nvidia-smi")
        .args(["--query-gpu=compute_cap", "--format=csv,noheader"])
        .output()
        .ok()
        .and_then(|o| String::from_utf8(o.stdout).ok())
        .and_then(|t| t.lines().next().map(|l| l.trim().replace('.', "")))
        .filter(|d| !d.is_empty() && d.chars().all(|c| c.is_ascii_digit()))
        .unwrap_or_else(|| "75".into());
    let nvcc = ["/opt/cuda/bin/nvcc", "/usr/local/cuda/bin/nvcc", "nvcc"]
        .into_iter()
        .find(|p| Command::new(p).arg("--version").output().is_ok_and(|o| o.status.success()));
    let built = nvcc.is_some_and(|nvcc| {
        Command::new(nvcc)
            .args(["--ptx", "-O3", "--std=c++17", &format!("-arch=compute_{arch}"), "-o"])
            .arg(&out)
            .arg("kernels/level.cu")
            .status()
            .is_ok_and(|s| s.success())
    });
    if !built {
        println!("cargo:warning=the level's kernels were not compiled (no nvcc, or it failed); the card is refused");
        std::fs::write(&out, b"").expect("write the empty image");
    }
}
