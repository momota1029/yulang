#!/usr/bin/env bash
# Check the arithmetic in isolation, outside the Cargo workspace.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/src"
program=crates/yu-core/src/effect/nominal/syntax/script/cps/program
cp -r "$program/series.rs" "$program/series" "$work/src/"
cat >"$work/Cargo.toml" <<'TOML'
[package]
name = "localcheck"
version = "0.1.0"
edition = "2024"
[dependencies]
smallvec = "=1.16.6"
num-bigint = "=0.4.8"
num-integer = "=0.1.47"
num-traits = "=0.2.19"
TOML
cat >"$work/src/lib.rs" <<'RS'
#![allow(dead_code)]
#[derive(Debug, Copy, Clone)]
enum Arithmetic { Add, Sub, Mul, Div }
mod series;
RS
cat >>"$work/src/series/power/minimal/tests.rs" <<'RS'

#[test]
fn bounded_extra_cases() {
    let mut z = 145251u64;
    let mut value = || {
        z = z
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((z >> 32) % 7) as i64 - 3
    };
    let mut ok = 0;
    for k in 0..5000 {
        let mut m = matrix(&[&[1, 0, 0, 0, -1], &[], &[], &[]]);
        for i in 1..=3 {
            for j in 0..=4 {
                if k % 2 == 0 || j == 0 || j == 4 || i == j {
                    m[i][j] = value();
                }
            }
        }
        let start = [282, value(), value(), value()];
        let n = 257 + k % 26;
        if let Some(r) = Reduction::find(&m, &start) {
            assert_eq!(r.evaluate(n).unwrap(), iterate(&m, &start, n));
            ok += 1;
        }
    }
    println!("{ok}/5000 reductions");
    assert!(ok > 4000);
}
RS
cd "$work"
CARGO_TARGET_DIR="$work/target" cargo test --lib -j1 --release -- --nocapture --test-threads=1
