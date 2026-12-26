#![cfg(all(feature = "syntax", not(target_family = "wasm")))]
//! Instrumental output must work with the standalone syntax CLI.
use std::{fs, path::Path, process::Command};

fn wav(dir: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_yulang"));
    cmd.current_dir(dir)
        .arg("wav")
        .env("PATH", "")
        .env("YUMARK_MOVIE_HOME", dir.join("missing"))
        .env("YUMARK_MOVIE_PYTHON", dir.join("missing"))
        .env("YUMARK_FONTS", dir.join("missing"));
    cmd
}

fn samples(file: &Path, len: usize) -> Vec<[i16; 2]> {
    let data = fs::read(file).unwrap();
    assert_eq!(&data[..4], b"RIFF");
    assert_eq!(&data[4..8], &((len * 4 + 36) as u32).to_le_bytes());
    assert_eq!(&data[8..24], b"WAVEfmt \x10\0\0\0\x01\0\x02\0");
    assert_eq!(&data[24..28], &48_000_u32.to_le_bytes());
    assert_eq!(&data[28..32], &192_000_u32.to_le_bytes());
    assert_eq!(&data[32..40], b"\x04\0\x10\0data");
    assert_eq!(&data[40..44], &((len * 4) as u32).to_le_bytes());
    assert_eq!(data.len(), 44 + len * 4);
    data[44..]
        .chunks_exact(4)
        .map(|s| {
            [
                i16::from_le_bytes([s[0], s[1]]),
                i16::from_le_bytes([s[2], s[3]]),
            ]
        })
        .collect()
}

#[test]
fn standalone_audio_needs_no_external_program_and_passes_console_output_once() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    fs::write(
        dir.join("solo.yu"),
        r#"use std::mark::movie::*
use std::mark::score::*
use std::io::console::print
my voice = envelope 0.0 0.0: harmonics [1.0]
say "begin"
write_audio 120
print "take 1 "
perform(sound=voice,pan=-100,division=16,read_score(root=69,". 0 - ."))
say "end"
"#,
    )
    .unwrap();
    let output = wav(dir).arg("solo.yu").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"begin\ntake 1 end\n");
    let track = samples(&dir.join("solo.wav"), 6000);
    assert!(
        track[..1500]
            .iter()
            .chain(&track[4500..])
            .all(|frame| *frame == [0, 0])
    );
    assert!(track.iter().all(|frame| frame[1] == 0));
    let crossings = track
        .windows(2)
        .filter(|pair| pair[0][0] <= 0 && pair[1][0] > 0)
        .count();
    assert_eq!(crossings, 28); // A4 for 3000/48000 seconds, including the initial rise.
}

#[test]
fn a_movie_score_can_be_rendered_without_pdf_or_fonts() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    fs::write(
        dir.join("roll.yu"),
        include_str!("../../../examples/yumark_movie/score_view.yu"),
    )
    .unwrap();
    let output = wav(dir)
        .args(["roll.yu", "-o", "trio.wav"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty());
    let track = samples(&dir.join("trio.wav"), 5 * 48_000);
    assert!(track[..48_000].iter().any(|s| s[0] != 0));
    assert!(track[4 * 48_000..].iter().any(|s| s[1] != 0));
    assert_eq!(track.last(), Some(&[0, 0]));
    assert!(!dir.join("roll.pdf").exists());
    assert!(!dir.join("roll.movie").exists());
}

#[test]
fn a_failed_score_preserves_an_existing_recording() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let path = dir.join("music.wav");
    fs::write(&path, b"old take").unwrap();
    fs::write(
        dir.join("bad.yu"),
        r#"use std::mark::movie::*
write_audio 120
play(sound = "unknown","0")
"#,
    )
    .unwrap();
    let output = wav(dir)
        .args(["-o", "music.wav", "bad.yu"])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("unknown"),
        "{output:?}"
    );
    assert_eq!(fs::read(&path).unwrap(), b"old take");
}
