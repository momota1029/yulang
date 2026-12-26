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
fn an_improvised_take_can_be_replayed_with_its_printed_seed() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    fs::write(
        dir.join("solo.yu"),
        include_str!("../../../examples/yumark_movie/solo.yu"),
    )
    .unwrap();
    let first = wav(dir).arg("solo.yu").output().unwrap();
    assert!(first.status.success(), "{first:?}");
    let text = std::str::from_utf8(&first.stdout).unwrap().trim();
    let seed = text.strip_prefix("seed = ").unwrap();
    assert!((1..=2147483646).contains(&seed.parse::<i32>().unwrap()));
    let again = wav(dir)
        .args(["solo.yu", "-o", "again.wav", "--", seed])
        .output()
        .unwrap();
    assert!(again.status.success(), "{again:?}");
    assert_eq!(first.stdout, again.stdout);
    let original = samples(&dir.join("solo.wav"), 5 * 48_000);
    assert!(original.iter().any(|f| f[0] != 0));
    assert!(original == samples(&dir.join("again.wav"), original.len()));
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
fn labels_validate_in_a_movie_without_changing_the_recording() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let source = r#"use std::mark::movie::*
use std::mark::performance::*
use std::mark::score::*
use std::mark::drawing::*
my sweep = ramp 2 (-90) 90
my swell = curve 2: \t -> 16.0+180.0*t*(1.0-t)
my bells = mark "ベル": keys: read_score(". 0,7 - 3")
my beat = track(division=3,"kick",read_drums "X..x..")
my duo = mark "サビ": parallel [bells,beat]
my band = pan sweep: gain swell: tempo (ramp 2 80 140) duo
my tune = sequence [band,band]
write_movie(bpm=120,hosts=false,manuscript::get())

...

\stage(ink 10 25 40)

"#;
    let plain = source
        .replace("mark \"サビ\": ", "")
        .replace("mark \"ベル\": ", "");
    let linked = format!(
        r#"{source}\on("サビ"):
    \pop(size=30)[A|B]

\orb("サビ",sweep,swell)

\conduct(tune)

\hits("ベル"):
    \burst(90)

    \pulse(102)
"#
    );
    let record = |body: &str| {
        fs::write(dir.join("song.yu"), body).unwrap();
        wav(dir).arg("song.yu").output().unwrap()
    };
    let output = record(&format!("{plain}\\conduct(tune)\n"));
    assert!(output.status.success(), "{output:?}");
    let path = dir.join("song.wav");
    let baseline = fs::read(&path).unwrap();
    let output = record(&linked);
    assert!(output.status.success(), "{output:?}");
    assert!(fs::read(&path).unwrap() == baseline);
    let output = record(&linked.replace("hits(\"ベル\")", "hits(\"typo\")"));
    assert!(!output.status.success());
    let err = String::from_utf8_lossy(&output.stderr);
    assert!(err.contains("typo") && err.contains("ベル"), "{err}");
    assert!(fs::read(&path).unwrap() == baseline);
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

#[test]
fn a_performance_is_a_value_and_the_song_checks_its_own_music() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    fs::write(
        dir.join("band.yu"),
        include_str!("../../../examples/yumark_movie/band.yu"),
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_yulang"))
        .current_dir(dir)
        .args(["test", "band.yu"])
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"test result: 3 passed; 0 failed\n");
    assert!(!dir.join("band.wav").exists());
}

#[test]
fn nested_ensembles_rescale_grids_and_restart_a_held_timbre_change() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    fs::write(
        dir.join("bars.yu"),
        r#"use std::mark::movie::*
use std::mark::score::*
use std::mark::performance::*
my a = envelope 0.0 0.0: decay 0.0: harmonics [0.3]
my b = envelope 0.0 0.0: decay 0.0: harmonics [0.0,0.3]
my held = read_score(root=69,"0 - - -")
my lead = track(division=2,pan=-100,morph 2 a b,held)
my beat = track(division=3,pan=100,a,read_score(". . 0"))
my bar = parallel [lead,beat]
my song = sequence [bar,bar]
write_audio 120
conduct song
"#,
    )
    .unwrap();
    let output = wav(dir).arg("bars.yu").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let track = samples(&dir.join("bars.wav"), 96_000);
    assert_eq!(&track[..46_000], &track[48_000..94_000]);
    assert!(track[..16_000].iter().all(|frame| frame[1] == 0));
    assert!(track[16_000..24_000].iter().any(|frame| frame[1] != 0));
    assert!(
        track[24_000..]
            .iter()
            .take(24_000)
            .all(|frame| frame[1] == 0)
    );
    // 100 ms of A4 before the midpoint and its octave near the end.
    let rises = |start: usize| {
        track[start..start + 4800]
            .windows(2)
            .filter(|s| s[0][0] <= 0 && s[1][0] > 0)
            .count()
    };
    assert_eq!(rises(0), 44);
    assert_eq!(rises(42_000), 88);
}

#[test]
fn repeated_sections_restart_the_stereo_swell_and_the_tempo_ramp() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    fs::write(
        dir.join("swell.yu"),
        r#"use std::mark::movie::*
use std::mark::score::*
use std::mark::performance::*
use std::mark::compose::rest
my tone = envelope 0.0 0.0: decay 0.0: harmonics [0.5]
my swell = curve 2: \t -> 280.0*t*(1.0-t)
my held = track(division=1,tone,read_score(root=69,"0 -"))
my moving = pan (ramp 2 (-100) 100): gain swell held
my band = tempo (ramp 2 60 120): parallel [moving,keys: rest 4]
write_audio 150
conduct: sequence [keys: rest 1,band,band]
"#,
    )
    .unwrap();
    let output = wav(dir).arg("swell.yu").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let at = |pass: f64, beat: f64| {
        ((0.2 + pass * 2.0 * 2.0_f64.ln() + 2.0 * (beat / 2.0).ln_1p()) * 48000.0).round() as usize
    };
    let track = samples(&dir.join("swell.wav"), at(2.0, 0.0));
    assert!(track[..at(0.0, 0.0)].iter().all(|x| *x == [0, 0]));
    for pass in [0.0, 1.0] {
        let peak = |beat, side| {
            let i = at(pass, beat);
            track[i - 200..i + 200]
                .iter()
                .map(|f| i32::from(f[side]).abs())
                .max()
                .unwrap()
        };
        assert!(peak(0.25, 0) > 4 * peak(0.25, 1));
        assert!(peak(1.75, 1) > 4 * peak(1.75, 0));
        assert!((peak(1.0, 0) - peak(1.0, 1)).abs() < 200);
        assert!(peak(1.0, 0) > peak(0.25, 0));
    }
}

#[test]
fn echoes_restart_the_curve_and_the_room_only_adds_sound() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    fs::write(
        dir.join("room.yu"),
        r#"use std::mark::movie::*
use std::mark::score::*
use std::mark::performance::*
my tone = envelope 0.0 0.0: decay 0.0: harmonics [0.5]
my dry = track(division=4,pan=-100,tone,read_score(root=69,"0 . . ."))
my calls = echo 2 2: gain (ramp 1 80 20) dry
write_audio 120
conduct: sequence [calls,reverb 35 calls]
"#,
    )
    .unwrap();
    let output = wav(dir).arg("room.yu").output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let track = samples(&dir.join("room.wav"), 96_000);
    let (dry, wet) = track.split_at(48_000);
    assert!(dry.iter().all(|f| f[1] == 0));
    assert!(dry[..6000].iter().any(|f| f[0] > 5000));
    for (delay, level) in [(12_000, 0.6), (24_000, 0.36)] {
        for (a, b) in dry[..12_000].iter().zip(&dry[delay..]) {
            assert!((f64::from(a[0]) * level - f64::from(b[0])).abs() < 2.0);
        }
    }
    assert_eq!(dry[..1423], wet[..1423]);
    assert!(dry[30_000..].iter().all(|f| *f == [0, 0]));
    assert!(wet[30_000..].iter().any(|f| f[1] != 0));
}

#[test]
fn reject_conflicting_clocks_and_out_of_range_controls() {
    let dir = tempfile::tempdir().unwrap();
    let dir = dir.path();
    let prelude = r#"use std::mark::movie::*
use std::mark::score::*
use std::mark::performance::*
my base = keys: read_score("0 - - -")
my fast = tempo (ramp 2 80 140) base
write_audio 120
"#;
    for (bad, expected) in [
        ("parallel [fast, fast]", "parallel needs one clock"),
        ("echo 0 3 base", "echo needs a positive gap"),
        ("echo 2 (-1) base", "echo needs a nonnegative copy count"),
        ("reverb 101 base", "reverb needs a send in 0..100"),
        (
            r"gain (curve 2: \t -> 920.0*t*(1.0-t)) base",
            "gain needs values in 0..200",
        ),
    ] {
        fs::write(dir.join("bad.yu"), format!("{prelude}conduct: {bad}\n")).unwrap();
        let out = wav(dir).arg("bad.yu").output().unwrap();
        assert!(!out.status.success());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(expected),
            "{out:?}"
        );
        assert!(!dir.join("bad.wav").exists());
    }
}
