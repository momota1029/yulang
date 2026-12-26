use super::*;
use base64::{Engine, engine::general_purpose::STANDARD};
use hound::{SampleFormat, WavSpec, WavWriter};
use std::io::Cursor;

fn wav(channels: u16, samples: &[i16]) -> Vec<u8> {
    let spec = WavSpec {
        channels,
        sample_rate: 8000,
        bits_per_sample: 16,
        sample_format: SampleFormat::Int,
    };
    let mut data = Cursor::new(Vec::new());
    let mut writer = WavWriter::new(&mut data, spec).unwrap();
    for &sample in samples {
        writer.write_sample(sample).unwrap();
    }
    writer.finalize().unwrap();
    data.into_inner()
}

#[test]
fn tone_has_a_finite_lifetime_and_advances_across_buffers() {
    let (tx, rx) = async_channel::bounded(1);
    tx.try_send(Voice::tone("500 100 25 -100").unwrap())
        .unwrap();
    let mut voices = Vec::new();
    let mut audio = [f32::NAN; 2000];
    for chunk in audio.chunks_mut(128) {
        mix(chunk, 2, 8000, &rx, &mut voices);
    }
    assert_eq!(audio[0], 0.);
    assert!((0.22..0.25).contains(&audio[40])); // 1.25 periods
    assert!(audio.iter().skip(1).step_by(2).all(|&v| v == 0.));
    assert!(audio[1600..].iter().all(|&v| v == 0.));
    assert!(voices.is_empty());
}

#[test]
fn clips_preserve_stereo_and_interpolate_mono_at_the_output_rate() {
    let stereo = STANDARD.encode(wav(2, &[16384, -16384, -8192, 8192]));
    let mut voice = Voice::wav(&format!("50 50 {stereo}\n")).unwrap();
    assert_eq!(voice.next(8000), Some([0.125, -0.25]));
    assert_eq!(voice.next(8000), Some([-0.0625, 0.125]));
    assert_eq!(voice.next(8000), None);
    let mono = STANDARD.encode(wav(1, &[-16384, 16384]));
    let mut voice = Voice::wav(&format!("100 0 {mono}")).unwrap();
    for value in [-0.5, 0., 0.5, 0.5] {
        assert_eq!(voice.next(16000), Some([value; 2]));
    }
    assert_eq!(voice.next(16000), None);
}

#[test]
fn simultaneous_sounds_are_bounded_and_overflow_does_not_play_late() {
    let (tx, rx) = async_channel::bounded(VOICES);
    let mut voices = Vec::with_capacity(VOICES);
    let clip = STANDARD.encode(wav(1, &[16384, -16384]));
    let sample = || Voice::wav(&format!("100 0 {clip}")).unwrap();
    for _ in 0..VOICES {
        tx.try_send(sample()).unwrap();
    }
    let mut buffer = [0i16; 1];
    mix(&mut buffer, 1, 8000, &rx, &mut voices);
    assert_eq!(buffer, [i16::MAX]);
    tx.try_send(sample()).unwrap();
    let mut tail = [0i16; 2];
    mix(&mut tail, 1, 8000, &rx, &mut voices);
    assert_eq!(tail, [i16::MIN, 0]);
    assert!(voices.is_empty() && rx.is_empty());
}

#[test]
fn invalid_audio_fails_before_opening_a_device() {
    for args in [
        "NaN 10 25 0",
        "441 0 25 0",
        "120 10001 5 0",
        "440 50 200 0",
        "440 20 10 -101",
        "440 20 10 0 x",
    ] {
        assert!(Voice::tone(args).is_err(), "{args}");
    }
    for args in ["50 0 !!!", "100 0 YWJj", "100 0 ", "0 0"] {
        assert!(Voice::wav(args).is_err(), "{args}");
    }
    let mut truncated = wav(1, &[1024]);
    truncated.pop();
    assert!(Voice::wav(&format!("100 0 {}", STANDARD.encode(truncated))).is_err());
}

#[test]
fn a_full_chord_ending_on_a_buffer_boundary_frees_all_slots() {
    let (tx, rx) = async_channel::bounded(VOICES);
    let mut voices = Vec::with_capacity(VOICES);
    let clip = STANDARD.encode(wav(1, &[8192; 8]));
    for i in 0..VOICES {
        let voice = if i % 2 == 0 {
            Voice::tone("440 1 25 0").unwrap()
        } else {
            Voice::wav(&format!("100 0 {clip}")).unwrap()
        };
        tx.try_send(voice).unwrap();
    }
    mix(&mut [0.0f32; 8], 1, 8000, &rx, &mut voices);
    for _ in 0..VOICES {
        tx.try_send(Voice::wav(&format!("12.5 0 {clip}")).unwrap())
            .unwrap();
    }
    let mut next = [0.0f32; 8];
    mix(&mut next, 1, 8000, &rx, &mut voices);
    assert_eq!(next, [0.5; 8]);
}

#[test]
fn closing_during_device_startup_silences_queued_sounds() {
    let (tx, rx) = async_channel::bounded(1);
    tx.try_send(Voice::tone("500 100 25 0").unwrap()).unwrap();
    drop(tx);
    let mut buffer = [0u16; 64];
    mix(&mut buffer, 2, 8000, &rx, &mut Vec::new());
    assert_eq!(buffer, [32768; 64]);
}
