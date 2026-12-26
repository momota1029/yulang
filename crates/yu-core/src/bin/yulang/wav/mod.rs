//! Native instrumental output. Only the evaluated score crosses this boundary.
#[cfg(feature = "playback")]
mod device;
#[cfg(feature = "playback")]
pub(super) mod play;
mod reverb;
mod synth;
mod timeline;

use std::{
    io::{self, BufWriter, Write},
    path::Path,
};
use synth::RATE;

pub(super) const HELP: &str = "usage: yulang wav FILE [-o PATH.wav] [-- ARG...]
Render write_audio or an instrumental write_movie to stereo 48 kHz PCM16.
The default output is FILE with its extension replaced by .wav.";

pub(super) fn arguments(
    args: &mut impl Iterator<Item = String>,
) -> Result<(String, String), String> {
    let mut source = None;
    let mut output = None;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--" => break,
            "-o" if output.is_none() => output = Some(args.next().ok_or(HELP)?),
            s if s.is_empty() || s.starts_with('-') || source.is_some() => return Err(HELP.into()),
            _ => source = Some(arg),
        }
    }
    let file = source.ok_or(HELP)?;
    let source = Path::new(&file);
    let path = output.unwrap_or_else(|| source.with_extension("wav").display().to_string());
    let destination = Path::new(&path);
    if !destination
        .extension()
        .is_some_and(|s| s.eq_ignore_ascii_case("wav"))
    {
        return Err("wav: output must have a .wav extension".into());
    }
    if source == destination
        || destination
            .canonicalize()
            .is_ok_and(|p| source.canonicalize().is_ok_and(|s| s == p))
    {
        return Err("wav: source and destination must be different files".into());
    }
    Ok((file, path))
}

// Host::write delivers one out::write per call. Keep that boundary, since a
// preceding console print need not end with a newline.
pub(super) struct Capture<'a> {
    pub console: &'a mut dyn Write,
    pub commands: &'a mut Vec<Vec<u8>>,
}

impl Write for Capture<'_> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if let Some(command) = buf.strip_prefix(b"yumark.movie/1 ") {
            self.commands.push(command.to_vec());
        } else {
            self.console.write_all(buf)?;
        }
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        self.console.flush()
    }
}

fn buffer(length: usize) -> Result<Vec<[f32; 2]>, String> {
    let mut track = Vec::new();
    track
        .try_reserve_exact(length)
        .map_err(|e| format!("cannot allocate mix: {e}"))?;
    track.resize(length, [0.0; 2]);
    Ok(track)
}

fn mix(commands: &[Vec<u8>]) -> Result<Vec<[f32; 2]>, String> {
    let score = timeline::read(commands)?;
    let mut track = buffer(score.length)?;
    let mut send = score.reverb.then(|| buffer(score.length)).transpose()?;
    for (sound, notes) in score.parts {
        for note in notes {
            sound.mix(&mut track, send.as_deref_mut(), &note);
        }
    }
    if let Some(send) = send {
        reverb::add(&mut track, &send);
    }
    let fade = track.len().min((RATE * 22 / 1000) as usize);
    for (i, frame) in track.iter_mut().rev().take(fade).enumerate() {
        let level = i as f64 / (fade - 1).max(1) as f64;
        for sample in frame {
            *sample = (f64::from(*sample) * level) as f32;
        }
    }
    let peak = track.iter().flatten().fold(0.01_f32, |p, x| p.max(x.abs()));
    let gain = 1.12_f32.min(0.9 / peak);
    for sample in track.iter_mut().flatten() {
        *sample *= gain;
    }
    Ok(track)
}

// Don't touch an existing recording until evaluation, validation and encoding
// have all succeeded. The temporary file lives on the destination volume.
pub(super) fn publish(path: &Path, commands: &[Vec<u8>]) -> Result<(), String> {
    let track = mix(commands)?;
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let error = |e: io::Error| format!("{}: {e}", path.display());
    let mut file = tempfile::NamedTempFile::new_in(parent).map_err(error)?;
    encode(BufWriter::new(&mut file), &track).map_err(error)?;
    file.persist(path).map_err(|e| error(e.error))?;
    Ok(())
}

fn encode(mut out: impl Write, track: &[[f32; 2]]) -> io::Result<()> {
    // The score length has already been bounded before allocating the mix.
    let bytes = track.len() as u32 * 4;
    out.write_all(b"RIFF")?;
    out.write_all(&(36 + bytes).to_le_bytes())?;
    out.write_all(b"WAVEfmt \x10\0\0\0\x01\0\x02\0")?;
    out.write_all(&RATE.to_le_bytes())?;
    out.write_all(&(RATE * 4).to_le_bytes())?;
    out.write_all(b"\x04\0\x10\0data")?;
    out.write_all(&bytes.to_le_bytes())?;

    for sample in track.iter().flatten() {
        out.write_all(&((*sample * 32767.0) as i16).to_le_bytes())?;
    }
    out.flush()
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{Value, json};

    #[test]
    fn a_shared_reverb_tail_crosses_sections_without_extending_the_file() {
        let render = |sound: Value| {
            let commands = [
                json!(["audio", 600]),
                json!([
                    "score",
                    ["perform", sound, 4, 10, -100, false],
                    4,
                    [[0, 1, false, [[0, 440]]]]
                ]),
                json!(["hold", 1, ""]),
                json!(["score", ["perform", "pure", 1, 50, 0, false], 1, []]),
            ]
            .map(|item| serde_json::to_vec(&item).unwrap());
            mix(&commands).unwrap()
        };
        let tone = json!(["harmonics", [0.25], 0, 0, 0, 1]);
        let dry = render(tone.clone());
        assert_eq!(dry, render(json!(["reverb", 0, tone])));
        let wet = render(json!(["reverb", 100, tone]));
        let half = render(json!(["reverb", 50, tone]));
        assert_eq!(wet.len(), 9600);
        assert_eq!(dry[..1423], wet[..1423]);
        assert!(dry[1200..].iter().flatten().all(|&x| x == 0.0));
        assert!(wet[4800..].iter().any(|x| x[0] != 0.0 && x[1] != 0.0));
        for (frame, quiet) in wet[1200..].iter().zip(&half[1200..]) {
            assert_eq!(frame.map(|x| x * 0.5), *quiet);
        }
    }

    #[test]
    fn full_send_includes_pan_automation_drums_and_crossed_reflections() {
        let commands = [
            json!(["audio", 120]),
            json!([
                "score",
                [
                    "perform",
                    ["reverb", 100, "keys"],
                    4,
                    50,
                    ["curve", 0, 1, [-100, 100]],
                    false
                ],
                4,
                [[0, 1, false, [[0, 440]]]]
            ]),
            json!([
                "score",
                ["perform", ["reverb", 100, "hat"], 4, 40, -30, false],
                4,
                [[1, 2, true, []]]
            ]),
        ]
        .map(|item| serde_json::to_vec(&item).unwrap());
        let score = timeline::read(&commands).unwrap();
        assert!(score.reverb);
        let mut dry = buffer(score.length).unwrap();
        let mut send = buffer(score.length).unwrap();
        for (sound, notes) in score.parts {
            for note in notes {
                sound.mix(&mut dry, Some(&mut send), &note);
            }
        }
        assert!(dry[3408..].iter().any(|f| f[1] != 0.0));
        assert_eq!(send, dry);
    }
}
