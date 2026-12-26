//! Read the versioned instructions from std::mark::movie. Timing is in beats
//! until the final conversion to absolute sample positions.
use super::synth::{Note, RATE, Sound};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational as Beat;
use num_traits::{ToPrimitive, Zero};
use serde::Deserialize;
use serde_json::Value;

pub(super) struct Score {
    pub length: usize,
    pub parts: Vec<(Sound, Vec<Note>)>,
}

pub(super) fn read(commands: &[Vec<u8>]) -> Result<Score, String> {
    let mut session = None;
    for data in commands {
        let item: Vec<Value> =
            serde_json::from_slice(data).map_err(|e| format!("invalid score instruction: {e}"))?;
        let Some((name, args)) = item.split_first() else {
            return Err("empty score instruction".into());
        };
        let name = name.as_str().ok_or("expected a score instruction")?;
        match &mut session {
            None => session = Some(Session::new(name, args)?),
            Some(session) => session
                .apply(name, args)
                .map_err(|e| format!("{name}: {e}"))?,
        }
    }
    session
        .ok_or("expected write_audio or an instrumental write_movie")?
        .finish()
}

struct Session {
    bpm: u32,
    movie: bool,
    cursor: Beat,
    longest: Beat,
    perform: bool,
    sync: bool,
    subdivided: bool,
    in_scene: bool,
    timed: bool,
    parts: Vec<(Sound, Vec<Note>)>,
}

impl Session {
    fn new(name: &str, args: &[Value]) -> Result<Self, String> {
        let bpm = match (name, args) {
            ("audio", [bpm]) => bpm,
            ("movie", [bpm, Value::Bool(_)]) => bpm,
            _ => return Err("start with write_audio or write_movie".into()),
        };
        let bpm = bpm
            .as_u64()
            .filter(|n| (1..=600).contains(n))
            .ok_or("expected bpm in 1..600")? as u32;
        Ok(Self {
            bpm,
            movie: name == "movie",
            cursor: Beat::zero(),
            longest: Beat::zero(),
            perform: false,
            sync: false,
            subdivided: false,
            in_scene: name == "audio",
            timed: false,
            parts: Vec::new(),
        })
    }

    fn apply(&mut self, name: &str, args: &[Value]) -> Result<(), String> {
        match (name, args) {
            ("scene" | "stage", []) if self.movie => {
                if self.in_scene {
                    self.close()?;
                }
                self.in_scene = true;
                self.timed = false;
            }
            ("score", [source, count, events]) if self.in_scene => {
                self.part(source, count, events)?;
            }
            ("hold", [count, Value::String(_)]) if self.in_scene => {
                let beats = count
                    .as_u64()
                    .filter(|n| *n > 0)
                    .ok_or("expected a positive beat count")?;
                self.advance(Beat::from_integer(beats.into()))?;
            }
            ("rhythm", [division, Value::String(text)]) if self.movie && self.in_scene => {
                if self.sync {
                    return Err("use only one hit source: sync or rhythm".into());
                }
                let division = self.division(division)?;
                let mut cells: u64 = 0;
                for c in text.chars() {
                    match c {
                        'x' | 'X' | '.' => cells += 1,
                        '|' => (),
                        c if c.is_whitespace() => (),
                        _ => return Err("expected x, X or . cells".into()),
                    }
                }
                if cells == 0 {
                    return Err("empty pattern".into());
                }
                self.subdivided = true;
                self.advance(Beat::new(cells.into(), division.into()))?;
            }
            ("speak" | "chant" | "clip" | "music" | "sfx" | "hit_sound" | "listen", _) => {
                return Err("external audio and speech require yulang movie".into());
            }
            (
                "guide" | "cover" | "chapter" | "portrait" | "duo" | "fade" | "wipe" | "zoom"
                | "spot" | "trace" | "pulse" | "shake" | "ripple" | "burst" | "hop" | "pop",
                _,
            ) if self.movie => (),
            ("audio" | "movie", _) => {
                return Err("use one write_audio or write_movie per file".into());
            }
            _ if !self.in_scene => return Err("expected a scene before the first cue".into()),
            _ => return Err("unsupported or malformed score instruction".into()),
        }
        Ok(())
    }

    fn advance(&mut self, beats: Beat) -> Result<(), String> {
        if self.longest > beats {
            return Err("part longer than cue".into());
        }
        self.cursor += beats;
        self.timed = true;
        self.perform = false;
        self.sync = false;
        self.longest = Beat::zero();
        Ok(())
    }

    fn close(&mut self) -> Result<(), String> {
        if !self.longest.is_zero() {
            if self.movie && !self.perform {
                return Err("add hold after play or drum in a movie scene".into());
            }
            self.subdivided |= !self.longest.is_integer();
            self.advance(self.longest.clone())?;
        }
        if !self.timed {
            return Err("expected a performance or a timed cue".into());
        }
        Ok(())
    }

    fn finish(mut self) -> Result<Score, String> {
        if self.parts.is_empty() {
            return Err("no score: add perform, play or drum".into());
        }
        self.close()?;
        let length = if self.movie {
            // Match the 30 fps edit clock, including half-frame ties.
            position(&self.cursor, 30, self.bpm, self.subdivided)?
                .checked_mul((RATE / 30) as usize)
                .ok_or(TOO_LONG)?
        } else {
            position(&self.cursor, RATE, self.bpm, false)?
        };
        if length > MAX_SAMPLES {
            return Err(TOO_LONG.into());
        }
        Ok(Score {
            length,
            parts: self.parts,
        })
    }

    fn division(&self, value: &Value) -> Result<u32, String> {
        let rate = if self.movie { 30 } else { RATE };
        value
            .as_u64()
            .filter(|n| (1..=u64::from(rate * 60 / self.bpm)).contains(n))
            .map(|n| n as u32)
            .ok_or_else(|| {
                format!(
                    "division must be in 1..{} at {} bpm",
                    rate * 60 / self.bpm,
                    self.bpm
                )
            })
    }

    fn part(&mut self, source: &Value, count: &Value, events: &Value) -> Result<(), String> {
        let fields = source.as_array().ok_or("invalid score source")?;
        let kind = fields
            .first()
            .and_then(Value::as_str)
            .ok_or("missing instrument")?;
        let (sound, division, gain, pan, sync, entrance) = match (kind, fields.as_slice()) {
            ("perform", [_, sound, d, g, p, sync])
            | ("play", [_, sound, _, _, _, d, g, p, sync, _])
            | ("drum", [_, sound, d, g, p, sync, _]) => (sound, d, g, p, sync, None),
            ("perform", [_, sound, d, g, p, sync, offset]) => (sound, d, g, p, sync, Some(offset)),
            _ => return Err("invalid score source".into()),
        };
        let sound = instrument(sound, self.bpm)?;
        let pitched = sound.validate()?;
        if (kind == "play" && !pitched) || (kind == "drum" && pitched) {
            return Err(format!("wrong instrument for {kind}"));
        }
        let division = self.division(division)?;
        let gain = gain
            .as_i64()
            .filter(|n| (0..=200).contains(n))
            .ok_or("gain must be in 0..200")? as i32;
        let pan = pan
            .as_i64()
            .filter(|n| (-100..=100).contains(n))
            .ok_or("pan must be in -100..100")? as i32;
        self.sync |= sync.as_bool().ok_or("expected boolean sync")?;
        let count = count.as_u64().filter(|n| *n > 0).ok_or("empty score")?;
        let offset = match entrance {
            None => 0,
            Some(cell) if matches!(sound, Sound::Morph { .. }) => cell
                .as_u64()
                .filter(|&cell| cell < count)
                .ok_or("morph origin must be a cell within the part")?,
            _ => return Err("only a morph accepts an origin".into()),
        };
        let beats = |cell: u64| Beat::new(cell.into(), division.into());
        let sample = |cell| position(&(&self.cursor + beats(cell)), RATE, self.bpm, false);
        let origin = sample(offset)?;
        let mut notes = Vec::new();
        for event in events.as_array().ok_or("invalid score events")? {
            let Event(start, end, accent, chord) =
                Event::deserialize(event).map_err(|e| format!("invalid score event: {e}"))?;
            if start < offset || start >= end || end > count || pitched == chord.is_empty() {
                return Err("invalid note bounds or instrument for score event".into());
            }
            let start = sample(start)?;
            let end = sample(end)?;
            let note = |hz| Note {
                origin,
                start,
                end,
                hz,
                accent,
                gain,
                pan,
            };
            if pitched {
                for (_, hz) in chord {
                    if !(16.0..=16000.0).contains(&hz) {
                        return Err("note outside 16..16000 Hz".into());
                    }
                    notes.push(note(Some(hz)));
                }
            } else {
                notes.push(note(None));
            }
        }
        self.parts.push((sound, notes));
        self.perform |= kind == "perform";
        if beats(count) > self.longest {
            self.longest = beats(count);
        }
        Ok(())
    }
}

#[derive(Deserialize)]
struct Event(u64, u64, bool, Vec<(i64, f64)>);

fn instrument(value: &Value, bpm: u32) -> Result<Sound, String> {
    if let Some(name) = value.as_str() {
        return Ok(Sound::Named(name.to_owned()));
    }
    if let Some([tag, beats, from, to]) = value.as_array().map(Vec::as_slice)
        && tag == "morph"
    {
        let beats = beats
            .as_u64()
            .filter(|&n| n > 0)
            .ok_or("morph needs a positive integer beat count")?;
        return Ok(Sound::Morph {
            frames: beats as f64 * f64::from(60 * RATE) / f64::from(bpm),
            from: Box::new(harmonics(from)?),
            to: Box::new(harmonics(to)?),
        });
    }
    harmonics(value)
}

fn harmonics(value: &Value) -> Result<Sound, String> {
    #[derive(Deserialize)]
    struct Recipe(String, Vec<f64>, f64, f64, f64, u32);
    let Recipe(kind, partials, attack, release, decay, voices) =
        Recipe::deserialize(value).map_err(|e| format!("invalid timbre: {e}"))?;
    if kind != "harmonics" {
        return Err(format!("unknown timbre: {kind}"));
    }
    Ok(Sound::Harmonics {
        partials,
        attack,
        release,
        decay,
        voices,
    })
}

// Bound the in-memory stereo mix before allocating even for a forged stream.
const MAX_SAMPLES: usize = 512 * 1024 * 1024 / size_of::<[f32; 2]>();
const TOO_LONG: &str = "score too long for the 512 MiB stereo mix";

fn position(beat: &Beat, rate: u32, bpm: u32, half_up: bool) -> Result<usize, String> {
    let numerator = beat.numer() * (60 * rate);
    let denominator = beat.denom() * bpm;
    let (n, remainder) = numerator.div_rem(&denominator);
    let twice = remainder * 2u32;
    let up = twice > denominator || (twice == denominator && (half_up || n.is_odd()));
    (n + BigInt::from(up))
        .to_usize()
        .filter(|&n| n <= MAX_SAMPLES)
        .ok_or_else(|| TOO_LONG.into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn score(items: &[Value]) -> Result<Score, String> {
        let commands: Vec<_> = items
            .iter()
            .map(|v| serde_json::to_vec(v).unwrap())
            .collect();
        read(&commands)
    }

    fn part(division: u32, count: u64) -> Value {
        json!([
            "score",
            ["perform", "pure", division, 50, 0, false],
            count,
            [[0, 1, false, [[5, 432.1]]]]
        ])
    }

    #[test]
    fn one_absolute_sample_clock_for_chords_rests_and_fractional_cuts() {
        let score = score(&[
            json!(["audio", 137]),
            part(12, 1),
            part(7, 5),
            json!(["hold", 1, ""]),
            part(7, 2),
        ])
        .unwrap();
        assert_eq!(score.parts[0].1[0].hz, Some(432.1));
        assert_eq!(score.parts[0].1[0].start, 0);
        assert_eq!(score.parts[1].1[0].start, 0);
        assert_eq!(
            score.parts[2].1[0].start,
            (2_880_000.0_f64 / 137.0).round() as usize
        );
        assert_eq!(
            score.parts[2].1[0].end,
            (2_880_000.0_f64 * 8.0 / (7.0 * 137.0)).round() as usize
        );
        assert_eq!(
            score.length,
            (2_880_000.0_f64 * 9.0 / (7.0 * 137.0)).round() as usize
        );
    }

    #[test]
    fn movie_rounds_only_the_end_to_frames_and_keeps_the_longest_part() {
        let track = score(&[
            json!(["movie", 120, false]),
            json!(["scene"]),
            part(4, 1),
            part(6, 5),
            json!(["stage"]),
            part(2, 1),
        ])
        .unwrap();
        assert_eq!(track.parts[2].1[0].start, 20_000);
        assert_eq!(track.length, 32_000);
        let tie = score(&[json!(["movie", 120, false]), json!(["scene"]), part(6, 1)]).unwrap();
        assert_eq!(tie.parts[0].1[0].end, 4000);
        assert_eq!(tie.length, 4800);
        let whole = score(&[json!(["movie", 144, false]), json!(["scene"]), part(1, 1)]).unwrap();
        assert_eq!(whole.length, 19_200);
    }

    #[test]
    fn movie_rhythm_sets_the_cut_and_cannot_duplicate_synced_hits() {
        let header = json!(["movie", 120, false]);
        let scene = json!(["scene"]);
        let rhythm = json!(["rhythm", 4, "X. | x"]);
        let mut voice = part(4, 2);
        let cut = score(&[header.clone(), scene.clone(), voice.clone(), rhythm.clone()]).unwrap();
        assert_eq!(cut.length, 11 * 1600);
        voice[1][5] = json!(true);
        let err = score(&[header, scene, voice, rhythm]).err().unwrap();
        assert!(err.contains("sync"));
    }

    #[test]
    fn reject_bad_inputs_before_allocating_a_track() {
        let header = json!(["audio", 120]);
        for (item, why) in [
            (part(0, 1), "division"),
            (part(1, u64::MAX), "too long"),
            (
                json!(["score", ["perform", "unknown", 2, 0, 0, false], 4, []]),
                "sound",
            ),
            (
                json!([
                    "score",
                    ["perform", "kick", 2, 60, 0, false],
                    1,
                    [[0, 1, false, [[0, 440]]]]
                ]),
                "instrument",
            ),
            (
                json!([
                    "score",
                    ["perform", "pure", 2, 60, 0, false],
                    1,
                    [[0, 1, false, [[0, 0]]]]
                ]),
                "Hz",
            ),
            (json!(["clip", 0, 4, "external.wav", ""]), "yulang movie"),
            (json!(["speak", 3, 2, 100, "text", ""]), "yulang movie"),
        ] {
            let err = score(&[header.clone(), item]).err().unwrap();
            assert!(err.contains(why), "{err}");
        }
        let err = score(&[header, part(1, 2), json!(["hold", 1, ""])])
            .err()
            .unwrap();
        assert!(err.contains("longer"));
    }
}
