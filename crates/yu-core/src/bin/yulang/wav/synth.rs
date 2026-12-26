//! Stereo score instruments, using the same envelopes and partials as yumark_movie/synth.py.
use std::f64::consts::{FRAC_PI_2, PI, TAU};

pub(crate) const RATE: u32 = 48_000;
const CUTOFF: f64 = RATE as f64 * 0.48;

#[derive(Debug, Clone)]
pub(crate) enum Sound {
    Named(String),
    Harmonics {
        partials: Vec<f64>,
        attack: f64,
        release: f64,
        decay: f64,
        voices: u32,
    },
    Morph {
        frames: f64,
        from: Box<Sound>,
        to: Box<Sound>,
    },
}

/// Absolute sample positions paired with levels in percent, pan or morph fraction.
/// All notes of the part share these ordered points.
#[derive(Debug, Default)]
pub(crate) struct Controls {
    pub gain: Vec<(f64, f64)>,
    pub pan: Vec<(f64, f64)>,
    pub morph: Vec<(f64, f64)>,
    pub reverb: f64,
}

pub(crate) struct Note {
    /// Absolute sample of the part's first cell, including any leading rests.
    pub origin: usize,
    pub start: usize,
    pub end: usize,
    pub hz: Option<f64>,
    pub accent: bool,
    pub gain: i32,
    pub pan: i32,
    pub controls: std::sync::Arc<Controls>,
}

impl Sound {
    /// Validate even a silent part. True for pitched sounds, false for drums.
    pub(crate) fn validate(&self) -> Result<bool, String> {
        Ok(!matches!(self.instrument()?, Instrument::Drum(_)))
    }

    /// Add one validated note, including any tails that fit the whole track.
    pub(crate) fn mix(&self, track: &mut [[f32; 2]], send: Option<&mut [[f32; 2]]>, note: &Note) {
        let controls = &note.controls;
        if note.start >= track.len() || (note.gain == 0 && controls.gain.is_empty()) {
            return;
        }
        let mut output = Output {
            dry: &mut track[note.start..],
            send: send
                .filter(|_| controls.reverb > 0.0)
                .map(|bus| (&mut bus[note.start..], controls.reverb)),
        };
        let gain = f64::from(note.gain);
        let pan = position(f64::from(note.pan));
        // Keep the fixed stereo coefficients out of the sample loop.
        if controls.gain.is_empty() && controls.pan.is_empty() {
            let stereo = pan.map(|level| gain / 100.0 * level);
            self.mix_with(&mut output, note, |_| stereo);
        } else {
            let mut gains = curve(&controls.gain, note.start);
            let mut pans = curve(&controls.pan, note.start);
            self.mix_with(&mut output, note, |at| {
                let gain = gains(at).unwrap_or(gain) / 100.0;
                let [left, right] = pans(at).map_or(pan, position);
                [gain * left, gain * right]
            });
        }
    }

    fn mix_with(
        &self,
        output: &mut Output<'_>,
        note: &Note,
        mut stereo: impl FnMut(usize) -> [f64; 2],
    ) {
        let duration = note.end.saturating_sub(note.start);
        match (self.instrument(), note.hz) {
            (Ok(Instrument::Drum(drum)), None) => drum.mix(output, note, stereo),
            (Ok(Instrument::Tone(tone)), Some(hz)) => {
                let echoes =
                    matches!(self, Self::Named(name) if matches!(name.as_str(), "keys" | "pluck"));
                let signal = tone.signal(hz, duration).take(output.dry.len());
                // Walking backwards adds the direct signal before either reflection
                // at each destination without allocating a copy of the note.
                for (i, sample) in signal.enumerate().rev() {
                    let stereo = stereo(note.start + i);
                    output.add(i, sample, stereo);
                    if echoes {
                        for (delay, amount) in [(0.071, 0.095), (0.127, 0.065)] {
                            let at = i + samples(delay);
                            if at < output.dry.len() {
                                output.add(at, sample, [stereo[1] * amount, stereo[0] * amount]);
                            }
                        }
                    }
                }
            }
            (Ok(Instrument::Morph { frames, from, to }), Some(hz)) => {
                // The envelopes restart on each note. The blend follows the part
                // clock, including rests and independently ringing release tails.
                let mut a = from.signal(hz, duration);
                let mut b = to.signal(hz, duration);
                let length = a.len().max(b.len());
                let mut morph = curve(&note.controls.morph, note.start);
                for i in 0..output.dry.len().min(length) {
                    let at = note.start + i;
                    let target = b.next().unwrap_or(0.0);
                    let mix = morph(at).or_else(|| {
                        let elapsed = at.saturating_sub(note.origin) as f64;
                        (elapsed < frames).then(|| elapsed / frames)
                    });
                    // An explicit curve can return from 1, so keep both voices
                    // advancing until the end of the note and their tails.
                    let sample = match mix {
                        Some(mix) => a.next().unwrap_or(0.0) * (1.0 - mix) + target * mix,
                        None => target,
                    };
                    output.add(i, sample, stereo(at));
                }
            }
            _ => {}
        }
    }

    fn instrument(&self) -> Result<Instrument<'_>, String> {
        use Wave::{Glass, Harmonics, Strings, Tines, Wood};

        let name = match self {
            Self::Named(name) => name,
            Self::Harmonics { .. } => return Ok(Instrument::Tone(self.harmonics()?)),
            Self::Morph { frames, from, to } => {
                if !frames.is_finite() || *frames <= 0.0 {
                    return Err("morph duration must be finite and positive".into());
                }
                return Ok(Instrument::Morph {
                    frames: *frames,
                    from: from.harmonics()?,
                    to: to.harmonics()?,
                });
            }
        };
        // Harmonic levels, attack and release in seconds, exponential decay rate.
        let patch = |levels: &'static [f64], attack, release, decay| {
            Tone(Harmonics(levels, decay, 1), attack, release)
        };
        Ok(Instrument::Tone(match name.as_str() {
            "keys" => patch(&[0.26, 0.073, 0.032, 0.018, 0.0, 0.007], 0.004, 0.34, 2.4),
            "pluck" => patch(
                &[0.26, 0.14, 0.046, 0.03, 0.05, 0.024, 0.012],
                0.002,
                0.18,
                5.1,
            ),
            "bass" => patch(&[0.43, 0.17, 0.06, 0.028], 0.006, 0.06, 1.3),
            "pad" => patch(&[0.15, 0.062, 0.036, 0.014, 0.008], 0.093, 0.36, 0.34),
            "reed" => patch(&[0.21, 0.072, 0.044, 0.086, 0.086, 0.02], 0.024, 0.11, 0.08),
            "pure" => patch(&[0.36], 0.016, 0.15, 0.65),
            "pipe" => patch(
                &[0.25, 0.008, 0.135, 0.002, 0.045, 0.0, 0.015],
                0.045,
                0.16,
                0.31,
            ),
            "organ" => patch(
                &[0.22, 0.21, 0.035, 0.125, 0.006, 0.032, 0.0, 0.056],
                0.009,
                0.04,
                0.10,
            ),
            "pulse" => patch(
                &[
                    0.19, 0.14, 0.064, 0.0, 0.045, 0.052, 0.019, 0.0, 0.022, 0.031, 0.015, 0.0,
                    0.013, 0.016,
                ],
                0.002,
                0.025,
                0.80,
            ),
            "tines" => Tone(Tines, 0.003, 0.32),
            "glass" => Tone(Glass, 0.0015, 0.63),
            "wood" => Tone(Wood, 0.001, 0.11),
            "strings" => Tone(Strings, 0.098, 0.33),
            "kick" => return Ok(Instrument::Drum(Percussion::Kick)),
            "snare" => return Ok(Instrument::Drum(Percussion::Snare)),
            "hat" => return Ok(Instrument::Drum(Percussion::Hat)),
            _ => return Err(format!("Unknown score sound: {name}")),
        }))
    }

    fn harmonics(&self) -> Result<Tone<'_>, String> {
        let Self::Harmonics {
            partials,
            attack,
            release,
            decay,
            voices,
        } = self
        else {
            return Err("morph endpoints must be harmonics sounds".into());
        };
        if !(1..=64).contains(&partials.len())
            || !partials.iter().all(|x| (0.0..=1.0).contains(x))
            || !partials.iter().any(|&x| x > 0.0)
        {
            return Err("harmonics needs 1..64 levels in 0..1, at least one positive".into());
        }
        if !(0.0..=5.0).contains(attack) || !(0.0..=5.0).contains(release) {
            return Err("harmonics attack and release must be in 0..5 seconds".into());
        }
        if !(0.0..=100.0).contains(decay) {
            return Err("harmonics decay must be in 0..100".into());
        }
        if !(1..=9).contains(voices) {
            return Err("harmonics voices must be an integer in 1..9".into());
        }
        Ok(Tone(
            Wave::Harmonics(partials, *decay, *voices),
            *attack,
            *release,
        ))
    }
}

enum Instrument<'a> {
    Tone(Tone<'a>),
    Morph {
        frames: f64,
        from: Tone<'a>,
        to: Tone<'a>,
    },
    Drum(Percussion),
}

enum Wave<'a> {
    Harmonics(&'a [f64], f64, u32),
    Tines,
    Glass,
    Wood,
    Strings,
}

enum Percussion {
    Kick,
    Snare,
    Hat,
}

fn position(pan: f64) -> [f64; 2] {
    let (right, left) = ((pan + 100.0) * PI / 400.0).sin_cos();
    [left, right]
}

// Seek once per note, then follow the current segment in either direction.
// Pitched notes with reflections run backwards, morphs and drums run forwards.
fn curve(points: &[(f64, f64)], start: usize) -> impl FnMut(usize) -> Option<f64> {
    let mut next = points.partition_point(|&(t, _)| t <= start as f64);
    move |at| {
        let at = at as f64;
        while next > 0 && points[next - 1].0 > at {
            next -= 1;
        }
        while next < points.len() && points[next].0 <= at {
            next += 1;
        }
        if next == 0 {
            return points.first().map(|&(_, value)| value);
        }
        let (left, a) = points[next - 1];
        let Some(&(right, b)) = points.get(next) else {
            return Some(a);
        };
        Some(a + (b - a) * ((at - left) / (right - left)))
    }
}

fn samples(seconds: f64) -> usize {
    (seconds * f64::from(RATE)).round_ties_even() as usize
}

// The room receives the same panned signal as the direct mix, including
// crossed reflections. Each oscillator and envelope is evaluated only once.
struct Output<'a> {
    dry: &'a mut [[f32; 2]],
    send: Option<(&'a mut [[f32; 2]], f64)>,
}

impl Output<'_> {
    fn add(&mut self, at: usize, sample: f64, stereo: [f64; 2]) {
        add(&mut self.dry[at], sample, stereo);
        if let Some((bus, amount)) = &mut self.send {
            add(&mut bus[at], sample * *amount, stereo);
        }
    }
}

fn add(frame: &mut [f32; 2], sample: f64, stereo: [f64; 2]) {
    for (out, gain) in frame.iter_mut().zip(stereo) {
        *out = (f64::from(*out) + sample * gain) as f32;
    }
}

// Waveform, attack and release in seconds.
struct Tone<'a>(Wave<'a>, f64, f64);

impl Tone<'_> {
    fn signal(
        self,
        hz: f64,
        duration: usize,
    ) -> impl DoubleEndedIterator<Item = f64> + ExactSizeIterator {
        let Tone(wave, attack, release) = self;
        let harmonics = matches!(wave, Wave::Harmonics(..));
        let attack = if harmonics {
            attack.min(duration as f64 / f64::from(RATE))
        } else {
            attack
        };
        let release = samples(release);
        let oscillator = oscillator(wave, hz);
        (0..duration.saturating_add(release)).map(move |i| {
            let t = i as f64 / f64::from(RATE);
            let mut sample = oscillator(t);
            if t < attack {
                sample *= if harmonics {
                    (FRAC_PI_2 * (t / attack)).sin().powi(2)
                } else {
                    (t / attack).powf(1.35)
                };
            }
            if i >= duration && release > 1 {
                let phase = FRAC_PI_2 * (i - duration) as f64 / (release - 1) as f64;
                sample *= phase.cos().powi(if harmonics { 4 } else { 2 });
            }
            sample
        })
    }
}

// Prepare per-note tuning once. Each voice is band-limited at its own pitch.
fn oscillator(wave: Wave<'_>, hz: f64) -> impl Fn(f64) -> f64 {
    let mut pitches = [hz; 9];
    if let Wave::Harmonics(_, _, voices @ 2..=9) = wave {
        for (i, pitch) in pitches[..voices as usize].iter_mut().enumerate() {
            let cents = -6.0 + 12.0 * i as f64 / f64::from(voices - 1);
            *pitch *= (cents / 1200.0).exp2();
        }
    }
    let ratios = [-6.0_f64, -2.0, 1.0, 5.0].map(|cents| (cents / 1200.0).exp2());
    let depth = 1.85 * ((CUTOFF / hz - 3.002) / 10.0).clamp(0.0, 1.0).powi(2);
    move |t: f64| {
        let phase = TAU * hz * t;
        match wave {
            Wave::Harmonics(levels, decay, voices) => {
                let mut sum = 0.0;
                for &pitch in &pitches[..voices as usize] {
                    let phase = TAU * pitch * t;
                    for (i, &level) in levels.iter().enumerate() {
                        let k = (i + 1) as f64;
                        if k * pitch >= CUTOFF {
                            break;
                        }
                        if level > 0.0 {
                            let damping = decay * (1.0 + 0.36 * i as f64);
                            sum += level * (k * phase).sin() * (-t * damping).exp();
                        }
                    }
                }
                sum / f64::from(voices)
            }
            Wave::Tines => {
                let modulation = depth * (-7.0 * t).exp() * (2.002 * phase).sin();
                let mut value = (phase + modulation).sin();
                if 4.001 * hz < CUTOFF {
                    value += 0.13 * (4.001 * phase).sin() * (-8.0 * t).exp();
                }
                0.25 * value * (-1.65 * t).exp()
            }
            Wave::Glass => {
                0.19 * resonances(
                    t,
                    hz,
                    &[
                        (1.0, 1.0, 0.92),
                        (2.013, 0.34, 1.8),
                        (2.71, 0.32, 2.1),
                        (4.08, 0.22, 2.4),
                        (5.49, 0.16, 3.6),
                        (7.2, 0.08, 5.9),
                    ],
                )
            }
            Wave::Wood => {
                0.36 * resonances(
                    t,
                    hz,
                    &[(1.0, 1.0, 6.4), (3.91, 0.6, 20.0), (9.7, 0.34, 46.0)],
                )
            }
            Wave::Strings => strings(t, hz, ratios),
        }
    }
}

fn resonances(t: f64, hz: f64, modes: &[(f64, f64, f64)]) -> f64 {
    let phase = TAU * hz * t;
    let mut sum = 0.0;
    for &(ratio, level, decay) in modes {
        if ratio * hz < CUTOFF {
            sum += level * (-decay * t).exp() * (ratio * phase).sin();
        }
    }
    sum
}

fn strings(t: f64, hz: f64, ratios: [f64; 4]) -> f64 {
    const LEVELS: [f64; 8] = [1.0, 0.5, 0.28, 0.21, 0.12, 0.095, 0.04, 0.02];
    let mut sum = 0.0;
    for (j, ratio) in ratios.into_iter().enumerate() {
        let j = j as f64;
        let rate = 5.0 + j * 0.2;
        let vibrato = 0.0019 * hz / rate * (TAU * rate * t + j).sin();
        let phase = TAU * hz * ratio * t + j * 0.42 + vibrato;
        for (i, level) in LEVELS.into_iter().enumerate() {
            let k = (i + 1) as f64;
            if k * hz * (ratio + 0.0019) >= CUTOFF {
                break;
            }
            sum += level * (k * phase).sin();
        }
    }
    0.08 * sum
}

impl Percussion {
    fn mix(&self, output: &mut Output<'_>, note: &Note, mut stereo: impl FnMut(usize) -> [f64; 2]) {
        let length = samples(match self {
            Self::Kick => 0.44,
            Self::Snare => 0.28,
            Self::Hat => 0.13,
        });
        let accent = if note.accent { 1.0 } else { 0.64 };
        let mut random = Noise(note.start as u64);
        let mut previous = 0.0;
        for i in 0..output.dry.len().min(length) {
            let t = i as f64 / f64::from(RATE);
            let noise = random.normal();
            let high = noise - previous;
            previous = noise;
            let mut sample = match self {
                Self::Kick => {
                    let phase = TAU * (51.0 * t + 2.15 * (1.0 - (-78.0 * t).exp()));
                    0.73 * phase.sin() * (-10.5 * t).exp() + 0.09 * noise * (-365.0 * t).exp()
                }
                Self::Snare => {
                    let phase = TAU * (181.0 * t + 0.8 * (1.0 - (-50.0 * t).exp()));
                    0.26 * phase.sin() * (-23.0 * t).exp()
                        + (0.11 * high + 0.081 * noise) * (-22.0 * t).exp()
                }
                Self::Hat => 0.088 * high * (-44.0 * t).exp(),
            };
            if i < 36 {
                sample *= i as f64 / 35.0;
            }
            if i >= length - 240 {
                sample *= (length - 1 - i) as f64 / 239.0;
            }
            output.add(i, sample * accent, stereo(note.start + i));
        }
    }
}

// SplitMix64 and Box–Muller give deterministic noise per onset. The noise
// sequence differs from NumPy's default_rng, while keeping unit variance.
struct Noise(u64);

impl Noise {
    fn uniform(&mut self) -> f64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^= x >> 31;
        // (0, 1] keeps the logarithm finite.
        ((x >> 11) + 1) as f64 / (1_u64 << 53) as f64
    }

    fn normal(&mut self) -> f64 {
        (-2.0 * self.uniform().ln()).sqrt() * (TAU * self.uniform()).cos()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn note() -> Note {
        Note {
            origin: 0,
            start: 0,
            end: 4800,
            hz: Some(440.0),
            accent: false,
            gain: 100,
            pan: -100,
            controls: Default::default(),
        }
    }

    #[test]
    fn named_tones_match_python_through_attack_sustain_and_release() {
        // render_score for a 100 ms A4 panned left, before the track fade.
        for (name, expected) in [
            ("bass", [0.14025582, 0.05701221, 0.18880412]),
            ("glass", [0.17502384, 0.04133938, 0.24210170]),
            ("keys", [0.16025810, 0.04114455, 0.13581501]),
            ("organ", [0.03650666, -0.19820839, 0.04098406]),
            ("pad", [0.00023448, 0.00844899, 0.07755693]),
            ("pipe", [0.00184387, 0.18333548, 0.17825554]),
            ("pluck", [0.13016354, 0.03630558, 0.06803124]),
            ("pulse", [0.03784377, 0.04405200, 0.01374029]),
            ("pure", [0.02771424, 0.11431659, 0.28154212]),
            ("reed", [0.00634732, 0.04461439, 0.10970469]),
            ("strings", [0.00066968, -0.01025531, 0.08457226]),
            ("tines", [0.18577082, 0.18140362, 0.20506141]),
            ("wood", [0.36777014, 0.05051577, 0.14830123]),
        ] {
            let sound = Sound::Named(name.into());
            assert!(sound.validate().unwrap());
            let mut track = vec![[0.0; 2]; 5300];
            sound.mix(&mut track, None, &note());
            for (i, sample) in [143, 1467, 5273].into_iter().zip(expected) {
                assert!(
                    (f64::from(track[i][0]) - sample).abs() < 1e-7,
                    "{name} at {i}"
                );
            }
        }
    }

    #[test]
    fn reflections_cross_channels_and_outlast_the_note() {
        for name in ["keys", "pluck"] {
            let mut track = vec![[0.0; 2]; 6300];
            Sound::Named(name.into()).mix(&mut track, None, &Note { end: 500, ..note() });
            assert!(track[..3408].iter().all(|frame| frame[1] == 0.0));
            let first = track[143][0] * 0.095;
            assert!(first > 0.001);
            assert!((track[3408 + 143][1] - first).abs() < 1e-7);
            let both = track[6096 + 143 - 3408][0] * 0.095 + track[143][0] * 0.065;
            assert!((track[6096 + 143][1] - both).abs() < 1e-7);
        }
    }

    #[test]
    fn chorus_filters_and_averages_voices_at_their_detuned_pitch() {
        let sound = Sound::Harmonics {
            partials: vec![0.0, 0.6],
            attack: 0.0,
            release: 0.0,
            decay: 0.0,
            voices: 3,
        };
        assert!(sound.validate().unwrap());
        let mut track = [[0.0; 2]; 128];
        sound.mix(
            &mut track,
            None,
            &Note {
                start: 8,
                end: 108,
                hz: Some(CUTOFF / 2.0),
                gain: 50,
                ..note()
            },
        );
        // Only the second harmonic of the lowest voice fits below the cutoff.
        for (i, frame) in track[8..108].iter().enumerate() {
            let t = i as f64 / f64::from(RATE);
            let expected = 0.1 * (TAU * CUTOFF * (-6.0_f64 / 1200.0).exp2() * t).sin();
            assert!((f64::from(frame[0]) - expected).abs() < 1e-7);
            assert_eq!(frame[1], 0.0);
        }
        assert_eq!(track[..8], [[0.0; 2]; 8]);
        assert_eq!(track[108..], [[0.0; 2]; 20]);
    }

    #[test]
    fn morph_blends_held_notes_and_independent_tails_on_the_part_clock() {
        let first = Sound::Harmonics {
            partials: vec![0.35],
            attack: 0.002,
            release: 0.004,
            decay: 0.3,
            voices: 1,
        };
        let last = Sound::Harmonics {
            partials: vec![0.0, 0.26, 0.12],
            attack: 0.04,
            release: 0.04,
            decay: 1.7,
            voices: 3,
        };
        // A leading rest consumes part of the transition. Try a transition
        // ending before this note, during its sustain, and after its tails.
        let note = Note {
            origin: 1200,
            start: 1800,
            end: 6400,
            pan: 30,
            gain: 75,
            ..note()
        };
        let render = |sound: &Sound| {
            let mut track = vec![[0.0; 2]; 9000];
            sound.mix(&mut track, None, &note);
            track
        };
        for (from, to) in [(&first, &last), (&last, &first)] {
            let a = render(from);
            let b = render(to);
            for frames in [500.0, 2713.5, 8300.0] {
                let morph = Sound::Morph {
                    frames,
                    from: Box::new(from.clone()),
                    to: Box::new(to.clone()),
                };
                assert!(morph.validate().unwrap());
                let mixed = render(&morph);
                for (i, frame) in mixed.iter().enumerate() {
                    let mix = ((i as f64 - note.origin as f64) / frames).clamp(0.0, 1.0);
                    for (channel, &sample) in frame.iter().enumerate() {
                        let expected =
                            f64::from(a[i][channel]) * (1.0 - mix) + f64::from(b[i][channel]) * mix;
                        assert!((f64::from(sample) - expected).abs() < 1e-7, "at {i}");
                    }
                }
            }
        }
    }

    #[test]
    fn morph_requires_positive_time_and_two_valid_harmonics() {
        let tone = Sound::Harmonics {
            partials: vec![0.4],
            attack: 0.0,
            release: 0.0,
            decay: 0.0,
            voices: 1,
        };
        let morph = |frames, from, to| Sound::Morph {
            frames,
            from: Box::new(from),
            to: Box::new(to),
        };
        for frames in [0.0, -1.0, f64::NAN, f64::INFINITY] {
            assert!(
                morph(frames, tone.clone(), tone.clone())
                    .validate()
                    .is_err()
            );
        }
        for invalid in [
            Sound::Named("pure".into()),
            Sound::Named("kick".into()),
            morph(4800.0, tone.clone(), tone.clone()),
            Sound::Harmonics {
                partials: vec![0.0],
                attack: 0.0,
                release: 0.0,
                decay: 0.0,
                voices: 1,
            },
        ] {
            assert!(
                morph(4800.0, invalid.clone(), tone.clone())
                    .validate()
                    .is_err()
            );
            assert!(morph(4800.0, tone.clone(), invalid).validate().is_err());
        }
    }

    #[test]
    fn drums_are_seeded_by_onset_and_accented() {
        for name in ["kick", "snare", "hat"] {
            let sound = Sound::Named(name.into());
            assert!(!sound.validate().unwrap());
            let hit = |start, accent| {
                let mut track = [[0.0; 2]; 256];
                sound.mix(
                    &mut track,
                    None,
                    &Note {
                        start,
                        accent,
                        hz: None,
                        pan: 0,
                        ..note()
                    },
                );
                track
            };
            let loud = hit(0, true);
            assert_eq!(loud, hit(0, true));
            assert_ne!(loud[..250], hit(1, true)[1..251]);
            for ([left, right], quiet) in loud.into_iter().zip(hit(0, false)) {
                assert!((left - right).abs() < 1e-7);
                assert!((left * 0.64 - quiet[0]).abs() < 1e-7);
            }
        }
    }

    #[test]
    fn gain_and_pan_follow_absolute_samples_through_releases_and_drums() {
        for name in ["pure", "kick", "snare", "hat"] {
            let sound = Sound::Named(name.into());
            let mut note = Note {
                start: 100,
                end: 900,
                hz: (name == "pure").then_some(440.0),
                ..note()
            };
            let mut reference = vec![[0.0; 2]; 3200];
            sound.mix(&mut reference, None, &note);
            // The base gain would mute the note. The points override it even
            // before the first point and after the last one.
            note.gain = 0;
            note.controls = Controls {
                gain: vec![(250.25, 25.0), (1950.25, 150.0)],
                pan: vec![(300.0, -100.0), (2700.0, 100.0)],
                ..Default::default()
            }
            .into();
            let mut mixed = vec![[0.0; 2]; reference.len()];
            sound.mix(&mut mixed, None, &note);
            for (i, frame) in mixed.iter().enumerate() {
                let gain = 0.25 + 1.25 * ((i as f64 - 250.25) / 1700.0).clamp(0.0, 1.0);
                let angle = FRAC_PI_2 * ((i as f64 - 300.0) / 2400.0).clamp(0.0, 1.0);
                let level = f64::from(reference[i][0]) * gain;
                for (value, pan) in frame.iter().zip([angle.cos(), angle.sin()]) {
                    assert!(
                        (f64::from(*value) - level * pan).abs() < 1e-7,
                        "{name} at {i}"
                    );
                }
            }
        }
    }

    #[test]
    fn reflections_keep_the_controls_at_the_source_sample() {
        let note = Note {
            start: 200,
            controls: Controls {
                gain: vec![(400.0, 75.0), (500.0, 0.0)],
                pan: vec![(400.0, -100.0), (500.0, 100.0)],
                ..Default::default()
            }
            .into(),
            ..note()
        };
        for name in ["keys", "pluck"] {
            let mut track = vec![[0.0; 2]; 6600];
            Sound::Named(name.into()).mix(&mut track, None, &note);
            let at = note.start + 143;
            let source = track[at][0];
            assert!(source > 0.01);
            for (delay, amount) in [(3408, 0.095), (6096, 0.065)] {
                let [left, right] = track[at + delay];
                assert_eq!(left, 0.0);
                assert!((right - source * amount).abs() < 1e-7);
            }
        }
    }

    #[test]
    fn a_morph_curve_can_reverse_during_the_tail_without_restarting_either_voice() {
        let patch = |partials| Sound::Harmonics {
            partials,
            attack: 0.0,
            release: 0.05,
            decay: 1.7,
            voices: 1,
        };
        let first = patch(vec![0.3]);
        let last = patch(vec![0.0, 0.2]);
        let mut note = Note {
            start: 200,
            end: 1500,
            ..note()
        };
        let render = |sound: &Sound, note: &Note| {
            let mut track = vec![[0.0; 2]; 4000];
            sound.mix(&mut track, None, note);
            track
        };
        let a = render(&first, &note);
        let b = render(&last, &note);
        let sound = Sound::Morph {
            frames: 250.0,
            from: Box::new(first),
            to: Box::new(last),
        };
        note.controls = Controls {
            gain: vec![(500.0, 50.0)],
            morph: vec![(300.0, 0.0), (1200.0, 1.0), (1800.0, 1.0), (2700.0, 0.0)],
            ..Default::default()
        }
        .into();
        for (i, &[left, right]) in render(&sound, &note).iter().enumerate() {
            let mix = ((1200.0 - (i as f64 - 1500.0).abs()) / 900.0).clamp(0.0, 1.0);
            let expected = f64::from(a[i][0]) * (1.0 - mix) + f64::from(b[i][0]) * mix;
            assert!((f64::from(left) - expected * 0.5).abs() < 1e-7, "at {i}");
            assert_eq!(right, 0.0);
        }
    }

    #[test]
    fn invalid_patches_fail_before_rendering() {
        assert!(Sound::Named("unknown".into()).validate().is_err());
        let patch = |partials, attack, release, decay, voices| {
            Sound::Harmonics {
                partials,
                attack,
                release,
                decay,
                voices,
            }
            .validate()
        };
        assert!(patch(vec![1.0; 64], 5.0, 5.0, 100.0, 9).unwrap());
        for levels in [
            vec![],
            vec![0.0],
            vec![1.0; 65],
            vec![1.0, f64::NAN],
            vec![-1.0, 0.5],
            vec![1.1],
        ] {
            assert!(patch(levels, 0.0, 0.0, 0.0, 1).is_err());
        }
        assert!(patch(vec![1.0], f64::INFINITY, 0.0, 0.0, 1).is_err());
        assert!(patch(vec![1.0], 0.0, -0.1, 0.0, 1).is_err());
        assert!(patch(vec![1.0], 0.0, 0.0, 101.0, 1).is_err());
        assert!(patch(vec![1.0], 0.0, 0.0, 0.0, 0).is_err());
        assert!(patch(vec![1.0], 0.0, 0.0, 0.0, 10).is_err());
    }
}
