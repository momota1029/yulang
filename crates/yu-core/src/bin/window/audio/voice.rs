use base64::{Engine, engine::general_purpose::STANDARD};
use hound::{SampleFormat, WavReader};

pub(in crate::window) struct Voice {
    source: Source,
    gain: [f32; 2],
    frame: u64,
}

enum Source {
    Tone { hz: f64, ms: u32 },
    Clip { stereo: Vec<[f32; 2]>, rate: u32 },
}

impl Voice {
    pub(in crate::window) fn tone(args: &str) -> Result<Self, String> {
        let mut args = args.split_ascii_whitespace();
        let hz = scalar(args.next(), 16., 16000., "frequency")?;
        let ms = args
            .next()
            .and_then(|n| n.parse().ok())
            .filter(|n| (1..=10000).contains(n))
            .ok_or("window: expected duration in 1..10000 ms")?;
        let gain = balance(args.next(), args.next())?;
        if args.next().is_some() {
            return Err("window: expected tone frequency, milliseconds, gain and pan".into());
        }
        Ok(Self {
            source: Source::Tone { hz, ms },
            gain,
            frame: 0,
        })
    }

    pub(in crate::window) fn wav(args: &str) -> Result<Self, String> {
        let mut args = args.splitn(3, ' ');
        let gain = balance(args.next(), args.next())?;
        let data = args.next().ok_or("window: missing WAV data")?;
        if data.len() > 3 * 1024 * 1024 {
            return Err("window: Base64 WAV exceeds 3 MiB".into());
        }
        let text: Vec<_> = data.bytes().filter(|c| !c.is_ascii_whitespace()).collect();
        let bytes = STANDARD
            .decode(text)
            .map_err(|_| "window: invalid Base64 WAV")?;
        let mut reader = WavReader::new(&bytes[..]).map_err(|e| format!("window: WAV: {e}"))?;
        let spec = reader.spec();
        let rate = spec.sample_rate;
        if spec.sample_format != SampleFormat::Int
            || spec.bits_per_sample != 16
            || !(1..=2).contains(&spec.channels)
            || !(8000..=96000).contains(&rate)
            || reader.duration() == 0
            || reader.duration() > 10 * rate
        {
            return Err(
                "window: expected a 16-bit PCM WAV, mono or stereo, 8..96 kHz, up to 10 seconds"
                    .into(),
            );
        }
        let frames = reader.duration() as usize;
        let mut samples = reader.samples::<i16>();
        let mut take = || {
            samples
                .next()
                .and_then(Result::ok)
                .map(|s| f32::from(s) / 32768.)
                .ok_or("window: invalid or truncated WAV sample")
        };
        let mut stereo = Vec::with_capacity(frames);
        for _ in 0..frames {
            let l = take()?;
            let r = if spec.channels == 1 { l } else { take()? };
            stereo.push([l, r]);
        }
        Ok(Self {
            source: Source::Clip { stereo, rate },
            gain,
            frame: 0,
        })
    }

    pub(super) fn finished(&self, rate: u32) -> bool {
        match &self.source {
            Source::Tone { ms, .. } => self.frame * 1000 >= u64::from(*ms) * u64::from(rate),
            Source::Clip {
                stereo,
                rate: source,
            } => self.frame * u64::from(*source) >= stereo.len() as u64 * u64::from(rate),
        }
    }

    pub(super) fn next(&mut self, rate: u32) -> Option<[f32; 2]> {
        if self.finished(rate) {
            return None;
        }
        let [left, right] = match &self.source {
            Source::Tone { hz, ms } => {
                let t = self.frame as f64 / f64::from(rate);
                let attack = (t * 500.).min(1.);
                let decay = 1. - t * 1000. / f64::from(*ms);
                let wave = (std::f64::consts::TAU * hz * t).sin();
                [(attack * decay * decay * wave) as f32; 2]
            }
            Source::Clip {
                stereo,
                rate: source,
            } => {
                // Use the output frame index so resampling is independent
                // of callback sizes and never accumulates fractional drift.
                let at = self.frame * u64::from(*source);
                let i = (at / u64::from(rate)) as usize;
                let a = &stereo[i];
                let b = stereo.get(i + 1).unwrap_or(a);
                let t = (at % u64::from(rate)) as f32 / rate as f32;
                std::array::from_fn(|c| a[c] + (b[c] - a[c]) * t)
            }
        };
        self.frame += 1;
        Some([left * self.gain[0], right * self.gain[1]])
    }
}

fn scalar(raw: Option<&str>, lo: f64, hi: f64, what: &str) -> Result<f64, String> {
    raw.and_then(|n| n.parse().ok())
        .filter(|x| (lo..=hi).contains(x))
        .ok_or_else(|| format!("window: expected {what} in {lo}..{hi}"))
}

fn balance(gain: Option<&str>, pan: Option<&str>) -> Result<[f32; 2], String> {
    let gain = scalar(gain, 0., 100., "gain")? as f32 / 100.;
    let pan = scalar(pan, -100., 100., "pan")? as f32 / 100.;
    Ok([gain * (1. - pan.max(0.)), gain * (1. + pan.min(0.))])
}
