//! A single CPAL stream owns the playback cursor. The CLI owns the next mix
//! until a loop boundary, and reclaims the previous mix after the swap.
use super::RATE;
use cpal::{
    FromSample, SampleFormat, SizedSample, Stream, StreamConfig, StreamInstant,
    traits::{DeviceTrait, HostTrait, StreamTrait},
};
use std::{
    sync::{
        Arc, Mutex, OnceLock,
        atomic::{AtomicBool, Ordering},
    },
    time::Duration,
};

type Track = Vec<[f32; 2]>;

pub(super) struct Output {
    stream: Stream,
    shared: Arc<Shared>,
    looping: bool,
}

impl Output {
    pub(super) fn start(track: Track, looping: bool) -> Result<Self, String> {
        if track.is_empty() {
            return Err("cannot play an empty track".into());
        }
        let device = cpal::default_host()
            .default_output_device()
            .ok_or("no default audio output")?;
        let config = device
            .default_output_config()
            .map_err(|e| format!("cannot get the audio output configuration: {e}"))?;
        if config.channels() == 0 || config.sample_rate() == 0 {
            return Err("invalid audio output configuration".into());
        }
        let shared = Arc::new(Shared::default());
        let player = Player {
            track,
            looping,
            phase: 0,
            rate: u64::from(config.sample_rate()),
            shared: shared.clone(),
        };
        let open = match config.sample_format() {
            SampleFormat::F32 => Player::open::<f32>,
            SampleFormat::F64 => Player::open::<f64>,
            SampleFormat::I8 => Player::open::<i8>,
            SampleFormat::I16 => Player::open::<i16>,
            SampleFormat::I24 => Player::open::<cpal::I24>,
            SampleFormat::I32 => Player::open::<i32>,
            SampleFormat::I64 => Player::open::<i64>,
            SampleFormat::U8 => Player::open::<u8>,
            SampleFormat::U16 => Player::open::<u16>,
            SampleFormat::U24 => Player::open::<cpal::U24>,
            SampleFormat::U32 => Player::open::<u32>,
            SampleFormat::U64 => Player::open::<u64>,
            other => return Err(format!("unsupported audio sample format {other}")),
        };
        let stream = open(player, &device, config.config())
            .map_err(|e| format!("cannot open audio output: {e}"))?;
        stream
            .play()
            .map_err(|e| format!("cannot start playback: {e}"))?;
        Ok(Self {
            stream,
            shared,
            looping,
        })
    }

    pub(super) fn replace(&self, track: Track) -> Result<(), String> {
        if !self.looping {
            return Err("replacing a track requires looping playback".into());
        }
        if track.is_empty() {
            return Err("cannot play an empty track".into());
        }
        self.status()?;
        self.shared.replace(track);
        Ok(())
    }

    pub(super) fn status(&self) -> Result<bool, String> {
        self.shared.collect();
        if self.shared.underrun.swap(false, Ordering::Relaxed) {
            eprintln!("play: audio buffer underrun, continuing playback");
        }
        if let Some(error) = self.shared.failure.get() {
            return Err(format!("audio output failed: {error}"));
        }
        // A callback can run several buffers ahead. Keep the stream alive
        // until the last frame is due at the output, including device latency.
        Ok(self
            .shared
            .end
            .get()
            .is_none_or(|end| self.stream.now() < *end))
    }
}

#[derive(Default)]
struct Shared {
    // A single slot in both directions. A queued track supersedes any
    // pending edit. After the exchange the same slot holds the old mix.
    slot: Mutex<Option<Track>>,
    queued: AtomicBool,
    underrun: AtomicBool,
    end: OnceLock<StreamInstant>,
    failure: OnceLock<cpal::Error>,
}

impl Shared {
    fn replace(&self, track: Track) {
        let mut slot = self.slot.lock().unwrap();
        let old = slot.replace(track);
        self.queued.store(true, Ordering::Release);
        drop(slot);
        drop(old);
    }

    fn collect(&self) {
        if !self.queued.load(Ordering::Acquire) {
            let mut slot = self.slot.lock().unwrap();
            if !self.queued.load(Ordering::Relaxed) {
                let old = slot.take();
                drop(slot);
                drop(old);
            }
        }
    }

    fn boundary(&self, playing: &mut Track) {
        // Only touch the slot at a boundary with a pending edit. If a newer
        // edit is being published, keep playing without waiting for the CLI.
        if self.queued.load(Ordering::Acquire)
            && let Ok(mut slot) = self.slot.try_lock()
            && let Some(next) = slot.as_mut()
        {
            std::mem::swap(next, playing);
            self.queued.store(false, Ordering::Release);
        }
    }
}

struct Player {
    track: Track,
    looping: bool,
    // Source position in units of 1/rate of a frame at RATE Hz.
    phase: u64,
    rate: u64,
    shared: Arc<Shared>,
}

impl Player {
    fn open<T: SizedSample + FromSample<f32>>(
        mut self,
        device: &cpal::Device,
        config: StreamConfig,
    ) -> Result<Stream, cpal::Error> {
        let channels = usize::from(config.channels);
        let errors = self.shared.clone();
        device.build_output_stream(
            config,
            move |buffer: &mut [T], info| self.fill(buffer, channels, info.timestamp().playback),
            move |error| match error.kind() {
                // CPAL refills the ALSA stream after a missed buffer. Any
                // failure to restart is reported separately by the backend.
                cpal::ErrorKind::Xrun => errors.underrun.store(true, Ordering::Relaxed),
                cpal::ErrorKind::DeviceChanged | cpal::ErrorKind::RealtimeDenied => {}
                _ => {
                    let _ = errors.failure.set(error);
                }
            },
            None,
        )
    }

    fn fill<T: SizedSample + FromSample<f32>>(
        &mut self,
        buffer: &mut [T],
        channels: usize,
        playback: StreamInstant,
    ) {
        if self.shared.end.get().is_some() {
            buffer.fill(T::EQUILIBRIUM);
            return;
        }
        let mut frames = buffer.chunks_exact_mut(channels);
        for (i, frame) in frames.by_ref().enumerate() {
            let period = self.track.len() as u64 * self.rate;
            if self.phase >= period {
                // Take the edit when *starting* the next pass, even if the
                // previous pass ended exactly at a callback boundary.
                self.phase -= period;
                self.shared.boundary(&mut self.track);
                self.phase %= self.track.len() as u64 * self.rate;
            }
            let idx = (self.phase / self.rate) as usize;
            let a = self.track[idx];
            let next = self.track.get(idx + 1).unwrap_or(&a);
            let t = (self.phase % self.rate) as f32 / self.rate as f32;
            let l = a[0] + t * (next[0] - a[0]);
            let r = a[1] + t * (next[1] - a[1]);
            let convert = |x: f32| T::from_sample(x.clamp(-1.0, 1.0));
            if channels == 1 {
                frame[0] = convert((l + r) * 0.5);
            } else {
                frame[0] = convert(l);
                frame[1] = convert(r);
                frame[2..].fill(T::EQUILIBRIUM);
            }
            self.phase += u64::from(RATE);
            if !self.looping && self.phase >= period {
                let duration = Duration::from_secs_f64((i + 1) as f64 / self.rate as f64);
                let _ = self.shared.end.set(playback + duration);
                for rest in frames {
                    rest.fill(T::EQUILIBRIUM);
                }
                return;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn player(levels: &[f32], rate: u32, looping: bool) -> Player {
        Player {
            track: levels.iter().map(|&x| [x, -x]).collect(),
            phase: 0,
            rate: rate.into(),
            looping,
            shared: Arc::new(Shared::default()),
        }
    }

    fn left<const N: usize>(p: &mut Player) -> [f32; N] {
        let mut out = [[0.0; 2]; N];
        p.fill(out.as_flattened_mut(), 2, StreamInstant::from_millis(0));
        out.map(|[l, r]| {
            assert_eq!(l, -r);
            l
        })
    }

    #[test]
    fn last_edit_wins_at_the_boundary_and_cli_reclaims_the_mix() {
        let mut p = player(&[0.25, 0.5, 0.75], RATE, true);
        let original = p.track.as_ptr();
        assert_eq!(left::<1>(&mut p), [0.25]);
        p.shared.replace(vec![[0.0, 0.0]]);
        p.shared.replace(vec![[1.0, -1.0], [-0.5, 0.5]]);
        p.shared.collect();
        assert_eq!(left::<5>(&mut p), [0.5, 0.75, 1.0, -0.5, 1.0]);
        assert_eq!(
            p.shared.slot.lock().unwrap().as_ref().unwrap().as_ptr(),
            original
        );
        p.shared.collect();
        assert!(p.shared.slot.lock().unwrap().is_none());
        assert_eq!(left::<3>(&mut p), [-0.5, 1.0, -0.5]);
        assert!(p.shared.end.get().is_none());
    }

    #[test]
    fn edit_between_buffers_precedes_the_first_sample_of_the_next_loop() {
        let mut p = player(&[1.0, 0.5], RATE, true);
        assert_eq!(left::<2>(&mut p), [1.0, 0.5]);
        p.shared.replace(vec![[0.25, -0.25]]);
        assert_eq!(left::<3>(&mut p), [0.25; 3]);
    }

    #[test]
    fn busy_publisher_does_not_interrupt_or_split_a_loop() {
        let mut p = player(&[1.0, 0.5], RATE, true);
        assert_eq!(left::<1>(&mut p), [1.0]);
        let shared = p.shared.clone();
        shared.replace(vec![[0.25, -0.25]]);
        let guard = shared.slot.lock().unwrap();
        assert_eq!(left::<2>(&mut p), [0.5, 1.0]);
        drop(guard);
        assert_eq!(left::<2>(&mut p), [0.5, 0.25]);
    }

    #[test]
    fn resampling_preserves_fractional_phase_across_repeated_loops() {
        // One loop spans 2.25 output frames. The phase realigns every four loops.
        let mut p = player(&[0.0, 0.75, 0.0], 36_000, true);
        // Sample positions in thirds of a source frame are 0,4,8,3,7,2,6,1,5.
        let expected = [0.0, 0.5, 0.0, 0.75, 0.0, 0.5, 0.0, 0.25, 0.25];
        for _ in 0..100 {
            for (actual, reference) in left::<9>(&mut p).iter().zip(expected) {
                assert!((actual - reference).abs() < 1e-6);
            }
        }
    }

    #[test]
    fn one_shot_drains_at_the_playback_timestamp_and_then_sends_silence() {
        let mut p = player(&[1.0, 0.0], RATE * 2, false);
        let at = StreamInstant::from_millis(350);
        let mut buffer = [[1.0; 3]; 6];
        p.fill(buffer.as_flattened_mut(), 3, at);
        assert_eq!(buffer[0], [1.0, -1.0, 0.0]);
        assert_eq!(buffer[1], [0.5, -0.5, 0.0]);
        assert_eq!(buffer[2..], [[0.0; 3]; 4]);
        let end = at + Duration::from_secs_f64(4.0 / 96_000.0);
        assert_eq!(p.shared.end.get(), Some(&end));
        let mut unsigned = [0_u16; 5];
        p.fill(&mut unsigned, 1, end);
        assert_eq!(unsigned, [32768; 5]);
        assert_eq!(p.shared.end.get(), Some(&end));
    }

    #[test]
    fn mono_mixes_both_channels_and_ends_on_an_exact_buffer_boundary() {
        let mut p = player(&[1.0, 0.0], RATE, false);
        p.track[1] = [0.25, 0.75];
        let mut mono = [1.0; 2];
        p.fill(&mut mono, 1, StreamInstant::from_millis(0));
        assert_eq!(mono, [0.0, 0.5]);
        assert!(p.shared.end.get().is_some());
    }
}
