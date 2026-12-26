//! A window owns its output stream. Rendering a retained picture never
//! reaches this module. Files are decoded by the script thread in parse().
mod voice;
pub(super) use voice::Voice;

use async_channel::{Receiver, Sender};
use cpal::{
    FromSample, SampleFormat, SizedSample, Stream, StreamConfig,
    traits::{DeviceTrait, HostTrait, StreamTrait},
};
use gpui::{BackgroundExecutor, Task};

#[derive(Default)]
pub(super) struct Speaker(Option<Output>);

impl Speaker {
    pub(super) fn play(&mut self, voice: Voice, executor: &BackgroundExecutor) {
        let output = self.0.get_or_insert_with(|| {
            let (send, receive) = async_channel::bounded(VOICES);
            // Device discovery can block. The window owns both the sender
            // and the task retaining the stream for as long as it is open.
            let task = executor.spawn(async move {
                if receive.is_closed() {
                    return None;
                }
                match Output::open(receive) {
                    Ok(stream) => Some(stream),
                    Err(error) => {
                        eprintln!("window: audio unavailable, continuing silently ({error})");
                        None
                    }
                }
            });
            Output { send, _task: task }
        });
        let _ = output.send.try_send(voice);
    }
}

const VOICES: usize = 16;

struct Output {
    send: Sender<Voice>,
    _task: Task<Option<Stream>>,
}

impl Output {
    fn open(receive: Receiver<Voice>) -> Result<Stream, String> {
        let device = cpal::default_host()
            .default_output_device()
            .ok_or("no default audio output")?;
        let config = device.default_output_config().map_err(|e| e.to_string())?;
        match config.sample_format() {
            SampleFormat::F32 => start::<f32>(&device, config.into(), receive),
            SampleFormat::F64 => start::<f64>(&device, config.into(), receive),
            SampleFormat::I16 => start::<i16>(&device, config.into(), receive),
            SampleFormat::I24 => start::<cpal::I24>(&device, config.into(), receive),
            SampleFormat::I32 => start::<i32>(&device, config.into(), receive),
            SampleFormat::U16 => start::<u16>(&device, config.into(), receive),
            format => return Err(format!("unsupported sample format {format}")),
        }
        .map_err(|e| e.to_string())
    }
}

fn start<T: SizedSample + FromSample<f32>>(
    device: &cpal::Device,
    config: StreamConfig,
    pending: Receiver<Voice>,
) -> Result<Stream, cpal::Error> {
    let rate = config.sample_rate;
    let channels = usize::from(config.channels);
    let mut voices = Vec::with_capacity(VOICES);
    let stream = device.build_output_stream(
        config,
        move |buffer: &mut [T], _| {
            mix(buffer, channels, rate, &pending, &mut voices);
        },
        |error| eprintln!("window: audio stream: {error}"),
        None,
    )?;
    stream.play()?;
    Ok(stream)
}

// Bound the work even if new sounds arrive throughout this callback.
// Keep existing voices on overload and discard excess requests.
fn mix<T: SizedSample + FromSample<f32>>(
    buffer: &mut [T],
    channels: usize,
    rate: u32,
    pending: &Receiver<Voice>,
    voices: &mut Vec<Voice>,
) {
    // A close may race device startup. Never drain a closed window's
    // pending sounds into a late callback.
    if pending.is_closed() {
        buffer.fill(T::EQUILIBRIUM);
        return;
    }
    voices.retain(|v| !v.finished(rate));
    for _ in 0..VOICES {
        let Ok(voice) = pending.try_recv() else { break };
        if voices.len() < VOICES {
            voices.push(voice);
        }
    }
    for frame in buffer.chunks_exact_mut(channels) {
        let (mut left, mut right) = (0.0f32, 0.0f32);
        voices.retain_mut(|voice| {
            let Some([l, r]) = voice.next(rate) else {
                return false;
            };
            left += l;
            right += r;
            true
        });
        let sample = |x: f32| T::from_sample(x.clamp(-1.0, 1.0));
        if channels == 1 {
            frame[0] = sample((left + right) * 0.5);
        } else {
            frame[0] = sample(left);
            frame[1] = sample(right);
            frame[2..].fill(T::EQUILIBRIUM);
        }
    }
}

#[cfg(test)]
mod tests;
