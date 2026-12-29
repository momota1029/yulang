//! Stereo room return. Delay lengths are in samples at 48 kHz.

const COMBS: [usize; 6] = [1423, 1559, 1613, 1789, 1867, 1999];
const ALLPASS: [usize; 2] = [487, 173];

/// Add only the wet signal, cutting the tail at the end of the existing track.
pub(super) fn add(dry: &mut [[f32; 2]], send: &[[f32; 2]]) {
    assert_eq!(dry.len(), send.len());
    for channel in 0..2 {
        let mut combs = COMBS.map(|d| (Delay::<f64>::new(d + 37 * channel), 0.0));
        let mut allpass = ALLPASS.map(|d| Delay::<[f64; 2]>::new(d + 23 * channel));
        for (frame, source) in dry.iter_mut().zip(send) {
            let input = 0.72 * f64::from(source[channel]) + 0.28 * f64::from(source[1 - channel]);
            let mut wet = 0.0;
            for (delay, previous) in &mut combs {
                // Schedule y[t + d] using this input and the last two outputs.
                let slot = delay.slot();
                let output = *slot;
                *slot = input + 0.76 * (0.65 * output + 0.35 * *previous);
                *previous = output;
                wet += output;
            }
            wet *= 0.23;
            for delay in &mut allpass {
                let slot = delay.slot();
                let output = slot[0] - 0.5 * wet + 0.5 * slot[1];
                *slot = [wet, output];
                wet = output;
            }
            frame[channel] = (f64::from(frame[channel]) + wet) as f32;
        }
    }
}

struct Delay<T> {
    ring: Vec<T>,
    index: usize,
}

impl<T: Default + Copy> Delay<T> {
    fn new(length: usize) -> Self {
        Self {
            ring: vec![T::default(); length],
            index: 0,
        }
    }

    /// Read the delayed sample and replace it with the new one in the same slot.
    fn slot(&mut self) -> &mut T {
        let i = self.index;
        self.index += 1;
        if self.index == self.ring.len() {
            self.index = 0;
        }
        &mut self.ring[i]
    }
}

#[cfg(test)]
mod tests {
    use super::add;

    #[test]
    fn first_return_is_delayed_crossfed_and_added_to_dry() {
        for source in 0..2 {
            let mut send = vec![[0.0; 2]; 2000];
            send[11][source] = 1.0;
            let mut track = vec![[0.125, -0.25]; send.len()];
            add(&mut track, &send);
            for (channel, onset, dry, delay) in [(0, 1434, 0.125, 173), (1, 1471, -0.25, 196)] {
                assert!(track[..onset].iter().all(|x| x[channel] == dry as f32));
                let level = if source == channel { 0.72 } else { 0.28 };
                // Each allpass starts with -0.5 times its input.
                assert_eq!(track[onset][channel], (dry + 0.25 * level * 0.23) as f32);
                assert_eq!(
                    track[onset + delay][channel],
                    (dry - 0.375 * level * 0.23) as f32
                );
            }
        }
    }

    #[test]
    fn impulse_tail_is_reproducible_finite_and_decays() {
        let mut send = vec![[0.0; 2]; 3 * 48_000];
        send[0] = [1.0, -0.5];
        let render = || {
            let mut track = vec![[0.0; 2]; send.len()];
            add(&mut track, &send);
            track
        };
        let track = render();
        assert_eq!(track, render());
        assert!(track.iter().flatten().all(|x| x.is_finite()));
        let peak =
            |frames: &[[f32; 2]]| frames.iter().flatten().fold(0.0_f32, |p, x| p.max(x.abs()));
        assert!(peak(&track[12_000..24_000]) > 1e-5);
        assert!(peak(&track[96_000..]) < 1e-6);
    }
}
