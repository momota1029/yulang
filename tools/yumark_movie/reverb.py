"""Stereo reverb for 48 kHz movie mixes, with bounded working storage."""

import numpy as np

_BLOCK = 16384
_COMBS = (1423, 1559, 1613, 1789, 1867, 1999)
_DIFFUSERS = (487, 173)


class _Channel:
    def __init__(self, channel):
        self.history = np.zeros(_COMBS[-1] + 37 * channel)
        # Damping reads one extra sample just before the delayed output.
        self.combs = [np.zeros(d + 37 * channel + 1) for d in _COMBS]
        self.diffusers = [
            (np.zeros(d + 23 * channel), np.zeros(d + 23 * channel))
            for d in _DIFFUSERS
        ]

    def wet(self, signal):
        n = len(signal)
        source = np.concatenate((self.history, signal))
        self.history[:] = source[n:]
        work = np.empty(len(source) + 1)
        wet = np.zeros(n)
        for history in self.combs:
            delay = len(history) - 1
            delayed = source[len(self.history) - delay:][:n]
            work[:delay + 1] = history
            out = work[delay + 1:delay + 1 + n]
            # Each delay-sized slice depends only on already completed slices.
            for i in range(0, n, delay):
                j = min(i + delay, n)
                out[i:j] = delayed[i:j] + 0.76 * (
                    0.65 * work[i + 1:j + 1] + 0.35 * work[i:j]
                )
            history[:] = work[n:n + delay + 1]
            wet += out
        wet *= 0.23

        for previous_in, previous_out in self.diffusers:
            delay = len(previous_in)
            work[:delay] = previous_out
            out = work[delay:delay + n]
            source = np.concatenate((previous_in, wet))
            previous_in[:] = source[n:]
            out[:] = source[:n] - 0.5 * wet
            for i in range(0, n, delay):
                j = min(i + delay, n)
                out[i:j] += 0.5 * work[i:j]
            previous_out[:] = work[n:n + delay]
            wet[:] = out
        return wet


def add(dry, send):
    """Add the wet return to a same-length stereo float32 mix in place."""
    if dry.shape != send.shape or dry.ndim != 2 or dry.shape[1] != 2:
        raise ValueError("reverb requires two matching stereo tracks")
    channels = (_Channel(0), _Channel(1))
    for start in range(0, len(send), _BLOCK):
        block = send[start:start + _BLOCK].astype(np.float64)
        for i, channel in enumerate(channels):
            signal = 0.72 * block[:, i] + 0.28 * block[:, 1 - i]
            dry[start:start + len(block), i] += channel.wet(signal)
