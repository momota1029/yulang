"""Detect percussive attacks in music as sample offsets from time zero."""

import numpy as np
from numpy.lib.stride_tricks import sliding_window_view


def detect(
    track: np.ndarray, rate: int, *, gap_ms: int = 170, sensitivity: int = 50
) -> list[int]:
    if rate < 1 or gap_ms < 1 or not 0 <= sensitivity <= 100:
        raise ValueError("Expected positive sample rate and gap, sensitivity in 0..100")
    if track.ndim == 1:
        track = track[:, None]
    if track.ndim != 2 or track.shape[1] not in (1, 2):
        raise ValueError("Expected mono or stereo music")
    if not len(track):
        return []

    hop = max(1, round(rate / 200))
    flux = _flux(track, hop)
    # Discount the local noise floor over 200 ms. Scale the threshold to
    # strong attacks, including isolated clicks on an otherwise silent bed.
    baseline = np.median(sliding_window_view(np.pad(flux, 20), 41), axis=1)
    score = flux - 1.2 * baseline
    strong = max(np.percentile(flux, 99.9), 0.2 * flux.max())
    cutoff = strong * (0.05 + 0.85 * (1 - sensitivity / 100) ** 2)
    local = sliding_window_view(np.pad(score, 3), 7).max(axis=1)
    peaks = np.flatnonzero((score > cutoff) & (score == local))

    # Keep the strongest attack within the requested gap, earliest on ties.
    available = np.ones(len(flux), dtype=bool)
    gap = int(np.ceil(rate * gap_ms / (1000 * hop)))
    hits = []
    for i in peaks[np.argsort(-score[peaks], kind="stable")]:
        if available[i]:
            hits.append(int(i * hop))
            available[max(0, i - gap + 1) : i + gap] = False
    return sorted(hits)


def _flux(track, hop):
    # Centre a 20 ms window every 5 ms. Batch transforms to bound FFT memory.
    width = 4 * hop
    window = np.hanning(width).astype(np.float32)
    previous = np.zeros(width // 2 + 1, dtype=np.float32)
    flux = np.empty((len(track) + hop - 1) // hop)
    power = np.empty_like(flux)
    for start in range(0, len(flux), 256):
        end = min(len(flux), start + 256)
        lo, hi = (start - 2) * hop, (end + 1) * hop
        padding = (max(0, -lo), max(0, hi - len(track)))
        chunk = np.pad(track[max(0, lo) : hi], (padding, (0, 0)))
        frames = sliding_window_view(chunk, width, axis=0)[::hop] * window
        power[start:end] = np.mean(frames**2, axis=(1, 2))
        # Combine magnitudes so opposite-phase channels cannot cancel a hit.
        magnitude = np.abs(np.fft.rfft(frames, axis=-1)).mean(axis=1)
        spectrum = np.sqrt(np.maximum(magnitude / width - 1e-5, 0))
        change = np.diff(spectrum, axis=0, prepend=previous[None])
        flux[start:end] = np.maximum(0, change).sum(axis=1)
        previous = spectrum[-1]
    # An abrupt release can create new frequencies, so require rising power.
    flux[np.r_[power[1:], power[-1]] <= 1.01 * np.r_[0, power[:-1]]] = 0
    return flux
