"""Deterministic stereo instruments for original Yumark scores."""

import math

import numpy as np
from voices import RATE


def render_score(movie, length):
    track = np.zeros((length, 2), np.float32)
    for cue in movie["cues"]:
        for note in cue.get("notes", []):
            start = note["start"]
            if start >= length or note["gain"] == 0:
                continue
            sound = note["sound"]
            level = note["gain"] / 100
            if "hz" in note:
                signal = instrument(sound, note["hz"], note["end"] - start)
            else:
                signal = percussion(sound, start)
                level *= 1.0 if note["accent"] else 0.64
            theta = (note["pan"] + 100) * math.pi / 400
            stereo = level * np.array([math.cos(theta), math.sin(theta)])
            add(track, start, signal, stereo)
            # Short crossed reflections for struck keys and strings.
            if sound in ("keys", "pluck"):
                for delay, amount in [(0.071, 0.095), (0.127, 0.065)]:
                    add(
                        track,
                        start + round(RATE * delay),
                        signal,
                        stereo[::-1] * amount,
                    )
    fade = min(length, round(RATE * 0.022))
    track[-fade:] *= np.linspace(1, 0, fade)[:, None]
    return track


def add(track, start, signal, stereo):
    count = min(len(track) - start, len(signal))
    if count > 0:
        track[start : start + count] += signal[:count, None] * stereo


# Partial amplitudes, attack and release in seconds, exponential decay rate.
# The 4th and 5th harmonics of reed expose beating in a major third.
PATCHES = {
    "keys": ((0.26, 0.073, 0.032, 0.018, 0, 0.007), 0.004, 0.34, 2.4),
    "pluck": ((0.26, 0.14, 0.046, 0.03, 0.05, 0.024, 0.012), 0.002, 0.18, 5.1),
    "bass": ((0.43, 0.17, 0.06, 0.028), 0.006, 0.06, 1.3),
    "pad": ((0.15, 0.062, 0.036, 0.014, 0.008), 0.093, 0.36, 0.34),
    "reed": ((0.21, 0.072, 0.044, 0.086, 0.086, 0.02), 0.024, 0.11, 0.08),
}


def instrument(sound, hz, duration):
    partials, attack, release, decay = PATCHES[sound]
    t = np.arange(duration + round(release * RATE)) / RATE
    wave = np.zeros_like(t)
    phase = math.tau * hz * t
    for k, amp in enumerate(partials, start=1):
        if not amp or k * hz >= RATE * 0.48:
            continue
        damping = decay * (1 + 0.36 * (k - 1))
        wave += amp * np.sin(k * phase) * np.exp(-t * damping)
    attack = min(attack, duration / RATE)
    wave *= np.sin(0.5 * math.pi * np.minimum(1, t / attack)) ** 2
    wave[duration:] *= np.cos(np.linspace(0, math.pi / 2, len(t) - duration)) ** 4
    return wave


DRUM_SECONDS = {"kick": 0.44, "snare": 0.28, "hat": 0.13}


def percussion(sound, start):
    t = np.arange(round(RATE * DRUM_SECONDS[sound])) / RATE
    noise = np.random.default_rng(start).standard_normal(len(t))
    high = np.diff(noise, prepend=0)
    if sound == "kick":
        phase = math.tau * (51 * t + 2.15 * (1 - np.exp(-78 * t)))
        wave = 0.73 * np.sin(phase) * np.exp(-10.5 * t) + 0.09 * noise * np.exp(
            -365 * t
        )
    elif sound == "snare":
        phase = math.tau * (181 * t + 0.8 * (1 - np.exp(-50 * t)))
        wave = 0.26 * np.sin(phase) * np.exp(-23 * t)
        wave += (0.11 * high + 0.081 * noise) * np.exp(-22 * t)
    else:
        wave = 0.088 * high * np.exp(-44 * t)
    wave[:36] *= np.linspace(0, 1, 36)
    wave[-240:] *= np.linspace(1, 0, 240)
    return wave
