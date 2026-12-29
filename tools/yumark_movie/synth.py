"""Deterministic stereo instruments for original Yumark scores."""

import math

import numpy as np
import reverb
from voices import RATE

CUTOFF = RATE * 0.48


def render_score(movie, length):
    track = np.zeros((length, 2), np.float32)
    send = None
    for cue in movie["cues"]:
        curves = [(np.asarray(x), np.asarray(y)) for x, y in cue.get("curves", ())]
        for note in cue.get("notes", []):
            start = note["start"]
            if start >= length or note["gain"] == 0:
                continue
            sound = note["sound"]
            if is_morph(sound):
                if "blend" in note:
                    clock = curves[note["blend"]["curve"]]
                    signal = morph(sound, note["hz"], note["end"] - start, start, None, clock)
                else:
                    frames = morph_frames(sound, movie["bpm"])
                    signal = morph(sound, note["hz"], note["end"] - start, start - note["origin"], frames)
            elif "hz" in note:
                signal = instrument(sound, note["hz"], note["end"] - start)
            else:
                signal = percussion(sound, start)
            stereo = _stereo(note, curves, len(signal))
            level = note.get("send", 0) / 100
            if level and send is None:
                send = np.zeros_like(track)
            add(track, start, signal, stereo, send, level)
            # Short crossed reflections for struck keys and strings.
            if sound in ("keys", "pluck"):
                for delay, amount in [(0.071, 0.095), (0.127, 0.065)]:
                    add(
                        track,
                        start + round(RATE * delay),
                        signal,
                        stereo[..., ::-1] * amount,
                        send,
                        level,
                    )
    if send is not None:
        reverb.add(track, send)
    fade = min(length, round(RATE * 0.022))
    track[-fade:] *= np.linspace(1, 0, fade)[:, None]
    return track


def _stereo(note, curves, length):
    """Sample through the release. Echoes reuse these gains with channels crossed."""
    gain, pan = note["gain"], note["pan"]
    accent = 0.64 if note.get("accent") is False else 1.0
    if not isinstance(gain, dict) and not isinstance(pan, dict):
        level = gain / 100 * accent
        theta = (pan + 100) * math.pi / 400
        return level * np.array([math.cos(theta), math.sin(theta)])
    positions = np.arange(length, dtype=float) + note["start"]
    if isinstance(gain, dict):
        gain = np.interp(positions, *curves[gain["curve"]])[:, None]
    if isinstance(pan, dict):
        pan = np.interp(positions, *curves[pan["curve"]])
    theta = (pan + 100) * math.pi / 400
    return (gain / 100 * accent) * np.stack((np.cos(theta), np.sin(theta)), axis=-1)


def add(track, start, signal, stereo, send=None, level=0):
    count = min(len(track) - start, len(signal))
    if count > 0:
        if np.ndim(stereo) > 1:
            stereo = stereo[:count]
        samples = signal[:count, None] * stereo
        track[start : start + count] += samples
        if level:
            send[start : start + count] += samples * level


# Partial amplitudes, attack and release in seconds, exponential decay rate.
# The 4th and 5th harmonics of reed expose beating in a major third.
PATCHES = {
    "keys": ((0.26, 0.073, 0.032, 0.018, 0, 0.007), 0.004, 0.34, 2.4),
    "pluck": ((0.26, 0.14, 0.046, 0.03, 0.05, 0.024, 0.012), 0.002, 0.18, 5.1),
    "bass": ((0.43, 0.17, 0.06, 0.028), 0.006, 0.06, 1.3),
    "pad": ((0.15, 0.062, 0.036, 0.014, 0.008), 0.093, 0.36, 0.34),
    "reed": ((0.21, 0.072, 0.044, 0.086, 0.086, 0.02), 0.024, 0.11, 0.08),
    "pure": ((0.36,), 0.016, 0.15, 0.65),
    "pipe": ((0.25, 0.008, 0.135, 0.002, 0.045, 0.0, 0.015), 0.045, 0.16, 0.31),
    "organ": ((0.22, 0.21, 0.035, 0.125, 0.006, 0.032, 0.0, 0.056), 0.009, 0.04, 0.10),
    "pulse": (
        (0.19, 0.14, 0.064, 0, 0.045, 0.052, 0.019, 0, 0.022, 0.031, 0.015, 0, 0.013, 0.016),
        0.002, 0.025, 0.80,
    ),
}


def validate_harmonics(sound):
    """Check even silent parts before they reach the sample renderer."""
    def bounded(value, limit):
        # Reject JSON booleans, nonfinite floats and out-of-range integers.
        return type(value) in (int, float) and 0 <= value <= limit

    match sound:
        case ["harmonics", list(levels), attack, release, decay, voices]:
            if not (1 <= len(levels) <= 64 and all(bounded(x, 1) for x in levels) and any(levels)):
                raise ValueError("harmonics needs 1..64 levels in 0..1, at least one positive")
            if not (bounded(attack, 5) and bounded(release, 5)):
                raise ValueError("harmonics attack and release must be in 0..5 seconds")
            if not bounded(decay, 100):
                raise ValueError("harmonics decay must be in 0..100")
            if type(voices) is not int or not 1 <= voices <= 9:
                raise ValueError("harmonics voices must be an integer in 1..9")
        case _:
            raise ValueError("Invalid harmonics sound")


def is_morph(sound):
    return isinstance(sound, list) and sound[:1] == ["morph"]


def morph_frames(sound, bpm):
    match sound:
        case ["morph", beats, list(first), list(last)]:
            if type(beats) is not int or beats <= 0:
                raise ValueError("morph needs a positive integer beat count")
            validate_harmonics(first)
            validate_harmonics(last)
            try:
                return beats * 60 * RATE / bpm
            except OverflowError as error:
                raise ValueError("morph duration is too long") from error
        case _:
            raise ValueError("morph needs a beat count and two harmonics sounds")


def morph(sound, hz, duration, offset, frames, curve=None):
    """With a tempo curve the offset is absolute, otherwise relative to the part."""
    _, _, first, last = sound
    if curve is None and offset >= frames:
        return instrument(last, hz, duration)
    a = instrument(first, hz, duration)
    b = instrument(last, hz, duration)
    blend = np.arange(max(len(a), len(b)), dtype=float)
    blend += offset
    if curve is None:
        blend /= frames
        np.clip(blend, 0, 1, out=blend)
    else:
        blend = np.interp(blend, *curve)
    a *= 1 - blend[:len(a)]
    b *= blend[:len(b)]
    # Keep the longer release, treating the other voice as silent after its tail.
    if len(a) < len(b):
        a, b = b, a
    a[:len(b)] += b
    return a


def harmonics(t, hz, partials, decay):
    wave = np.zeros_like(t)
    phase = math.tau * hz * t
    for k, amp in enumerate(partials, start=1):
        if not amp or k * hz >= CUTOFF:
            continue
        damping = decay * (1 + 0.36 * (k - 1))
        wave += amp * np.sin(k * phase) * np.exp(-t * damping)
    return wave


def tines(t, hz):
    phase = math.tau * hz * t
    # Fade the modulation with rising pitch, reaching a sine before the
    # first upper sideband (1 + 2.002) would cross the cutoff.
    depth = 1.85 * min(1, max(0, (CUTOFF / hz - 3.002) / 10)) ** 2
    wave = np.sin(phase + depth * np.exp(-7 * t) * np.sin(2.002 * phase))
    if 4.001 * hz < CUTOFF:
        wave += 0.13 * np.sin(4.001 * phase) * np.exp(-8 * t)
    return 0.25 * wave * np.exp(-1.65 * t)


def resonances(t, hz, modes):
    phase = math.tau * hz * t
    wave = np.zeros_like(t)
    for ratio, level, decay in modes:
        if ratio * hz < CUTOFF:
            wave += level * np.exp(-decay * t) * np.sin(ratio * phase)
    return wave


def glass(t, hz):
    return 0.19 * resonances(t, hz, (
        (1, 1, 0.92), (2.013, 0.34, 1.8), (2.71, 0.32, 2.1),
        (4.08, 0.22, 2.4), (5.49, 0.16, 3.6), (7.2, 0.08, 5.9),
    ))


def wood(t, hz):
    return 0.36 * resonances(t, hz, ((1, 1, 6.4), (3.91, 0.6, 20), (9.7, 0.34, 46)))


def strings(t, hz):
    wave = np.zeros_like(t)
    for j, cents in enumerate((-6, -2, 1, 5)):
        ratio = 2 ** (cents / 1200)
        rate = 5 + j * 0.2
        vibrato = 0.0019 * hz / rate * np.sin(math.tau * rate * t + j)
        phase = math.tau * hz * ratio * t + j * 0.42 + vibrato
        for k, amp in enumerate((1, 0.5, 0.28, 0.21, 0.12, 0.095, 0.04, 0.02), 1):
            if k * hz * (ratio + 0.0019) >= CUTOFF:
                break
            wave += amp * np.sin(k * phase)
    return 0.08 * wave


MODELS = {
    "tines": (tines, 0.003, 0.32),
    "glass": (glass, 0.0015, 0.63),
    "wood": (wood, 0.001, 0.11),
    "strings": (strings, 0.098, 0.33),
}
PITCHED = PATCHES.keys() | MODELS.keys()


def instrument(sound, hz, duration):
    if isinstance(sound, list):
        validate_harmonics(sound)
        _, partials, attack, release, decay, voices = sound
    elif sound in MODELS:
        model, attack, release = MODELS[sound]
        t = np.arange(duration + round(release * RATE)) / RATE
        wave = model(t, hz)
        wave *= np.minimum(1, t / attack) ** 1.35
        wave[duration:] *= np.cos(np.linspace(0, math.pi / 2, len(t) - duration)) ** 2
        return wave
    else:
        partials, attack, release, decay = PATCHES[sound]
        voices = 1
    t = np.arange(duration + round(release * RATE)) / RATE
    if voices == 1:
        wave = harmonics(t, hz, partials, decay)
    else:
        # Chorus changes the samples only. The score keeps one pitch and
        # one onset per tone, even in a synchronized score view.
        wave = np.zeros_like(t)
        for cents in np.linspace(-6, 6, voices):
            wave += harmonics(t, hz * 2 ** (cents / 1200), partials, decay)
        wave /= voices
    attack = min(attack, duration / RATE)
    if attack:
        wave *= np.sin(0.5 * math.pi * (np.minimum(t, attack) / attack)) ** 2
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
