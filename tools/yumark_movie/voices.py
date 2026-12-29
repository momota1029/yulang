"""Local PCM takes and optional CPU synthesis. No server or model downloads."""

import hashlib
import json
import subprocess
import tempfile
import wave
from functools import cached_property
from pathlib import Path

import numpy as np

RATE = 48000
CREDITS = {3: "VOICEVOX:ずんだもん", 2: "VOICEVOX:四国めたん"}


class Voices:
    def __init__(self, cache: Path, voicevox: Path | None):
        self.cache = cache
        self.voicevox = voicevox

    def speak(self, style: int, text: str, speed: int) -> np.ndarray:
        if style not in CREDITS:
            raise ValueError(f"Unknown VOICEVOX style: {style}")
        if not text.strip() or type(speed) is not int or speed <= 0:
            raise ValueError("Speech needs text and a positive integer speed (%)")
        settings = {
            "speed_scale": speed / 100,
            "intonation_scale": 1.10 if style == 3 else 1.025,
            "pre_phoneme_length": 0.065,
            "post_phoneme_length": 0.095,
        }
        key = json.dumps([self._version, style, text, settings]).encode()
        wav = self.cache / (hashlib.sha256(key).hexdigest() + ".wav")
        if wav.is_file():
            try:
                return decode(wav, 1)[:, 0]
            except ValueError:
                pass  # Replace an invalid cache entry only after successful synthesis.
        self.cache.mkdir(exist_ok=True, parents=True)
        try:
            query = self._model.create_audio_query(text, style)
            for name, value in settings.items():
                setattr(query, name, value)
            raw = self._model.synthesis(query, style)
        except Exception as exc:
            raise RuntimeError(f"{CREDITS[style]} synthesis failed: {exc}") from exc
        with tempfile.TemporaryDirectory(dir=self.cache) as folder:
            tmp = Path(folder) / "speech.wav"
            tmp.write_bytes(raw)
            audio = decode(tmp, 1)[:, 0]
            tmp.replace(wav)
        return audio

    @cached_property
    def _version(self):
        if self.voicevox is None:
            raise ValueError(
                "Speech needs the .voicevox directory from setup-voicevox.sh"
            )
        try:
            from voicevox_core import __version__, blocking
        except ImportError as exc:
            raise RuntimeError(
                "Use the Python from setup-voicevox.sh for speech"
            ) from exc

        filename = blocking.Onnxruntime.LIB_RECOMMENDED_VERSIONED_FILENAME
        self.ort = self.voicevox / "onnxruntime/lib" / filename
        self.dictionary = self.voicevox / "dict/open_jtalk_dic_utf_8-1.11"
        self.vvm = self.voicevox / "models/vvms/0.vvm"
        # Fingerprint the local assets just once for all lines in this render.
        digest = hashlib.sha256(__version__.encode())
        dictionaries = [
            self.dictionary / name
            for name in ("sys.dic", "unk.dic", "matrix.bin", "char.bin")
        ]
        for asset in (self.ort, self.vvm, *dictionaries):
            with asset.open("rb") as f:
                while block := f.read(1024 * 1024):
                    digest.update(block)
        return digest.hexdigest()

    @cached_property
    def _model(self):
        from voicevox_core.blocking import (
            Onnxruntime,
            OpenJtalk,
            Synthesizer,
            VoiceModelFile,
        )

        model = Synthesizer(
            Onnxruntime.load_once(filename=str(self.ort)),
            OpenJtalk(str(self.dictionary)),
            acceleration_mode="CPU",
            cpu_num_threads=3,
        )
        with VoiceModelFile.open(str(self.vvm)) as vvm:
            model.load_voice_model(vvm)
        return model


def decode(path: Path, channels: int) -> np.ndarray:
    """Read local mono/stereo PCM WAV into writable float32 (samples, channels)."""
    if channels not in (1, 2):
        raise ValueError("Expected one or two output channels")
    if not path.is_file():
        raise ValueError(f"Missing WAV file: {path}")
    try:
        with wave.open(str(path), "rb") as f:
            count, width, rate, frames = f.getparams()[:4]
            if count not in (1, 2) or width not in (1, 2, 3, 4) or rate <= 0:
                raise ValueError(f"Expected mono or stereo PCM WAV: {path}")
            if not frames:
                raise ValueError(f"No samples in WAV: {path}")
            raw = f.readframes(frames)
            if len(raw) != frames * count * width:
                raise ValueError(f"Truncated WAV: {path}")
    except (EOFError, wave.Error) as exc:
        raise ValueError(f"Invalid PCM WAV: {path}") from exc

    if width == 2 and rate == RATE:
        data = np.frombuffer(raw, "<i2").astype(np.float32) / 32768.0
    else:
        # Pass only PCM bytes to FFmpeg. It never resolves input names or URLs.
        fmt = {1: "u8", 2: "s16le", 3: "s24le", 4: "s32le"}[width]
        result = subprocess.run(
            [
                "ffmpeg",
                "-loglevel",
                "error",
                "-f",
                fmt,
                "-ar",
                str(rate),
                "-ac",
                str(count),
                "-i",
                "pipe:0",
                "-ar",
                str(RATE),
                "-f",
                "f32le",
                "pipe:1",
            ],
            check=False,
            input=raw,
            capture_output=True,
        )
        if result.returncode or not result.stdout:
            error = result.stderr.decode(errors="replace").strip()
            raise ValueError(f"Cannot convert WAV: {path} {error}")
        data = np.frombuffer(result.stdout, "<f4").copy()
    samples = data.reshape(-1, count)
    if channels == count:
        return samples
    if channels == 1:
        return samples.mean(axis=1, keepdims=True)
    return samples.repeat(2, axis=1)
