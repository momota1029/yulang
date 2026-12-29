"""No model downloads or synthesis required for these tests."""

import shutil
import tempfile
import unittest
import wave
from pathlib import Path

import numpy as np
from voices import RATE, Voices, decode


class VoiceTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / "音声.wav"

    def write(self, frames, channels=1, rate=RATE):
        with wave.open(str(self.path), "wb") as wav:
            wav.setparams((channels, 2, rate, 0, "NONE", ""))
            wav.writeframes(np.asarray(frames, dtype="<i2").tobytes())

    def test_pcm_scale_and_channels(self):
        self.write([-32768, 16384])
        stereo = decode(self.path, 2)
        self.assertEqual(stereo.dtype, np.float32)
        np.testing.assert_array_equal(stereo, [[-1, -1], [0.5, 0.5]])
        self.write([0, 16384, -32768, 0], channels=2)
        np.testing.assert_array_equal(decode(self.path, 1), [[0.25], [-0.5]])

    @unittest.skipUnless(shutil.which("ffmpeg"), "resampling requires FFmpeg")
    def test_resample(self):
        self.write([8192] * 2400, rate=24000)
        audio = decode(self.path, 1)
        self.assertEqual(audio.shape, (4800, 1))
        np.testing.assert_allclose(audio, 0.25, atol=0.001)

    def test_broken_takes(self):
        with self.assertRaisesRegex(ValueError, "Missing WAV"):
            decode(self.path, 1)
        self.path.write_bytes(b"invalid")
        with self.assertRaisesRegex(ValueError, "Invalid PCM WAV"):
            decode(self.path, 1)
        self.write([])
        with self.assertRaisesRegex(ValueError, "No samples"):
            decode(self.path, 1)
        self.write([1, 2, 3])
        self.path.write_bytes(self.path.read_bytes()[:-2])
        with self.assertRaisesRegex(ValueError, "Truncated WAV"):
            decode(self.path, 1)

    def test_missing_synthesis_environment(self):
        with self.assertRaisesRegex(ValueError, "setup-voicevox"):
            Voices(self.path.parent, None).speak(3, "声", 100)
