import unittest

import numpy as np
from detect import detect

RATE = 48000


class DetectTests(unittest.TestCase):
    def test_silence_and_short_tracks(self):
        for n in (0, 1, RATE):
            self.assertEqual(detect(np.zeros((n, 2), dtype=np.float32), RATE), [])
        self.assertEqual(detect(np.array([0.8], dtype=np.float32), RATE), [0])
        quiet = np.zeros(RATE, dtype=np.float32)
        quiet[100] = 1e-6
        self.assertEqual(detect(quiet, RATE), [])

    def test_irregular_hits_and_batch_boundary(self):
        # One impulse exactly at the boundary of two successive FFT batches.
        expected = [0, 28741, 61440, 97900]
        mono = np.zeros(3 * RATE, dtype=np.float32)
        mono[expected] = 0.6
        stereo = np.column_stack([mono, -mono])
        for track in (mono, mono[:, None], stereo):
            hits = detect(track, RATE)
            np.testing.assert_allclose(hits, expected, atol=RATE / 100)

    def test_nearby_attacks_keep_the_stronger_one(self):
        track = np.zeros(RATE, dtype=np.float32)
        track[[10000, 14800]] = [0.25, 0.9]
        np.testing.assert_allclose(detect(track, RATE), [14800], atol=RATE / 100)
        hits = detect(track, RATE, gap_ms=80)
        np.testing.assert_allclose(hits, [10000, 14800], atol=RATE / 100)

    def test_sensitivity_and_sustained_signal(self):
        track = np.zeros(RATE, dtype=np.float32)
        track[[10000, 30000]] = [0.8, 0.06]
        self.assertEqual(len(detect(track, RATE, sensitivity=10)), 1)
        self.assertEqual(len(detect(track, RATE, sensitivity=100)), 2)
        track.fill(0)
        track[12000:36000] = 0.5
        np.testing.assert_allclose(detect(track, RATE), [12000], atol=RATE / 100)
