"""A cue-local clock. BPM is piecewise linear in beats, not seconds."""

import math
from bisect import bisect_right
from fractions import Fraction


def _seconds(beats, a, b):
    """Exact integral of 60 / BPM over a beat interval from a to b."""
    if a == b:
        return 60 * beats / a
    r = (b - a) / a
    return 60 * float(beats) / a * (math.log1p(r) / r)


class Tempo:
    def __init__(self, item, base, length, fps):
        match item:
            case ["tempo", division, list(spans)] if (
                type(division) is int and division > 0 and spans
            ):
                pass
            case _:
                raise ValueError("tempo needs a positive division and nonempty spans")
        self.peak = 0
        self._starts = []
        self._pieces = []
        at = elapsed = Fraction(0)

        def add(end, a, b):
            nonlocal at, elapsed
            if at == end:
                return
            # Preserve the exact base clock even when BPM arrives as e.g. 120.0.
            if a == b == base:
                a = b = base
            self.peak = max(self.peak, a, b)
            self._starts.append(at)
            self._pieces.append((elapsed, a, b, end - at))
            elapsed += _seconds(end - at, a, b)
            at = end

        for span in spans:
            match span:
                case [start, count, duration, list(values)] if (
                    all(type(n) is int for n in (start, count, duration))
                    and start >= 0 and count > 0 and duration > 0
                    and len(values) >= 2
                    and all(type(v) in (int, float) and 1 <= v <= 600 for v in values)
                ):
                    pass
                case _:
                    raise ValueError(
                        "tempo needs a nonnegative start, positive cells and beats, "
                        "and at least two BPM values in 1..600"
                    )
            begin, end = Fraction(start, division), Fraction(start + count, division)
            if begin < at or end > length:
                raise ValueError("tempo spans must be ordered, disjoint and within the score")
            add(begin, base, base)
            step = Fraction(duration, len(values) - 1)
            for a, b in zip(values, values[1:]):
                if at == end:
                    break
                if at + step > end:
                    b = a + (b - a) * float((end - at) / step)
                add(min(end, at + step), a, b)
            add(end, values[-1], values[-1])
        self.end = at
        if at < length:
            self.peak = max(self.peak, base)
        if division > fps * 60 or division * self.peak > fps * 60:
            raise ValueError("tempo division must leave at least one frame per cell")
        # Holds, extended speech and control endpoints may outlast the score.
        self._starts.append(at)
        self._pieces.append((elapsed, base, base, None))

    def seconds(self, beat):
        i = bisect_right(self._starts, beat) - 1
        elapsed, a, b, width = self._pieces[i]
        delta = beat - self._starts[i]
        if not delta:
            return elapsed
        if a != b:
            b = a + (b - a) * float(delta / width)
        return elapsed + _seconds(delta, a, b)
