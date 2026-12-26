//! One beat clock per cue. Integrate each affine BPM segment only once,
//! then seek to arbitrary beats for note boundaries and control points.
use super::{Beat, MAX_SAMPLES, RATE, TOO_LONG};
use serde::Deserialize;
use serde_json::Value;

struct Segment {
    start: f64,
    seconds: f64,
    bpm: f64,
    slope: f64,
}

impl Segment {
    fn seconds_at(&self, beat: f64) -> f64 {
        let d = beat - self.start;
        let r = d * self.slope / self.bpm;
        let correction = if r == 0.0 { 1.0 } else { r.ln_1p() / r };
        self.seconds + 60.0 * d / self.bpm * correction
    }
}

pub(super) struct Tempo {
    segments: Vec<Segment>,
    boundaries: Vec<f64>,
    pub end: Beat,
    pub division: u32,
    peak: f64,
    base: f64,
}

#[derive(Deserialize)]
struct Span(u64, u64, u64, Vec<f64>);

impl Tempo {
    pub fn read(division: &Value, data: &Value, bpm: u32) -> Result<Self, String> {
        let division = u32::deserialize(division)
            .ok()
            .filter(|&d| d > 0)
            .ok_or("expected a positive tempo division")?;
        let spans = Vec::<Span>::deserialize(data).map_err(|_| "invalid tempo spans")?;
        if spans.is_empty() {
            return Err("expected at least one tempo span".into());
        }
        let base = f64::from(bpm);
        let mut map = Self {
            segments: vec![],
            boundaries: vec![],
            division,
            base,
            peak: 0.0,
            end: Beat::from_integer(0.into()),
        };
        let mut cursor = 0;
        for Span(start, cells, duration, values) in spans {
            if start < cursor || cells == 0 || duration == 0 {
                return Err("expected positive, ordered, non-overlapping tempo spans".into());
            }
            if values.len() < 2 || values.iter().any(|b| !(1.0..=600.0).contains(b)) {
                return Err("tempo needs at least two values in 1..600 bpm".into());
            }
            if start > cursor {
                map.peak = map.peak.max(base);
            }
            cursor = start.checked_add(cells).ok_or(TOO_LONG)?;
            let a = start as f64 / f64::from(division);
            let b = cursor as f64 / f64::from(division);
            if b * (60.0 / 600.0) * f64::from(RATE) > MAX_SAMPLES as f64 + 1.0 {
                return Err(TOO_LONG.into());
            }
            map.boundaries.extend([a, b]);
            let steps = (values.len() - 1) as f64;
            let duration = duration as f64;
            for (i, pair) in values.windows(2).enumerate() {
                let at = a + duration * i as f64 / steps;
                if at >= b {
                    break;
                }
                let slope = (pair[1] - pair[0]) * steps / duration;
                let next = a + duration * (i + 1) as f64 / steps;
                let last = if next <= b {
                    pair[1]
                } else {
                    pair[0] + slope * (b - at)
                };
                map.peak = map.peak.max(pair[0]).max(last);
                map.push(at, pair[0], slope);
            }
            if a + duration < b {
                map.push(a + duration, values[values.len() - 1], 0.0);
            }
            map.push(b, base, 0.0);
        }
        map.end = Beat::new(cursor.into(), division.into());
        Ok(map)
    }

    fn push(&mut self, start: f64, bpm: f64, slope: f64) {
        let seconds = self
            .segments
            .last()
            .map_or(60.0 * start / self.base, |s| s.seconds_at(start));
        self.segments.push(Segment {
            start,
            seconds,
            bpm,
            slope,
        });
    }

    pub fn seconds_at(&self, beat: f64) -> f64 {
        let index = self.segments.partition_point(|s| s.start <= beat);
        if index == 0 {
            60.0 * beat / self.base
        } else {
            self.segments[index - 1].seconds_at(beat)
        }
    }

    pub fn peak(&self, beats: &Beat) -> f64 {
        if beats > &self.end {
            self.peak.max(self.base)
        } else {
            self.peak
        }
    }
}

#[derive(Deserialize)]
struct Curve(String, u64, u64, Vec<f64>);

pub(super) struct Grid<'a> {
    pub tempo: Option<&'a Tempo>,
    pub base: u32,
    pub elapsed: f64,
    pub count: u64,
    pub division: u32,
}

pub(super) struct Setting {
    pub level: i32,
    pub origin: u64,
    pub points: Vec<(f64, f64)>,
}

impl Grid<'_> {
    pub fn setting(
        &self,
        value: &Value,
        min: i32,
        max: i32,
        name: &str,
    ) -> Result<Setting, String> {
        let error = || format!("{name} must be in {min}..{max} or a curve in that range");
        if let Some(n) = value
            .as_i64()
            .filter(|&n| (i64::from(min)..=i64::from(max)).contains(&n))
        {
            return Ok(Setting {
                level: n as i32,
                origin: 0,
                points: vec![],
            });
        }
        let Curve(tag, origin, duration, values) =
            Curve::deserialize(value).map_err(|_| error())?;
        if tag != "curve"
            || origin >= self.count
            || duration == 0
            || values.len() < 2
            || values
                .iter()
                .any(|x| !(f64::from(min)..=f64::from(max)).contains(x))
        {
            return Err(error());
        }
        let points = self.points(origin, duration as f64, &values);
        Ok(Setting {
            level: 0,
            origin,
            points,
        })
    }

    // Sample variable-speed transitions on the same eighth-beat grid as
    // Yulang's curve, keeping the original knots and exact section cuts.
    pub fn points(&self, origin: u64, duration: f64, values: &[f64]) -> Vec<(f64, f64)> {
        let start = origin as f64 / f64::from(self.division);
        let steps = values.len() - 1;
        let mut knots: Vec<f64> = (0..=steps)
            .map(|i| duration * i as f64 / steps as f64)
            .collect();
        if let Some(tempo) = self.tempo {
            // The part's end was checked against MAX_SAMPLES before expanding.
            let end = duration.min((self.count - origin) as f64 / f64::from(self.division));
            knots.retain(|&x| x <= end);
            knots.extend((0..=(8.0 * end).floor() as usize).map(|i| i as f64 / 8.0));
            knots.extend([end, duration]);
            knots.extend(
                tempo
                    .boundaries
                    .iter()
                    .map(|x| x - start)
                    .filter(|&t| t > 0.0 && t < end),
            );
            knots.sort_unstable_by(f64::total_cmp);
            knots.dedup();
        }
        knots
            .into_iter()
            .map(|t| {
                let seconds = match self.tempo {
                    None => 60.0 * (start + t) / f64::from(self.base),
                    Some(map) => map.seconds_at(start + t),
                };
                let x = t / duration * steps as f64;
                let i = (x as usize).min(steps - 1);
                let level = values[i] + (values[i + 1] - values[i]) * (x - i as f64);
                ((self.elapsed + seconds) * f64::from(RATE), level)
            })
            .collect()
    }
}
