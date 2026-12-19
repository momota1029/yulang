//! Shared readers for the two backends. Dimensions are in 1/1000 em.
pub mod drawing;
pub(super) struct Sketch {
    pub w: i32,
    pub h: i32,
    pub stroke: i32,
    pub lines: Vec<[i32; 4]>,
}

impl Sketch {
    pub fn read(value: &str) -> Result<Self, &'static str> {
        let mut nums = value.split_whitespace().map(|s| s.parse::<i32>());
        let mut num = || {
            nums.next()
                .and_then(Result::ok)
                .ok_or("invalid sketch dimension")
        };
        let (w, h, stroke) = (num()?, num()?, num()?);
        if w <= 0 || h <= 0 || stroke <= 0 {
            return Err("expected positive sketch dimensions");
        }
        let mut lines = Vec::new();
        while let Some(x) = nums.next() {
            let x = x.map_err(|_| "invalid x coordinate")?;
            let mut num = || nums.next().and_then(Result::ok).ok_or("incomplete segment");
            let (y, u, v) = (num()?, num()?, num()?);
            let fits =
                |a: i32, b: i32| i64::from(a.min(b.saturating_sub(a))) * 2 >= i64::from(stroke);
            if !fits(x, w) || !fits(u, w) || !fits(y, h) || !fits(v, h) || (x, y) == (u, v) {
                return Err("empty segment or stroke outside sketch");
            }
            lines.push([x, y, u, v]);
        }
        if lines.is_empty() {
            return Err("empty sketch");
        }
        Ok(Self {
            w,
            h,
            stroke,
            lines,
        })
    }
}

pub(super) fn grid(value: &str) -> Result<Vec<Vec<String>>, &'static str> {
    let (n, body) = value.split_once(' ').ok_or("missing table cells")?;
    let n = n
        .parse::<usize>()
        .ok()
        .filter(|n| *n > 0)
        .ok_or("invalid column count")?;
    let cells: Vec<_> = body.split('\t').collect();
    if !cells.len().is_multiple_of(n) {
        return Err("ragged table");
    }
    Ok(cells
        .chunks(n)
        .map(|row| row.iter().map(|s| s.to_string()).collect())
        .collect())
}
