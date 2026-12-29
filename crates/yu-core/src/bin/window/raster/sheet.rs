//! A sheet request creates ordinary image handles. Frames never need the
//! source path, a crop rectangle or a second decoding pass.
use super::{Images, RUN_LIMIT, Run, SPRITE_LIMIT, Sprite, TOO_MANY_SPRITES};

impl Images {
    pub(in crate::window) fn sheet(&mut self, args: &str) -> Result<String, String> {
        const INVALID: &str = "PNG: expected sprite id, cell width and cell height";
        let mut fields = args.split(' ');
        let mut number = || {
            fields
                .next()
                .filter(|s| s.bytes().all(|b| b.is_ascii_digit()))
                .and_then(|s| s.parse::<u32>().ok())
                .filter(|&n| n > 0)
                .ok_or(INVALID)
        };
        let key @ (id, width, height) = (number()? as usize, number()?, number()?);
        if fields.next().is_some() {
            return Err(INVALID.into());
        }
        if let Some(reply) = self.sheets.get(&key) {
            return Ok(reply.clone());
        }
        let source = self.get(id).ok_or("PNG: unknown sprite identifier")?;
        if width == source.width && height == source.height {
            return Ok(id.to_string());
        }
        // Check the entire split before assigning any new identifier.
        let cells = source.split(
            width,
            height,
            SPRITE_LIMIT - self.loaded.len(),
            RUN_LIMIT - self.runs,
        )?;
        let ids: Vec<_> = cells
            .into_iter()
            .map(|cell| self.register(cell).to_string())
            .collect();
        let reply = ids.join(" ");
        self.sheets.insert(key, reply.clone());
        Ok(reply)
    }
}

impl Sprite {
    fn split(
        &self,
        width: u32,
        height: u32,
        available: usize,
        mut remaining_runs: usize,
    ) -> Result<Vec<Self>, &'static str> {
        if !self.width.is_multiple_of(width) || !self.height.is_multiple_of(height) {
            return Err("PNG: cell dimensions must divide the sprite exactly");
        }
        let columns = self.width / width;
        let count = (columns * (self.height / height)) as usize;
        if count > available {
            return Err(TOO_MANY_SPRITES);
        }
        let mut cells: Vec<_> = (0..count)
            .map(|_| Self {
                width,
                height,
                layers: Default::default(),
                runs: 0,
            })
            .collect();
        // Clip each half-open run at every column boundary it crosses.
        for (&color, runs) in &self.layers {
            for &Run { x, y, end } in runs {
                let row = (y / height) * columns;
                let mut left = x;
                while left < end {
                    remaining_runs = remaining_runs.checked_sub(1).ok_or(TOO_MANY_SPRITES)?;
                    let column = left / width;
                    let origin = column * width;
                    let right = end.min(origin + width);
                    let cell = &mut cells[(row + column) as usize];
                    cell.layers.entry(color).or_default().push(Run {
                        x: left - origin,
                        y: y % height,
                        end: right - origin,
                    });
                    cell.runs += 1;
                    left = right;
                }
            }
        }
        Ok(cells)
    }
}
