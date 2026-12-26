//! Native PNG assets are prepared by the script worker. A picture only
//! references an immutable decoded image, never a filesystem path.
use std::{
    collections::BTreeMap,
    fs::File,
    io::{Cursor, Read},
    path::Path,
    sync::Arc,
};

use gpui::{Path as Mesh, Pixels, Point, Window, point, rgba};

#[derive(Default)]
pub(super) struct Images {
    loaded: Vec<(String, Arc<Sprite>)>,
    runs: usize,
}

impl Images {
    pub(super) fn load(&mut self, name: &str) -> Result<String, String> {
        if let Some((index, (_, image))) = self
            .loaded
            .iter()
            .enumerate()
            .find(|(_, (key, _))| key == name)
        {
            return Ok(image.reply(index + 1));
        }
        let path = Path::new(name);
        if !path.is_file() {
            return Err(format!("PNG: expected a regular file: {name}"));
        }
        let mut bytes = Vec::new();
        File::open(path)
            .and_then(|file| file.take(FILE_LIMIT + 1).read_to_end(&mut bytes))
            .map_err(|e| format!("PNG: {name}: {e}"))?;
        if bytes.len() as u64 > FILE_LIMIT {
            return Err(format!("PNG: {name}: file exceeds 8 MiB"));
        }
        let image = Sprite::decode(&bytes).map_err(|e| format!("PNG: {name}: {e}"))?;
        let count = image.runs;
        if self.loaded.len() >= 1024 || self.runs + count > 1_048_576 {
            return Err("PNG: too many sprites, load them once before the game loop".into());
        }
        let reply = image.reply(self.loaded.len() + 1);
        self.loaded.push((name.into(), Arc::new(image)));
        self.runs += count;
        Ok(reply)
    }

    pub(super) fn get(&self, id: usize) -> Option<Arc<Sprite>> {
        self.loaded
            .get(id.checked_sub(1)?)
            .map(|(_, image)| image.clone())
    }
}

const FILE_LIMIT: u64 = 8 * 1024 * 1024;

// One path per nontransparent color. Horizontal runs avoid a quad per
// pixel for flat areas. Keep both CPU tessellation and GPUI work bounded.
pub(super) struct Sprite {
    width: u32,
    height: u32,
    layers: BTreeMap<u32, Vec<Run>>,
    runs: usize,
}

struct Run {
    x: u32,
    y: u32,
    end: u32,
}

impl Sprite {
    fn reply(&self, id: usize) -> String {
        format!("{id} {} {}", self.width, self.height)
    }

    pub(super) fn cost(&self) -> (usize, usize) {
        (self.runs, self.layers.len())
    }

    fn decode(bytes: &[u8]) -> Result<Self, String> {
        let mut decoder = png::Decoder::new(Cursor::new(bytes));
        decoder.set_limits(png::Limits {
            bytes: 16 * 1024 * 1024,
        });
        decoder.set_ignore_text_chunk(true);
        decoder.set_ignore_iccp_chunk(true);
        decoder.set_transformations(png::Transformations::normalize_to_color8());
        let (width, height) = decoder
            .read_header_info()
            .map_err(|e| e.to_string())?
            .size();
        if width > 1024 || height > 1024 {
            return Err("sprite dimensions exceed 1024 pixels".into());
        }
        let mut reader = decoder.read_info().map_err(|e| e.to_string())?;
        if reader.info().animation_control.is_some() {
            return Err("expected a static PNG, use animation_frame for a sequence".into());
        }
        let mut pixels = vec![0; reader.output_buffer_size().ok_or("invalid dimensions")?];
        let frame = reader.next_frame(&mut pixels).map_err(|e| e.to_string())?;
        reader.finish().map_err(|e| e.to_string())?;
        let channels = frame.color_type.samples();
        let mut layers = BTreeMap::<u32, Vec<Run>>::new();
        let mut count = 0;
        for (y, row) in pixels.chunks_exact(frame.line_size).enumerate() {
            let mut x = 0;
            while x < row.len() {
                let color = &row[x..x + channels];
                let start = x;
                x += channels;
                while row.get(x..x + channels) == Some(color) {
                    x += channels;
                }
                let pixel = match *color {
                    [g] => [g, g, g, 255],
                    [g, a] => [g, g, g, a],
                    [r, g, b] => [r, g, b, 255],
                    [r, g, b, a] => [r, g, b, a],
                    _ => return Err("unsupported pixel format".into()),
                };
                if pixel[3] == 0 {
                    continue;
                }
                let runs = layers.entry(u32::from_be_bytes(pixel)).or_default();
                runs.push(Run {
                    x: (start / channels) as u32,
                    y: y as u32,
                    end: (x / channels) as u32,
                });
                count += 1;
                if layers.len() > 1024 || count > 32768 {
                    return Err(
                        "use pixel art with at most 1024 colors and 32768 horizontal runs".into(),
                    );
                }
            }
        }
        Ok(Self {
            width,
            height,
            layers,
            runs: count,
        })
    }

    pub(super) fn paint(
        &self,
        [a, b, c, d, tx, ty]: [f32; 6],
        at: impl Fn([f32; 2]) -> Point<Pixels>,
        opacity: f32,
        window: &mut Window,
    ) {
        let project = |x: u32, y: u32| {
            let x = x as f32 - self.width as f32 * 0.5;
            let y = y as f32 - self.height as f32 * 0.5;
            at([tx + a * x + c * y, ty + b * x + d * y])
        };
        let st = point(0., 1.);
        for (&color, runs) in &self.layers {
            let mut mesh = Mesh::new(project(runs[0].x, runs[0].y));
            mesh.vertices.reserve(runs.len() * 6);
            for &Run { x, y, end } in runs {
                let (u, v, w, z) = (
                    project(x, y),
                    project(end, y),
                    project(end, y + 1),
                    project(x, y + 1),
                );
                mesh.push_triangle((u, v, w), (st, st, st));
                mesh.push_triangle((u, w, z), (st, st, st));
            }
            window.paint_path(mesh, rgba(color).opacity(opacity));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn encode(width: u32, height: u32, color: png::ColorType, pixels: &[u8]) -> Vec<u8> {
        let mut bytes = Vec::new();
        let mut encoder = png::Encoder::new(&mut bytes, width, height);
        encoder.set_color(color);
        encoder
            .write_header()
            .unwrap()
            .write_image_data(pixels)
            .unwrap();
        bytes
    }

    #[test]
    fn disjoint_runs_keep_their_positions_and_alpha() {
        let bytes = encode(
            3,
            2,
            png::ColorType::GrayscaleAlpha,
            &[100, 127, 100, 127, 1, 0, 1, 0, 100, 127, 3, 255],
        );
        let sprite = Sprite::decode(&bytes).unwrap();
        assert_eq!((sprite.width, sprite.height), (3, 2));
        assert_eq!(sprite.layers.len(), 2);
        let runs = &sprite.layers[&0x6464647f];
        assert_eq!(runs.len(), 2);
        assert_eq!((runs[0].x, runs[0].end, runs[0].y), (0, 2, 0));
        assert_eq!((runs[1].x, runs[1].end, runs[1].y), (1, 2, 1));
        assert_eq!(sprite.layers[&0x030303ff][0].x, 2);
    }

    #[test]
    fn indexed_palette_expands_transparency_and_keeps_rgb_order() {
        let mut bytes = Vec::new();
        let mut encoder = png::Encoder::new(&mut bytes, 3, 1);
        encoder.set_color(png::ColorType::Indexed);
        encoder.set_palette(vec![240, 103, 12, 40, 35, 70]);
        encoder.set_trns(vec![128, 0]);
        encoder
            .write_header()
            .unwrap()
            .write_image_data(&[0, 1, 0])
            .unwrap();
        let sprite = Sprite::decode(&bytes).unwrap();
        assert_eq!(sprite.layers.len(), 1);
        assert_eq!(sprite.layers[&0xf0670c80].len(), 2);
    }

    #[test]
    fn invalid_and_oversized_images_are_rejected() {
        assert!(Sprite::decode(b"not a png").is_err());
        let bytes = encode(1025, 1, png::ColorType::Grayscale, &[0; 1025]);
        assert!(Sprite::decode(&bytes).is_err());
        let bytes = encode(1, 1, png::ColorType::Rgba, &[100, 100, 100, 1]);
        assert!(Sprite::decode(&bytes[..bytes.len() - 12]).is_err());
    }
}
