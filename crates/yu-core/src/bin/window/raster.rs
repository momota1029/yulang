//! Native PNG assets are prepared by the script worker. A picture only
//! references an immutable decoded image, never a filesystem path.
mod sheet;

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
    loaded: Vec<Arc<Sprite>>,
    files: BTreeMap<String, usize>,
    sheets: BTreeMap<(usize, u32, u32), String>,
    runs: usize,
}

impl Images {
    pub(super) fn load(&mut self, name: &str) -> Result<String, String> {
        if let Some(&id) = self.files.get(name) {
            return Ok(self.loaded[id - 1].reply(id));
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
        if self.loaded.len() >= SPRITE_LIMIT || self.runs + image.runs > RUN_LIMIT {
            return Err(TOO_MANY_SPRITES.into());
        }
        let id = self.register(image);
        self.files.insert(name.into(), id);
        Ok(self.loaded[id - 1].reply(id))
    }

    pub(super) fn get(&self, id: usize) -> Option<Arc<Sprite>> {
        self.loaded.get(id.checked_sub(1)?).cloned()
    }

    fn register(&mut self, image: Sprite) -> usize {
        self.runs += image.runs;
        self.loaded.push(Arc::new(image));
        self.loaded.len()
    }
}

const FILE_LIMIT: u64 = 8 * 1024 * 1024;
const SPRITE_LIMIT: usize = 1024;
const RUN_LIMIT: usize = 1_048_576;
const TOO_MANY_SPRITES: &str = "PNG: too many sprites, load them once before the game loop";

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

    #[test]
    fn sheet_cells_clip_runs_in_row_order_and_keep_transparent_cells() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("sheet.png");
        // One run crosses three cells. Only the middle cell on the second
        // row has a pixel, at its local bottom right.
        let mut pixels = [0; 6 * 4 * 2];
        for index in 7..11 {
            pixels[index * 2..index * 2 + 2].copy_from_slice(&[100, 127]);
        }
        pixels[42..44].copy_from_slice(&[200, 255]);
        let bytes = encode(6, 4, png::ColorType::GrayscaleAlpha, &pixels);
        std::fs::write(&path, bytes).unwrap();
        let mut images = Images::default();
        let name = path.to_str().unwrap();
        assert_eq!(images.load(name).unwrap(), "1 6 4");
        std::fs::remove_file(&path).unwrap();
        assert_eq!(images.sheet("1 2 2").unwrap(), "2 3 4 5 6 7");
        for (id, color, start, end) in [
            (2, 0x6464647f, 1, 2),
            (3, 0x6464647f, 0, 2),
            (4, 0x6464647f, 0, 1),
            (6, 0xc8c8c8ff, 1, 2),
        ] {
            let cell = images.get(id).unwrap();
            assert_eq!((cell.width, cell.height), (2, 2));
            assert_eq!(cell.cost(), (1, 1));
            let run = &cell.layers[&color][0];
            assert_eq!((run.x, run.y, run.end), (start, 1, end));
        }
        assert_eq!(images.get(5).unwrap().cost(), (0, 0));
        assert_eq!(images.get(7).unwrap().cost(), (0, 0));
        assert_eq!(images.sheet("3 1 2").unwrap(), "8 9");
        assert_eq!(images.get(9).unwrap().cost(), (1, 1));
        assert_eq!(images.sheet("1 2 2").unwrap(), "2 3 4 5 6 7");
        assert_eq!(images.sheet("6 2 2").unwrap(), "6");
        assert_eq!(images.load(name).unwrap(), "1 6 4");
        assert_eq!((images.loaded.len(), images.runs), (9, 8));
    }

    #[test]
    fn invalid_or_over_budget_sheets_leave_the_registry_unchanged() {
        let bytes = encode(1024, 1, png::ColorType::Grayscale, &[0; 1024]);
        let mut images = Images::default();
        images.register(Sprite::decode(&bytes).unwrap());
        for args in [
            "", "0 1 1", "2 1 1", "1 0 1", "1 1 0", "1 2", "1 2 1 3", "1 2.0 1", "1 2 -1", "1 3 1",
            "1 1 2", "1 1 1",
        ] {
            assert!(images.sheet(args).is_err(), "{args}");
        }
        assert_eq!((images.loaded.len(), images.runs), (1, 1));
        images.runs = RUN_LIMIT - 1;
        assert!(images.sheet("1 512 1").is_err());
        assert_eq!((images.loaded.len(), images.runs), (1, RUN_LIMIT - 1));
        images.runs = RUN_LIMIT - 2;
        assert_eq!(images.sheet("1 512 1").unwrap(), "2 3");
        assert_eq!(images.runs, RUN_LIMIT);
        assert_eq!(images.sheet("1 512 1").unwrap(), "2 3");
    }
}
