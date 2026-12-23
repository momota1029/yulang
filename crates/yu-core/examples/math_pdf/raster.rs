//! One byte and decoded-pixel budget per native PDF or presentation.
//! The file runner and the in-memory editor supply their own image bytes.
use krilla::{
    Data,
    geom::Size,
    image::Image,
    pdf::{Pdf, PdfDocument},
    surface::Surface,
};
use std::io::Cursor;
use std::sync::Arc;

const FILE_LIMIT: usize = 16 << 20;
const PIXEL_LIMIT: u64 = 16_777_216;
pub(super) const TOTAL_BYTES: usize = 64 << 20;
pub(super) const TOTAL_PIXELS: u64 = 4 * PIXEL_LIMIT;

pub struct Budget {
    bytes: usize,
    pixels: u64,
}

impl Default for Budget {
    fn default() -> Self {
        Self {
            bytes: TOTAL_BYTES,
            pixels: TOTAL_PIXELS,
        }
    }
}

impl Budget {
    pub fn limit(&self) -> usize {
        FILE_LIMIT.min(self.bytes)
    }

    pub fn decode(&mut self, name: &str, bytes: Vec<u8>) -> Result<Raster, String> {
        if bytes.len() > self.limit() {
            return Err("image byte limit exceeded".into());
        }
        let raster = Raster::parse(name, bytes, self.pixels)?;
        self.bytes -= raster.data.as_ref().len();
        if raster.vector.is_none() {
            self.pixels -= u64::from(raster.size.0) * u64::from(raster.size.1);
        }
        Ok(raster)
    }
}

// A single-page PDF is drawn as a form XObject. No rasterization, font
// substitution, or lookup of external files is needed during PDF export.
pub enum Figure {
    Image(Image),
    Page(PdfDocument, (u32, u32)),
}
impl Figure {
    pub fn size(&self) -> (u32, u32) {
        match self {
            Self::Image(image) => image.size(),
            Self::Page(_, size) => *size,
        }
    }
    pub fn draw(&self, surface: &mut Surface<'_>, size: Size) {
        match self {
            Self::Image(image) => surface.draw_image(image.clone(), size),
            Self::Page(pdf, _) => surface.draw_pdf_page(pdf, size, 0),
        }
    }
}

fn vector(data: &Data) -> Result<(Arc<Pdf>, (u32, u32)), String> {
    let pdf = Pdf::new(Arc::new(data.clone())).map_err(|_| "invalid PDF figure")?;
    let [page] = pdf.pages().as_ref() else {
        return Err("expected a single-page PDF figure".into());
    };
    let (width, height) = page.render_dimensions();
    if ![width, height].iter().all(|v| (1.0..=8192.0).contains(v)) {
        return Err("invalid PDF figure dimensions".into());
    }
    // Normalize to a precise aspect ratio within the same integer range
    // as PNG/JPEG headers. These are not allocated pixels.
    let unit = (8192. / width.max(height)).floor().min(16.);
    let size = (
        (width * unit).round() as u32,
        (height * unit).round() as u32,
    );
    Ok((Arc::new(pdf), size))
}

pub struct Raster {
    pub(super) vector: Option<Arc<Pdf>>,
    pub data: Data,
    pub extension: &'static str,
    pub size: (u32, u32),
}

impl Raster {
    /// Render one embedded page for bitmap-only consumers. PDF export always
    /// uses the original through Figure::Page.
    #[allow(dead_code)] // Editor and PowerPoint only. The standalone PDF example keeps vectors.
    pub fn rasterize_pdf(
        &mut self,
        settings: &hayro::hayro_interpret::InterpreterSettings,
        share: u64,
    ) -> Result<(), String> {
        use hayro::{RenderCache, RenderSettings};
        if let Some(pdf) = self.vector.take() {
            let page = &pdf.pages()[0];
            let (w, h) = page.render_dimensions();
            let scale = 3.0f32
                .min(2048. / w.max(h))
                .min(((share.min(2_250_000) as f32) / (w * h)).sqrt());
            let width = (w * scale).max(1.) as u16;
            let height = (h * scale).max(1.) as u16;
            if u64::from(width) * u64::from(height) > share {
                return Err("image pixel limit exceeded".into());
            }
            let pixmap = hayro::render(
                page,
                &RenderCache::new(),
                settings,
                &RenderSettings {
                    x_scale: f32::from(width) / w,
                    y_scale: f32::from(height) / h,
                    width: Some(width),
                    height: Some(height),
                    ..Default::default()
                },
            );
            self.extension = "png";
            self.data = pixmap
                .into_png()
                .map_err(|e| format!("figure: {e}"))?
                .into();
            // Use the unrounded aspect ratio from the original PDF in fit_image.
        }
        Ok(())
    }

    fn parse(name: &str, bytes: Vec<u8>, remaining: u64) -> Result<Self, String> {
        if name.to_ascii_lowercase().ends_with(".pdf") {
            let data = Data::from(bytes);
            let (pdf, size) = vector(&data)?;
            return Ok(Self {
                vector: Some(pdf),
                data,
                extension: "pdf",
                size,
            });
        }
        // Check dimensions before decoding a frame. The PDF writer passes
        // JPEG through, and PPTX embeds both source formats unchanged.
        let check = |w: u32, h: u32| {
            if !(1..=8192).contains(&w)
                || !(1..=8192).contains(&h)
                || u64::from(w) * u64::from(h) > PIXEL_LIMIT.min(remaining)
            {
                Err("image dimensions exceed the pixel limit")
            } else {
                Ok((w, h))
            }
        };
        let input = Cursor::new(bytes.as_slice());
        let (extension, size) = if name.to_ascii_lowercase().ends_with(".png") {
            let mut decoder = png::Decoder::new(input);
            let header = decoder.read_header_info().map_err(|e| e.to_string())?;
            let size = check(header.width, header.height)?;
            let mut reader = decoder.read_info().map_err(|e| e.to_string())?;
            let len = reader
                .output_buffer_size()
                .ok_or("invalid PNG dimensions")?;
            reader
                .next_frame(&mut vec![0; len])
                .map_err(|e| e.to_string())?;
            reader.finish().map_err(|e| e.to_string())?;
            ("png", size)
        } else {
            let mut decoder = zune_jpeg::JpegDecoder::new(input);
            decoder.decode_headers().map_err(|e| e.to_string())?;
            let info = decoder.info().ok_or("invalid JPEG dimensions")?;
            let size = check(info.width.into(), info.height.into())?;
            decoder.decode().map_err(|e| e.to_string())?;
            ("jpeg", size)
        };
        Ok(Self {
            vector: None,
            data: bytes.into(),
            extension,
            size,
        })
    }

    pub fn pdf(self) -> Result<Figure, String> {
        if let Some(page) = self.vector {
            return Ok(Figure::Page(PdfDocument::new(page), self.size));
        }
        match self.extension {
            "png" => Image::from_png(self.data, true),
            _ => Image::from_jpeg(self.data, true),
        }
        .map(Figure::Image)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slide_image_checks_dimensions_before_pixels_and_rejects_malformed_files() {
        let mut header = Vec::new();
        png::Encoder::new(&mut header, 8193, 1)
            .write_header()
            .unwrap();
        assert!(
            matches!(Raster::parse("bad.png", header, PIXEL_LIMIT), Err(msg) if msg.contains("pixel limit"))
        );
        let mut png = Vec::new();
        png::Encoder::new(&mut png, 2, 1)
            .write_header()
            .unwrap()
            .write_image_data(&[0, 255])
            .unwrap();
        assert!(Raster::parse("a.PNG", png.clone(), 1).is_err());
        assert!(Raster::parse("a.jpg", png.clone(), PIXEL_LIMIT).is_err());
        png.truncate(png.len() / 2);
        assert!(Raster::parse("a.png", png, PIXEL_LIMIT).is_err());
    }
}
