//! One byte and decoded-pixel budget per native PDF or presentation.
//! The file runner and the in-memory editor supply their own image bytes.
use krilla::{Data, image::Image};
use std::io::Cursor;

const FILE_LIMIT: usize = 16 << 20;
const PIXEL_LIMIT: u64 = 16_777_216;

pub struct Budget {
    bytes: usize,
    pixels: u64,
}

impl Default for Budget {
    fn default() -> Self {
        Self {
            bytes: 64 << 20,
            pixels: 2 * PIXEL_LIMIT,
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
        self.pixels -= u64::from(raster.size.0) * u64::from(raster.size.1);
        Ok(raster)
    }
}

pub struct Raster {
    pub data: Data,
    pub extension: &'static str,
    pub size: (u32, u32),
}

impl Raster {
    fn parse(name: &str, bytes: Vec<u8>, remaining: u64) -> Result<Self, String> {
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
            data: bytes.into(),
            extension,
            size,
        })
    }

    pub fn pdf(self) -> Result<Image, String> {
        match self.extension {
            "png" => Image::from_png(self.data, true),
            _ => Image::from_jpeg(self.data, true),
        }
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
