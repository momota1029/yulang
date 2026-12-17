//! Emit the numeric inputs of notes/verification/yumark-math-box.yu.
//! This probe measures individual unshaped glyphs in face 0 at default settings.
use std::{env, fs, io};
#[path = "math_pdf/measure.rs"]
#[allow(dead_code)] // Only the PDF consumer needs native glyph IDs and advances.
mod measure;

fn main() -> io::Result<()> {
    let mut args = env::args_os().skip(1);
    let Some(path) = args.next().filter(|_| args.len() == 0) else {
        return Err(io::Error::other("usage: math_metrics FONT"));
    };
    let values = measure::table(&fs::read(path)?, "𝑥+12", false).map_err(io::Error::other)?;
    for value in values.values() {
        println!("{value}");
    }
    Ok(())
}
