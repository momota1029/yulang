//! Native tools use the same three files as the two preview bundles.
use std::{env, path::PathBuf, process::Command};

pub const MATH: &str = "latinmodern-math.otf";
pub const BODY: [&str; 2] = ["HaranoAjiMincho-Regular.otf", "HaranoAjiGothic-Medium.otf"];

pub fn locate(name: &str) -> Result<PathBuf, String> {
    if let Some(directory) = env::var_os("YUMARK_FONTS").filter(|d| !d.is_empty()) {
        let path = PathBuf::from(directory).join(name);
        return path
            .is_file()
            .then_some(path)
            .ok_or_else(|| format!("missing {name} in YUMARK_FONTS"));
    }
    if let Ok(executable) = env::current_exe()
        && let Some(prefix) = executable.parent().and_then(|bin| bin.parent())
    {
        let path = prefix.join("share/yulang/fonts").join(name);
        if path.is_file() {
            return Ok(path);
        }
    }
    let out = Command::new("kpsewhich").arg(name).output();
    if let Ok(output) = out
        && output.status.success()
        && let Ok(file) = String::from_utf8(output.stdout)
    {
        let path = PathBuf::from(file.trim_end());
        if path.is_file() {
            return Ok(path);
        }
    }
    Err(format!(
        "cannot locate {name} (set YUMARK_FONTS, put fonts in <prefix>/share/yulang/fonts or install kpsewhich and the font)"
    ))
}

// A formula may also need glyphs absent from its spelling (italic
// identifiers, fences, the radical, and the base characters of accents).
pub const SYMBOLS: &str = concat!(
    "𝑎𝑏𝑐𝑑𝑒𝑓𝑔ℎ𝑖𝑗𝑘𝑙𝑚𝑛𝑜𝑝𝑞𝑟𝑠𝑡𝑢𝑣𝑤𝑥𝑦𝑧",
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789",
    "+−=√()[]{}|‖.,;:!?/×÷⋅±∓∗∘≤≥<>≠≈∼≡∈∉⊂⊃⊆⊇∩∪∅∀∃∧∨¬",
    "→←↔⇒⇐⇔∑∫∏∞∂∇⋯…⋮⋱⏞⏟ℕℤℚℝℂ",
    "αβγδεζηθικλμνξοπρστυφχψωΓΔΘΛΞΠΣΥΦΨΩ"
);
