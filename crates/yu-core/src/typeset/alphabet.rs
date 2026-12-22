//! Unicode mathematical alphabets shared by the Yumark front end and TeX output.
//! A few uppercase Fraktur letters precede the mathematical alphanumeric block.
pub const SCRIPT: &str = "𝒜ℬ𝒞𝒟ℰℱ𝒢ℋℐ𝒥𝒦ℒℳ𝒩𝒪𝒫𝒬ℛ𝒮𝒯𝒰𝒱𝒲𝒳𝒴𝒵";
const FRAKTUR: &str = "𝔄𝔅ℭ𝔇𝔈𝔉𝔊ℌℑ𝔍𝔎𝔏𝔐𝔑𝔒𝔓𝔔ℜ𝔖𝔗𝔘𝔙𝔚𝔛𝔜ℨ";

pub fn styled(name: &str, c: u8) -> Option<char> {
    let (start, base) = match (name, c) {
        ("frak", b'A'..=b'Z') => return FRAKTUR.chars().nth(usize::from(c - b'A')),
        ("frak", b'a'..=b'z') => (b'a', '𝔞'),
        ("bold", b'A'..=b'Z') => (b'A', '𝐀'),
        ("bold", b'a'..=b'z') => (b'a', '𝐚'),
        ("bold", b'0'..=b'9') => (b'0', '𝟎'),
        _ => return None,
    };
    char::from_u32(base as u32 + u32::from(c - start))
}

pub fn unstyled(c: char) -> Option<(&'static str, char)> {
    let (name, first, base) = match c {
        '𝙰'..='𝚉' => ("mathtt", '𝙰', 'A'),
        '𝚊'..='𝚣' => ("mathtt", '𝚊', 'a'),
        '𝟶'..='𝟿' => ("mathtt", '𝟶', '0'),
        '𝕒'..='𝕫' => ("mathbb", '𝕒', 'a'),
        '𝟘'..='𝟡' => ("mathbb", '𝟘', '0'),
        '𝔞'..='𝔷' => ("mathfrak", '𝔞', 'a'),
        '𝐀'..='𝐙' => ("mathbf", '𝐀', 'A'),
        '𝐚'..='𝐳' => ("mathbf", '𝐚', 'a'),
        '𝟎'..='𝟗' => ("mathbf", '𝟎', '0'),
        '𝖺'..='𝗓' => ("mathsf", '𝖺', 'a'),
        '𝟢'..='𝟫' => ("mathsf", '𝟢', '0'),
        '𝑨'..='𝒁' => ("boldsymbol", '𝑨', 'A'),
        '𝒂'..='𝒛' => ("boldsymbol", '𝒂', 'a'),
        '𝜭' => return None, // The Greek block has no letter at U+03A2.
        '𝜜'..='𝜴' => ("boldsymbol", '𝜜', 'Α'),
        '𝜶'..='𝝎' => ("boldsymbol", '𝜶', 'α'),
        '𝝐'..='𝝕' => {
            return Some((
                "boldsymbol",
                "ϵϑϰϕϱϖ".chars().nth(c as usize - '𝝐' as usize)?,
            ));
        }
        _ => {
            return Some((
                "mathfrak",
                char::from(b'A' + FRAKTUR.chars().position(|x| x == c)? as u8),
            ));
        }
    };
    Some((
        name,
        char::from_u32(base as u32 + (c as u32 - first as u32))?,
    ))
}

#[cfg(test)]
mod tests {
    #[test]
    fn latin_alphabets_are_invertible() {
        for (name, tex) in [("bold", "mathbf"), ("frak", "mathfrak")] {
            for c in (b'A'..=b'Z')
                .chain(b'a'..=b'z')
                .chain((b'0'..=b'9').filter(|_| name == "bold"))
            {
                let value = super::styled(name, c).unwrap();
                assert_eq!(super::unstyled(value), Some((tex, char::from(c))));
            }
        }
    }
}
