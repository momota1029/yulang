//! Horizontal min/goth JFM (pLaTeX). The metric defines both the
//! advance and a pair-specific glue or kern. The virtual font puts
//! ink at an independent offset inside that advance. Units here are
//! fractions of the design size, while the PDF face is scaled by ZW.
use super::{Kind, SpaceBox};

pub(super) const ZW: f64 = 0.962216;
const HALF: f64 = 0.458203;
const QUARTER: f64 = 0.229101;
const SIDE: f64 = 0.3042755;
const HANG: f64 = 0.608551;
const SMALL: f64 = 0.107391;

#[derive(Copy, Clone, PartialEq)]
pub(super) enum Cell {
    Full(u8),
    Close,
    Marks,
    Small,
    Narrow,
    Medium,
    Open,
    Western,
    Japanese,
}
use Cell::*;

impl Cell {
    pub(super) fn new(ch: char) -> Self {
        match ch {
            '，' | '．' => Western,
            '、' | '。' => Japanese,
            '゛' | '゜' => Marks,
            'ノ' => Full(4),
            _ if "）〕］｝〉》」』】".contains(ch) => Close,
            _ if "（〔［｛〈《「『【".contains(ch) => Open,
            _ if "ゞ〃々∴♂♀＄￠￡ぁぃぅぇぉっゃゅょゎァィゥェォッャュョヮヵヶ".contains(ch) => {
                Small
            }
            _ if "・：；！´｀‐∥｜‘’".contains(ch) => Narrow,
            _ if "？¨＾ヽゝ“”°′″§".contains(ch) => Medium,
            _ if "うくぐけげすずりテデヤ".contains(ch) => Full(1),
            _ if "アイウオケゲサザソゾチヂツヅトドナフブプミメラリワヲ".contains(ch) => {
                Full(2)
            }
            _ if "クグタダ".contains(ch) => Full(3),
            _ => Full(0),
        }
    }

    pub(super) fn advance(self) -> f64 {
        match self {
            Full(_) => 1.,
            Open | Close | Japanese | Medium => 0.504013 / ZW,
            Marks | Western | Narrow => 0.353665 / ZW,
            Small => 0.747434 / ZW,
        }
    }

    pub(super) fn offset(self, ch: char) -> f32 {
        let inset = match ch {
            '‘' => HANG,
            '“' => HALF,
            '’' | '”' | '°' | '′' | '″' => 0.,
            _ => match self {
                Open => HALF,
                Small => SMALL,
                Narrow => SIDE,
                Medium => QUARTER,
                _ => 0.,
            },
        };
        (-inset / ZW) as f32
    }

    // min10.tfm's classes 7 and 10–12 pull a following punctuation
    // mark back by one to four steps. Zero glue and no glue differ:
    // only an absent entry can fall back to \kanjiskip.
    fn pair(self, next: Self) -> Option<(f64, f64)> {
        let snug = |w: f64| (w, w.min(QUARTER));
        Some(match (self, next) {
            (Full(k @ 1..=4), Western | Japanese) => {
                let kern = [0., 0.048114, 0.096228, 0.144327, 0.192441];
                (-kern[k as usize], 0.)
            }
            (Full(_) | Open | Small, Narrow) => (SIDE, SIDE),
            (Full(_) | Open | Small, Medium) => (QUARTER, QUARTER),
            (Full(_) | Open, Small) => (SMALL, SMALL),
            (Full(_) | Small, Open) => snug(HALF),
            (Open, Open) => (0., 0.),
            (Marks | Western, Full(_)) => snug(HANG),
            (Marks | Western, Western | Marks) => (0., 0.),
            (Marks | Western, Narrow | Medium | Small) => snug(HALF),
            (Marks | Western | Narrow | Medium, Open) => snug(QUARTER),
            (Narrow | Medium, Western | Marks | Narrow | Medium) => (0., 0.),
            (Narrow, Full(_) | Small | Japanese | Close) => (SIDE, SIDE),
            (Medium, Full(_) | Small | Japanese | Close) => (QUARTER, QUARTER),
            (Small, Full(_) | Japanese | Close) => (SMALL, SMALL),
            (Small, Western | Marks) => (0., 0.),
            (Close | Japanese, Full(_) | Small | Open) => snug(HALF),
            (Close | Japanese, Western | Marks | Narrow | Medium) => snug(QUARTER),
            (Close | Japanese, Japanese | Close) => (0., 0.),
            _ => return None,
        })
    }
}

// At a boundary TeX consults type zero for the adjacent character.
// For explicit skips the caller decides which bearings are retained.
pub(super) fn glue(
    prev: Option<Cell>,
    cur: Option<Cell>,
    left: Kind,
    right: Kind,
    before_skip: bool,
    after_skip: bool,
    zw: f64,
) -> Option<SpaceBox> {
    let (a, b) = match (prev, cur) {
        (Some(a), Some(b)) => (a, b),
        (Some(a), None) if matches!(right, Kind::Latin | Kind::Object) || before_skip => {
            (a, Full(0))
        }
        (None, Some(b)) if matches!(left, Kind::Latin | Kind::Object) || after_skip => (Full(0), b),
        _ => return None,
    };
    let (width, shrink) = a.pair(b)?;
    Some(SpaceBox {
        width: zw * width / ZW,
        stretch: 0.,
        shrink: zw * shrink / ZW,
    })
}
