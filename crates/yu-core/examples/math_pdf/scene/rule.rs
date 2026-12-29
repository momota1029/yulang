//! A literal TeX rule occupies horizontal space and shares the baseline
//! and colour of its surrounding text. Dimensions in the author API are mm.
use super::{FontPoints, Item, Node, Object, Paragraph, Scene};

#[derive(Clone, Copy)]
pub struct Rule {
    pub width: f64,
    pub height: f64,
    pub raise: f64,
}
impl Rule {
    pub fn read(spec: &str) -> Option<Self> {
        let mut parts = spec.strip_prefix("rule ")?.split_ascii_whitespace();
        let mut mm = || parts.next()?.parse::<f64>().ok();
        let (width, height, raise) = (mm()?, mm()?, mm()?);
        (parts.next().is_none()
            && (0.001..=700.).contains(&width)
            && (0.001..=700.).contains(&height)
            && (-700.0..=700.).contains(&raise))
        .then_some(Self {
            width,
            height,
            raise,
        })
    }

    pub fn tex(self) -> String {
        let lift = if self.raise == 0. {
            String::new()
        } else {
            format!("[{}mm]", self.raise)
        };
        format!("\\rule{lift}{{{}mm}}{{{}mm}}", self.width, self.height)
    }

    pub(super) fn append(
        self,
        scene: &mut Scene,
        p: &mut Paragraph,
        limit: usize,
    ) -> Result<(), &'static str> {
        let mpt = |mm: f64| (mm * 72270. / 25.4).round() as i32;
        let (w, h, lift) = (mpt(self.width), mpt(self.height), mpt(self.raise));
        // Shift a horizontal butt-ended stroke to the rule's centre.
        // All objects use thousandths of the local em. Select one TeX
        // point for this object only, independent of the enclosing face.
        let id = scene.nodes.len();
        scene.nodes.push(Node {
            item: Item::Rule {
                width: w,
                height: h,
                lift,
            },
            leaves: 1,
        });
        scene.charge(id, limit)?;
        let old = p.font_points.replace(FontPoints {
            size: 1.,
            leading: 0.,
        });
        p.styled_object(
            Object {
                id,
                width: w as u32,
                up: (lift + h).max(0) as u32,
                down: (-lift).max(0) as u32,
            },
            Some(72. / 72.27),
        );
        p.font_points = old;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::Rule;
    #[test]
    fn inline_rule_accepts_only_finite_physical_dimensions() {
        assert_eq!(
            Rule::read("rule 0.75 4.2 -0.1").unwrap().tex(),
            r"\rule[-0.1mm]{0.75mm}{4.2mm}"
        );
        for spec in [
            "rule 0 1 0",
            "rule 0.1 NaN 0",
            "rule 1 1 1 extra",
            "rule 1 1 inf",
            "rule 1 1",
        ] {
            assert!(Rule::read(spec).is_none(), "{spec}");
        }
    }
}
