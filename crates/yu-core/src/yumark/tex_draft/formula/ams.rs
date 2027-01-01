use super::{End, Formula, Target, Translation, UNSUPPORTED};
use yu_syntax::yumark_array;

// The caller selects either the single anchor of an equation containing
// aligned, or an unnumbered align*. Leave nested alignments in the source.
pub(in super::super) fn aligned(
    s: &str,
    env: &str,
    labels: &super::super::Labels<'_>,
    lookup: &mut dyn FnMut(&str) -> Result<Option<Target>, String>,
) -> Result<Translation, String> {
    if s.len() > 4096 {
        return Err("math limit".into());
    }
    if lookup("begin")?.is_some() || lookup("end")?.is_some() {
        return Err("shadowed aligned environment".into());
    }
    // The opening stays in s so offsets refer to the original formula.
    let opening = format!(r"\begin{{{env}}}");
    let closing = format!(r"\end{{{env}}}");
    let s = s
        .strip_suffix(&closing)
        .filter(|s| s.starts_with(&opening))
        .ok_or("expected a complete alignment")?;
    let mut p = Formula {
        s,
        at: opening.len(),
        tall_operators: 0,
        parameter: false,
        labels,
        lookup,
        out: Translation {
            grouped_alignment: env == "aligned",
            ..Translation::default()
        },
    };
    loop {
        p.space();
        if p.rest().starts_with(['[', '*']) {
            return Err("unsupported aligned row option".into());
        }
        let start = p.out.text.len();
        p.row(End::Aligned, 0)?;
        // A missing cell is valid. A row of tabs alone has no math
        // and would fail only when exporting the generated manuscript.
        if p.out.text[start..]
            .chars()
            .all(|c| c == '&' || c.is_whitespace())
        {
            return Err("empty equation row".into());
        }
        if p.rest().is_empty() {
            return Ok(p.out);
        }
        if !p.consume(r"\\") {
            return Err("missing end of aligned".into());
        }
        if p.out.grouped_alignment {
            p.space();
            if p.rest().is_empty() {
                return Ok(p.out);
            }
        }
        p.emit(" \\\n");
    }
}

impl Formula<'_, '_> {
    fn row_gap(&mut self) -> Result<Option<yumark_array::Gap>, String> {
        self.space();
        if !self.consume("[") {
            return Ok(None);
        }
        let (gap, _) = self.rest().split_once(']').ok_or("missing row gap")?;
        let extra = yumark_array::Gap::parse(gap, true).ok_or("unsupported array gap")?;
        self.at += gap.len() + 1;
        self.space();
        Ok((extra.value != 0).then_some(extra))
    }

    fn array_rule(&mut self) -> Result<(), String> {
        self.space();
        if self.consume(r"\hline") {
            if (self.lookup)("hline")?.is_some() || self.rest().starts_with(char::is_alphabetic) {
                return Err("unsupported array rule".into());
            }
            self.emit("; hline");
            self.space();
        }
        Ok(())
    }

    pub(super) fn tabular_math(&mut self, depth: usize) -> Result<(), String> {
        if !self.consume("{") {
            return Err("missing array specification".into());
        }
        let mut spec = String::new();
        loop {
            self.space();
            if self.consume("}") {
                break;
            }
            if self.consume("@{}") {
                spec.push('@');
            } else if let Some(b @ (b'l' | b'c' | b'r' | b'|')) = self.rest().bytes().next() {
                self.at += 1;
                spec.push(b as char);
            } else {
                return Err("unsupported array specification".into());
            }
        }
        let count = yumark_array::columns(&spec).ok_or("unsupported array specification")?;
        self.emit(&format!("array(\"{spec}\""));
        self.array_rule()?;
        loop {
            self.emit("; ");
            let mut nonempty = false;
            let mut j = 0;
            while j < count {
                if j > 0 {
                    if !self.consume("&") {
                        return Err("missing array cell".into());
                    }
                    self.emit(" & ");
                }
                self.space();
                if self.consume(r"\multicolumn") {
                    if (self.lookup)("multicolumn")?.is_some() {
                        return Err("shadowed array command".into());
                    }
                    self.space();
                    let (number, _) = self
                        .rest()
                        .strip_prefix('{')
                        .and_then(|s| s.split_once('}'))
                        .ok_or("missing column span")?;
                    let span = yumark_array::span(number.trim())
                        .filter(|s| j + s <= count)
                        .ok_or("invalid column span")?;
                    self.at += number.len() + 2;
                    self.space();
                    if !self.consume("{c}") {
                        return Err("unsupported spanning cell alignment".into());
                    }
                    self.space();
                    if !self.consume("{") {
                        return Err("missing spanning cell".into());
                    }
                    self.emit(&format!("colspan({span}; "));
                    self.row(End::Argument, depth + 1)?;
                    self.emit(")");
                    self.space();
                    nonempty = true;
                    j += span;
                    continue;
                } else if !self.rest().starts_with('&')
                    && !self.rest().starts_with(r"\\")
                    && !self.rest().starts_with(r"\end{")
                {
                    self.row(End::ArrayCell, depth + 1)?;
                    nonempty = true;
                }
                j += 1;
            }
            if !nonempty {
                return Err("empty array row".into());
            }
            if self.consume(r"\end{array}") {
                break;
            }
            if !self.consume(r"\\") {
                return Err("unexpected array cell".into());
            }
            if let Some(extra) = self.row_gap()? {
                self.emit(&format!("; rowgap({})", extra.length(false)));
            }
            self.array_rule()?;
            if self.consume(r"\end{array}") {
                break;
            }
        }
        self.emit(")");
        Ok(())
    }

    // Convert table cells in place so macro-use spans still refer to the
    // original formula. Reject ragged matrices and unsupported row options.
    pub(super) fn grid(&mut self, env: &str, depth: usize) -> Result<(), String> {
        if matches!(env, "aligned" | "gathered") && self.rest().trim_start().starts_with('[') {
            // The optional alignment position is metadata, not a
            // bracketed expression in the first cell.
            return Err("unsupported aligned row option".into());
        }
        // mathtools puts scalable delimiters around the same small
        // alignment. Keep the wrapper outside the row parser so that
        // separator handling and the source spans of cells are shared.
        if let Some(fence) = env.strip_suffix("smallmatrix") {
            let (left, right) = match fence {
                "" => ("", ""),
                "p" => ("lr((", "))"),
                "b" => ("lr([", "])"),
                "B" => ("lr(brace.l ", " brace.r)"),
                "v" => ("lr(| ", " |)"),
                "V" => ("lr(|| ", " ||)"),
                _ => return Err(format!("unsupported environment: {env}")),
            };
            self.emit(left);
            self.grid_rows(env, "smallmatrix", depth)?;
            self.emit(right);
            return Ok(());
        }
        let target = match env {
            "matrix" => "matrix",
            "pmatrix" => "mat",
            "bmatrix" => "bmat",
            "Bmatrix" => "Bmat",
            "vmatrix" => "vmat",
            "Vmatrix" => "Vmat",
            "cases" => "cases",
            "gathered" => "gathered",
            "aligned" => "aligned",
            "split"
                if self.s.trim().starts_with(r"\begin{split}")
                    && self.s.trim().ends_with(r"\end{split}")
                    && !self.parameter
                    && self.out.text.is_empty() =>
            {
                "split"
            }
            "split" => "aligned",
            "rcases" => "rcases",
            _ => return Err(format!("unsupported environment: {env}")),
        };
        self.grid_rows(env, target, depth)
    }

    pub(super) fn grid_rows(
        &mut self,
        env: &str,
        target: &str,
        depth: usize,
    ) -> Result<(), String> {
        if (self.lookup)("end")?.is_some() {
            return Err("shadowed environment end".into());
        }
        let closing = format!(r"\end{{{env}}}");
        self.emit(target);
        self.emit("(");
        let mut width = None;
        let aligned = matches!(target, "aligned" | "split" | "rcases");
        loop {
            let mut columns = 1;
            loop {
                self.space();
                let continuation = matches!(target, "aligned" | "split")
                    && columns == 1
                    && self.rest().starts_with('&');
                if !continuation {
                    self.row(
                        if aligned || target == "gathered" {
                            End::ArrayCell
                        } else {
                            End::Cell
                        },
                        depth + 1,
                    )?;
                }
                if !self.consume("&") {
                    break;
                }
                columns += 1;
                self.emit(if continuation {
                    "& "
                } else if env == "cases" || aligned {
                    " & "
                } else {
                    ","
                });
            }
            if (matches!(env, "cases" | "rcases" | "split") && columns > 2)
                || (target == "aligned" && columns != 2)
                || (matches!(env, "array" | "gathered") && columns != 1)
                || (!matches!(target, "cases" | "split") && width.is_some_and(|n| n != columns))
            {
                return Err(format!("unsupported columns: {env}"));
            }
            width = Some(columns);
            if self.consume(&closing) {
                self.emit(")");
                return Ok(());
            }
            if !self.consume(r"\\") {
                return Err(format!("missing end of {env}"));
            }
            self.space();
            let gap = if matches!(target, "cases" | "aligned" | "split" | "gathered") {
                self.row_gap()?
            } else {
                None
            };
            if self.rest().starts_with(['[', '*']) {
                return Err("unsupported table row option".into());
            }
            // A trailing row terminator is allowed by amsmath.
            if self.consume(&closing) {
                if gap.is_some() {
                    return Err("missing row after row gap".into());
                }
                self.emit(")");
                return Ok(());
            }
            let sep = if env == "cases" { ", " } else { "; " };
            self.emit(sep);
            if let Some(extra) = gap {
                self.emit(&format!("rowgap({}){sep}", extra.length(false)));
            }
        }
    }

    pub(super) fn annotation(&mut self, name: &str, depth: usize) -> Result<(), String> {
        self.emit(name);
        self.emit("(");
        self.space();
        // TeX puts the optional lower note first. Yumark takes the upper
        // note first. Preserve source order in the map and move the ranges
        // in the emitted text with their respective arguments.
        let lower = if matches!(name, "xrightarrow" | "xleftarrow" | "xmapsto") && self.consume("[")
        {
            self.space();
            if self.consume("]") {
                None
            } else {
                let start = self.out.text.len();
                let first = self.out.uses.len();
                self.row(End::ArrowLabel, depth + 1)?;
                Some((
                    start,
                    first..self.out.uses.len(),
                    self.out.text.split_off(start),
                ))
            }
        } else {
            None
        };
        // \xrightarrow[n\to\infty]{} still stretches to fit the lower
        // label. Quote its empty upper argument explicitly in Yumark.
        self.space();
        if lower.is_some()
            && let Some(rest) = self.rest().strip_prefix('{')
            && let Some(tail) = rest.trim_start().strip_prefix('}')
        {
            self.at = self.s.len() - tail.len();
            self.emit(r#""""#);
        } else {
            self.argument(depth + 1, false, &format!("\\{name}"))?;
        }
        if let Some((start, range, text)) = lower {
            if !range.is_empty() && self.out.uses.len() > range.end {
                // Two macro call sequences must stay in source order for
                // map verification. Use an explicit outer lower annotation.
                let upper = self.out.text.split_off(start);
                self.out.text.truncate(start - name.len() - 1);
                self.out.ams.insert("underset");
                self.emit("underset(");
                let site = self.out.text.len();
                for u in &mut self.out.uses[range.clone()] {
                    u.yu_start = site + (u.yu_start - start);
                    u.yu_end = site + (u.yu_end - start);
                }
                self.out.text.push_str(&text);
                self.emit(",");
                self.emit(name);
                self.emit("(");
                let delta = self.out.text.len() - start;
                for u in &mut self.out.uses[range.end..] {
                    u.yu_start += delta;
                    u.yu_end += delta;
                }
                self.out.text.push_str(&upper);
                self.emit(")");
            } else {
                self.emit(",");
                let delta = self.out.text.len() - start;
                for u in &mut self.out.uses[range] {
                    u.yu_start += delta;
                    u.yu_end += delta;
                }
                self.out.text.push_str(&text);
            }
        }
        self.space();
        let marker = match name {
            "underbrace" => "_",
            "overbrace" => "^",
            _ => "",
        };
        if !marker.is_empty() && self.consume(marker) {
            self.emit(",text=");
            self.argument(depth + 1, false, name)?;
        }
        self.emit(")");
        Ok(())
    }

    pub(super) fn alignment_point(&mut self, start: usize) -> Result<(), String> {
        self.space();
        // Keep empty cells between pairs and at the end of an aligned
        // row. The containing group validates the whole row separately.
        if !self.out.grouped_alignment
            && (self.rest().is_empty()
                || self.rest().starts_with('&')
                || self.rest().starts_with(r"\\"))
        {
            return Err(UNSUPPORTED.into());
        }
        if self.out.text.len() > start {
            self.emit(" ");
        }
        self.emit("&");
        Ok(())
    }
}
