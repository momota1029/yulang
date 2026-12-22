use super::{End, Formula, Target, Translation, UNSUPPORTED};

// The caller selects either the single anchor of an equation containing
// aligned, or an unnumbered align*. Leave nested alignments in the source.
pub(in super::super) fn aligned(
    s: &str,
    env: &str,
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
        parameter: false,
        lookup,
        out: Translation::default(),
    };
    loop {
        p.space();
        if p.rest().starts_with(['[', '*']) {
            return Err("unsupported aligned row option".into());
        }
        p.row(End::Aligned, 0)?;
        if p.rest().is_empty() {
            return Ok(p.out);
        }
        if !p.consume(r"\\") {
            return Err("missing end of aligned".into());
        }
        p.emit(" \\\n");
    }
}

impl Formula<'_, '_> {
    // Convert table cells in place so macro-use spans still refer to the
    // original formula. Reject ragged matrices and unsupported row options.
    pub(super) fn grid(&mut self, env: &str, depth: usize) -> Result<(), String> {
        let target = match env {
            "matrix" => "matrix",
            "pmatrix" => "mat",
            "bmatrix" => "bmat",
            "Bmatrix" => "Bmat",
            "vmatrix" => "vmat",
            "Vmatrix" => "Vmat",
            "cases" => "cases",
            _ => return Err(format!("unsupported environment: {env}")),
        };
        if (self.lookup)("end")?.is_some() {
            return Err("shadowed environment end".into());
        }
        let closing = format!(r"\end{{{env}}}");
        self.emit(target);
        self.emit("(");
        let mut width = None;
        loop {
            let mut columns = 1;
            loop {
                self.row(End::Cell, depth + 1)?;
                if !self.consume("&") {
                    break;
                }
                columns += 1;
                self.emit(if env == "cases" { " & " } else { "," });
            }
            if (env == "cases" && columns > 2)
                || (env != "cases" && width.is_some_and(|n| n != columns))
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
            if self.rest().starts_with(['[', '*']) {
                return Err("unsupported table row option".into());
            }
            // A trailing row terminator is allowed by amsmath.
            if self.consume(&closing) {
                self.emit(")");
                return Ok(());
            }
            self.emit(if env == "cases" { ", " } else { "; " });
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
        self.space();
        if !self.consume("{") {
            return Err(format!("invalid argument: \\{name}"));
        }
        self.row(End::Argument, depth + 1)?;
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
        if self.rest().is_empty() || self.rest().starts_with('&') || self.rest().starts_with(r"\\")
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
