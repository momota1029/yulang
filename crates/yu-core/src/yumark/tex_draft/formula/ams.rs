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
    pub(super) fn annotation(&mut self, name: &str, depth: usize) -> Result<(), String> {
        self.emit(name);
        self.emit("(");
        self.space();
        if !self.consume("{") {
            return Err(format!("invalid argument: \\{name}"));
        }
        self.row(End::Argument, depth + 1)?;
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
