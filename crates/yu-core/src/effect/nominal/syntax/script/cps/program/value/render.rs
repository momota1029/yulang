//! Keep display, quoted constructor arguments and Debug distinct.
//! Parentheses belong to the constructor tree, never to a search for
//! spaces in the formatted text. Unary chains are walked iteratively.
use super::*;
use crate::effect::nominal::syntax::script::text::{CHAR, PATH};
use crate::recursive::branch::format::Kind;
use smallvec::SmallVec;
use std::fmt::Write;

impl V {
    pub(in super::super) fn show(&self, out: &mut String) -> Run<()> {
        self.render(out, Rendering::Display)
    }

    pub(in super::super) fn display(self, spec: Option<&Format>) -> Run<Self> {
        if spec.is_none() {
            match &self {
                Self::Small(n) => return Ok(Self::capture(itoa::Buffer::new().format(*n))),
                Self::ShortText(_) | Self::Joined(_) => return Ok(self),
                _ => (),
            }
        }
        let mut s = String::new();
        if let Some(spec) = spec {
            if spec.kind == Kind::Debug
                && spec
                    == &(Format {
                        kind: Kind::Debug,
                        ..Default::default()
                    })
            {
                self.render(&mut s, Rendering::Debug)?;
            } else {
                return Ok(Self::pack(spec.render(&self.scalar()?).ok_or(Invalid)?));
            }
        } else {
            self.show(&mut s)?;
        }
        Ok(Self::pack(Value::Text(s.into())))
    }

    fn shown(&self) -> &V {
        let mut v = self;
        while let Self::Struct(data, _) = v
            && let Some(i) = data.layout.debug_via
        {
            v = &data.fields[i];
        }
        v
    }

    fn render(&self, out: &mut String, mode: Rendering) -> Run<()> {
        let arg = if mode == Rendering::Debug {
            mode
        } else {
            Rendering::Argument
        };
        match self.shown() {
            Self::Small(i) => out.push_str(itoa::Buffer::new().format(*i)),
            Self::Float(bits) => write!(out, "{}", Value::Float(*bits)).map_err(|_| Invalid)?,
            Self::Bit(v) => out.push_str(if *v { "true" } else { "false" }),
            x @ (Self::ShortText(_) | Self::Joined(_)) if mode == Rendering::Display => {
                out.push_str(x.text()?)
            }
            x if mode != Rendering::Display
                && let Ok(t) = x.text() =>
            {
                write!(out, "{t:?}").map_err(|_| Invalid)?;
            }
            Self::Dense(x) => x.render(out)?,
            Self::Scalar(x) => write!(out, "{x}").map_err(|_| Invalid)?,
            Self::Unit => out.push_str("()"),
            x if matches!(x, Self::Tuple(..)) || x.is_list() => {
                let tuple = matches!(x, Self::Tuple(..));
                out.push(if tuple { '(' } else { '[' });
                let n = x.len()?;
                for i in 0..n {
                    if i != 0 {
                        out.push_str(", ");
                    }
                    x.at(i)?.render(out, mode)?;
                }
                if tuple && n == 1 {
                    out.push(',');
                }
                out.push(if tuple { ')' } else { ']' });
            }
            Self::Record(fields, _) => {
                out.push('{');
                for (i, (key, v)) in fields.iter().enumerate() {
                    if i != 0 {
                        out.push_str(", ");
                    }
                    out.push_str(key);
                    out.push_str(": ");
                    v.render(out, arg)?;
                }
                out.push('}');
            }
            Self::Struct(data, _)
                if data.layout.name.as_ref() == CHAR && mode == Rendering::Display =>
            {
                self.named_field("text")?.render(out, mode)?;
            }
            value @ Self::Struct(data, _)
                if data.layout.name.as_ref() == PATH && mode != Rendering::Display =>
            {
                let bytes = value.path_data()?;
                Self::native(
                    crate::recursive::branch::primitive::Op::DecodeLossy,
                    std::slice::from_ref(bytes),
                )?
                .render(out, mode)?;
            }
            Self::Struct(data, _) => {
                let l = &data.layout;
                out.push_str(l.name.rsplit("::").next().ok_or(Invalid)?);
                out.push_str(if l.positional { "(" } else { " { " });
                for (i, x) in data.fields.iter().enumerate() {
                    if i != 0 {
                        out.push_str(", ");
                    }
                    if !l.positional {
                        out.push_str(&l.keys[i]);
                        out.push_str(": ");
                    }
                    x.render(out, mode)?;
                }
                out.push_str(if l.positional {
                    ")"
                } else if data.fields.is_empty() {
                    "}"
                } else {
                    " }"
                });
            }
            Self::Range(span) => {
                let span = span.exact();
                out.push_str("within (");
                if span.exclude {
                    write!(out, "excluded {}, ", &span.first - 1)
                } else {
                    write!(out, "included {}, ", span.first)
                }
                .map_err(|_| Invalid)?;
                if let Some(end) = &span.end {
                    let limit = if span.inclusive {
                        "included"
                    } else {
                        "excluded"
                    };
                    write!(out, "{limit} {end})").map_err(|_| Invalid)?;
                } else {
                    out.push_str("unbounded)");
                }
            }
            Self::Variant(tag, _) if tag.1.is_none() => out.push_str(tag.0.spelling(arg)),
            x @ (Self::Variant(..) | Self::Node(_) | Self::WideNode(_)) => {
                x.constructor(out, arg)?
            }
            Self::Closure(..) | Self::Function(_) | Self::Partial(_)
                if mode == Rendering::Debug =>
            {
                out.push_str("<closure>")
            }
            _ => return Err(Invalid),
        }
        Ok(())
    }

    fn spaced(&self) -> bool {
        let mut value = self.shown();
        let mut odd = false;
        while let Self::Variant(tag, _) = value
            && let Some(x) = &tag.1
        {
            odd = !odd;
            if tag.0.grants.len() > 1
                && let Self::Tuple(fields, _) = x
            {
                return odd ^ fields.iter().any(Self::spaced);
            }
            value = x.shown();
        }
        if let Some((_, fields)) = value.node_parts() {
            return !odd ^ fields.iter().any(Self::spaced);
        }
        odd ^ match value {
            Self::Struct(data, _) => !data.layout.positional && data.layout.name.as_ref() != PATH,
            Self::Range(_) | Self::Dense(_) => true,
            _ => false,
        }
    }

    fn constructor(&self, out: &mut String, mode: Rendering) -> Run<()> {
        let mut names = SmallVec::<[&str; 4]>::new();
        let mut core = self;
        let mut columns = None;
        let mut named = None;
        while let Self::Variant(tag, _) = core
            && let Some(x) = &tag.1
        {
            names.push(tag.0.spelling(mode));
            core = x.shown();
            if !tag.0.named.is_empty() {
                let Self::Record(fields, _) = core else {
                    return Err(Invalid);
                };
                named = Some((&tag.0.named, fields));
                break;
            }
            if tag.0.grants.len() > 1 {
                let Self::Tuple(fields, _) = core else {
                    return Err(Invalid);
                };
                columns = Some(fields.as_slice());
                break;
            }
        }
        if let Some((tag, fields)) = core.node_parts() {
            names.push(tag.spelling(mode));
            columns = Some(fields);
        }
        let grouped =
            columns.map_or_else(|| core.spaced(), |fields| fields.iter().any(Self::spaced));
        let mut closing = 0;
        for (i, name) in names.iter().enumerate() {
            out.push_str(name);
            if grouped ^ !(names.len() - 1 - i).is_multiple_of(2) {
                closing += 1;
                out.push('(');
            } else {
                out.push(' ');
            }
        }
        if let Some((order, fields)) = named {
            out.push('{');
            for (i, (key, _)) in order.iter().enumerate() {
                if i != 0 {
                    out.push_str(", ")
                }
                out.push_str(key);
                out.push_str(": ");
                fields.get(key).ok_or(Invalid)?.render(out, mode)?;
            }
            out.push('}');
        } else if let Some(fields) = columns {
            for (i, x) in fields.iter().enumerate() {
                if i > 0 {
                    out.push_str(if grouped { ", " } else { " " });
                }
                x.render(out, mode)?;
            }
        } else {
            core.render(out, mode)?;
        }
        for _ in 0..closing {
            out.push(')');
        }
        Ok(())
    }
}

impl Tag {
    fn spelling(&self, mode: Rendering) -> &str {
        if mode == Rendering::Debug {
            // Bundled enums print their declared name. Qualified keys still
            // distinguish them from an unrelated local enum during matching.
            if self.error.is_none() {
                return self
                    .name
                    .strip_prefix("std::io::file::")
                    .unwrap_or(&self.name);
            }
            &self.name
        } else {
            self.name.rsplit("::").next().unwrap()
        }
    }
}
