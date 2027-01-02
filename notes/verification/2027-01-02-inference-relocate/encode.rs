//! Encode the observed tape with *absolute* addresses. Comparison will
//! predict today's addresses from an earlier tape and today's environment.
use super::*;

#[derive(PartialEq, Eq)]
pub(super) enum Atom {
    Tag(&'static str),
    Number(usize),
    Text(String),
    Literal(Box<Value>),
    Operator(Op),
    Mask(Union),
    Read(usize),
    Write(usize),
    Bound(usize),
    Pc(usize),
}

pub(super) struct Encode<'a> {
    pub(super) out: &'a mut Vec<Atom>,
}

impl Encode<'_> {
    pub(super) fn tag(&mut self, x: &'static str) {
        self.out.push(Atom::Tag(x))
    }
    pub(super) fn num(&mut self, x: usize) {
        self.out.push(Atom::Number(x))
    }
    pub(super) fn bit(&mut self, x: bool) {
        self.tag(if x { "yes" } else { "no" })
    }
    pub(super) fn text(&mut self, x: String) {
        self.out.push(Atom::Text(x))
    }
    pub(super) fn read(&mut self, x: usize) {
        self.out.push(Atom::Read(x))
    }
    pub(super) fn write(&mut self, x: usize) {
        self.out.push(Atom::Write(x))
    }
    pub(super) fn pc(&mut self, x: usize) {
        self.out.push(Atom::Pc(x))
    }
    pub(super) fn bound(&mut self, x: usize) {
        self.out.push(Atom::Bound(x))
    }

    fn expr(&mut self, x: &Expr) -> CheckTape {
        match x {
            Expr::Read(i) => self.read(i.checked_sub(1).ok_or("read-zero")?),
            Expr::Literal(v) => self.out.push(Atom::Literal(Box::new(v.clone()))),
            Expr::Binary(op, a, b) => {
                self.tag("binary");
                self.out.push(Atom::Operator(*op));
                self.expr(a)?;
                self.expr(b)?;
            }
            Expr::Numeric(op, t, a, b) => {
                self.tag("numeric");
                self.out.push(Atom::Operator(*op));
                self.num(*t as usize);
                self.expr(a)?;
                self.expr(b)?;
            }
            Expr::Ascribe(u, a) => {
                self.tag("ascribe");
                self.out.push(Atom::Mask(*u));
                self.expr(a)?;
            }
            Expr::Display(a) => {
                self.tag("display");
                self.expr(a)?;
            }
            Expr::Abort(a) => {
                self.tag("abort");
                self.expr(a)?;
            }
            Expr::Branch(c, a, b) => {
                self.tag("branch");
                self.expr(c)?;
                self.expr(a)?;
                self.expr(b)?;
            }
            Expr::Select(arms, b) => {
                self.tag("select");
                self.num(arms.len());
                for (test, value) in arms {
                    self.expr(test)?;
                    self.expr(value)?;
                }
                self.expr(b)?;
            }
            Expr::Index(span, arg) => {
                self.tag("index");
                self.num(span.count);
                if span.count == 0 {
                    self.num(span.start)
                } else {
                    if span.count > 8192 {
                        return Err("index-size");
                    }
                    for i in
                        span.start..span.start.checked_add(span.count).ok_or("index-overflow")?
                    {
                        self.read(i)
                    }
                }
                self.expr(arg)?;
            }
            Expr::Call(address, arg) => {
                self.tag("module-call");
                self.num(*address);
                self.expr(arg)?;
            }
            Expr::Format(spec, arg) => {
                self.tag("format");
                self.text(format!("{spec:?}"));
                self.expr(arg)?;
            }
            Expr::Capture(_) | Expr::CapturedIndex(..) => return Err("capture"),
            Expr::Make(..) | Expr::Case(..) => return Err("variant"),
            Expr::Action(_) => return Err("action"),
        }
        Ok(())
    }

    fn event(&mut self, x: &Event) -> CheckTape {
        use lists::Writer;
        match x {
            Event::Private => self.tag("private"),
            Event::List { writer, tag } => {
                self.tag("list");
                self.text(format!("{tag:?}"));
                match writer {
                    None => self.tag("none"),
                    Some(Writer::Fixed(t)) => {
                        self.tag("fixed");
                        self.num(*t as usize)
                    }
                    Some(Writer::Build(i)) => {
                        self.tag("build");
                        self.pc(*i)
                    }
                    Some(Writer::View(i)) => {
                        self.tag("view");
                        self.pc(*i)
                    }
                    Some(Writer::EmptyBuild(i)) => {
                        self.tag("empty-build");
                        self.pc(*i)
                    }
                    Some(Writer::EmptyCapture(b)) => {
                        self.tag("empty-capture");
                        self.text(format!("{b:?}"))
                    }
                    Some(Writer::Empty) => self.tag("empty"),
                }
            }
            Event::Write => self.tag("print"),
            Event::Opaque(k) => self.tag(match k {
                Kind::Scalar => "opaque-scalar",
                Kind::List => "opaque-list",
                Kind::Closure => "opaque-closure",
                _ => return Err("opaque-channel"),
            }),
            Event::Pending(_) => return Err("pending"),
            _ => return Err("event"),
        }
        Ok(())
    }

    fn step(&mut self, step: &Step, steps: &[Step]) -> CheckTape {
        match step {
            Step::Eval(i) => {
                self.tag("eval");
                self.write(*i);
            }
            Step::EvalRange { start, end } => {
                self.tag("range");
                self.num(end.checked_sub(*start).ok_or("range")?);
                if end - start > 8192 {
                    return Err("range");
                }
                for i in *start..*end {
                    self.write(i);
                }
            }
            Step::Set { to, from } => {
                self.tag("set");
                self.write(*to);
                self.read(*from);
            }
            Step::Jump(pc) => {
                self.tag("jump");
                self.pc(*pc);
            }
            Step::Unless { test, target } => {
                self.tag("unless");
                self.read(*test);
                self.pc(*target);
            }
            Step::Switch { index, targets } => {
                self.tag("switch");
                self.read(*index);
                self.num(targets.len());
                for &i in targets {
                    self.pc(i);
                }
            }
            Step::Primitive(p) => {
                self.tag("primitive");
                self.text(format!("{:?}", p.op));
                let (ins, outs) = p.op.signature();
                for &i in p.args.get(..ins.len()).ok_or("primitive-input")? {
                    self.read(i);
                }
                for i in 0..outs.len() {
                    self.write(p.result + i);
                }
            }
            Step::List(x) => {
                self.tag("list-op");
                self.list(x)?;
            }
            Step::Handler(x) => {
                self.tag("handler");
                self.handler(x, steps)?;
            }
            _ => return Err("step"),
        }
        Ok(())
    }

    fn data(&mut self, v: &Data, budget: &mut usize) -> CheckTape {
        *budget = budget.checked_sub(1).ok_or("output-size")?;
        match v {
            Data::Scalar(t, x) => {
                self.tag("scalar");
                self.num(*t as usize);
                self.expr(x)?
            }
            Data::Inferred(x, b) => {
                self.tag("inferred");
                self.text(format!("{b:?}"));
                self.expr(x)?
            }
            Data::Sequence(i) => {
                self.tag("sequence");
                self.read(*i)
            }
            Data::Columns(xs) => {
                self.tag("columns");
                self.num(xs.len());
                for &i in xs.iter() {
                    self.read(i)
                }
            }
            Data::Dense(v) => {
                self.tag("dense-output");
                self.operand(*v);
            }
            Data::Tuple(xs) => {
                self.tag("tuple");
                self.num(xs.len());
                for v in xs.iter() {
                    self.data(v, budget)?
                }
            }
            Data::Record(owner, fields) => {
                self.tag("record");
                self.text(format!("{owner:?}"));
                self.num(fields.len());
                let mut pairs = fields.iter().collect::<Vec<_>>();
                pairs.sort_unstable_by(|a, b| a.0.cmp(b.0));
                for (name, v) in pairs {
                    self.text(name.to_string());
                    self.data(v, budget)?;
                }
            }
            Data::Never(x) => {
                self.tag("never");
                self.bit(x.is_some());
                if let Some(e) = x {
                    self.expr(e)?;
                }
            }
            _ => return Err("output"),
        }
        Ok(())
    }

    pub(super) fn region(&mut self, d: &Driver<'_>, b: &Mark, value: &Data) -> CheckTape {
        let cells = d.cells.tail(b.cell).ok_or("gap")?;
        if cells.len() != d.publish.len() - b.cell {
            return Err("publish");
        }
        self.tag("cells");
        self.num(cells.len());
        for (init, event) in cells.iter().zip(&d.publish[b.cell..]) {
            self.event(event)?;
            self.expr(init)?;
        }
        self.tag("steps");
        self.num(d.steps.len() - b.pc);
        for step in &d.steps[b.pc..] {
            self.step(step, &d.steps)?;
        }
        self.tag("links");
        for (name, slice) in [
            ("tie", &d.weak.ties[b.ties..]),
            ("replace", &d.weak.replacements[b.repl..]),
            ("link", &d.list_links[b.links..]),
        ] {
            self.tag(name);
            self.num(slice.len());
            for &(a, b) in slice {
                self.read(a);
                self.read(b);
            }
        }
        self.tag("roots");
        self.num(d.list_roots.len() - b.roots);
        for &(a, t) in &d.list_roots[b.roots..] {
            self.read(a);
            self.num(t as usize);
        }
        self.tag("flow");
        for (kind, i) in d.relocation_edges(b.edges) {
            self.tag(kind);
            if kind == "center" {
                return Err("port-center");
            }
            self.read(i);
        }
        self.tag("output");
        self.data(value, &mut 512)
    }
}
