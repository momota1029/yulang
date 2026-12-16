//! One postorder operation, addressed relative to the first cell of its
//! subtree. Child cells precede their parent's append instructions.
use super::*;

pub(super) struct Fragment {
    pub input: Option<Arc<str>>,
    preceding: usize,
    cells: Box<[(Arg, Arg)]>,
    output: Arg,
}

impl Fragment {
    pub fn save(
        d: &Driver<'_>,
        input: Option<Arc<str>>,
        origin: usize,
        start: usize,
        steps: usize,
        result: &Data,
    ) -> Option<Rc<Self>> {
        let Data::Scalar(Base::Str, output) = result else {
            return None;
        };
        let generated = d.cells.tail(start)?;
        if d.steps.len() - steps != generated.len() {
            return None;
        }
        let mut cells = Vec::with_capacity(generated.len());
        for (i, e) in generated.iter().enumerate() {
            let Expr::Binary(Op::Append, a, b) = e else {
                return None;
            };
            if !matches!(d.steps[steps+i],Step::Eval(s) if s==start+i)
                || !matches!(d.publish[start + i], Event::Private)
            {
                return None;
            }
            cells.push((
                Arg::save(a, origin, start + i)?,
                Arg::save(b, origin, start + i)?,
            ));
        }
        Some(Rc::new(Self {
            input,
            preceding: start - origin,
            cells: cells.into(),
            output: Arg::save(output, origin, d.cells.len())?,
        }))
    }

    pub fn emit(&self, d: &mut Driver<'_>, origin: usize) -> Data {
        self.emit_cells(d);
        self.result(origin)
    }

    pub fn result(&self, origin: usize) -> Data {
        Data::Scalar(Base::Str, self.output.at(origin))
    }

    pub(super) fn width(&self) -> usize {
        self.preceding + self.cells.len()
    }

    pub(super) fn expand(&self, out: &mut Vec<Expr>) {
        let origin = out.len() - self.preceding;
        for (a, b) in &self.cells {
            out.push(Expr::Binary(
                Op::Append,
                Box::new(a.at(origin)),
                Box::new(b.at(origin)),
            ));
        }
    }

    pub fn emit_cells(&self, d: &mut Driver<'_>) {
        let origin = d.cells.len() - self.preceding;
        for (a, b) in &self.cells {
            d.push(
                Expr::Binary(Op::Append, Box::new(a.at(origin)), Box::new(b.at(origin))),
                Event::Private,
            );
        }
    }
}

enum Arg {
    Text(Arc<str>),
    Local(usize),
}

impl Arg {
    fn save(expr: &Expr, origin: usize, available: usize) -> Option<Self> {
        match expr {
            Expr::Literal(Value::Text(t)) => Some(Self::Text(t.clone())),
            Expr::Read(i) if origin < *i && *i <= available => Some(Self::Local(*i - origin)),
            _ => None,
        }
    }

    fn at(&self, origin: usize) -> Expr {
        match self {
            Self::Text(t) => Expr::Literal(Value::Text(t.clone())),
            Self::Local(i) => Expr::Read(origin + i),
        }
    }
}
