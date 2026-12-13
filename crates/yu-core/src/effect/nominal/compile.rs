use super::{Arm, Body, Code, Decl, Error, Instr, Key, Program, Source, Subject};
use crate::effect::infer::{self, Domain, Point, Summary};
use std::{collections::HashMap, rc::Rc};

impl Source {
    pub fn compile(self, allows: &dyn Fn(&Instr, u64) -> bool) -> Result<Program, Error> {
        let Source {
            decl,
            subject,
            rows,
        } = self;
        let mut pass = Pass::new(&decl, allows)?;
        pass.gather(&rows)?;
        let code = pass.lower(subject)?;
        let arms = pass.check(rows)?;
        Ok(Program {
            code,
            arms,
            summary: pass.summary,
        })
    }
}

struct Pass<'a> {
    decl: &'a Decl,
    allows: &'a dyn Fn(&Instr, u64) -> bool,
    first: Vec<Option<usize>>,
    // A declaration can have phantom parameters. Allocate only for
    // parameters actually mentioned by a constructor.
    slots: HashMap<usize, Slot>,
    summary: Summary,
}

#[derive(Default)]
struct Slot {
    input: Rc<Domain>,
    values: Option<Domain>,
    functions: Option<Summary>,
    called: bool,
}

impl Decl {
    pub(crate) fn field(&self, k: Key) -> Result<Option<usize>, Error> {
        self.layout
            .get(k.tag)
            .copied()
            .filter(|_| self.owner == k.owner)
            .ok_or(Error::Unknown(k))
    }

    fn param(&self, k: Key) -> Result<usize, Error> {
        self.field(k)?.ok_or(Error::Arity(k))
    }
}

impl<'a> Pass<'a> {
    fn new(decl: &'a Decl, allows: &'a dyn Fn(&Instr, u64) -> bool) -> Result<Self, Error> {
        let mut slots = HashMap::new();
        for &i in decl.layout.iter().flatten() {
            if i >= decl.arity {
                return Err(Error::InvalidParameter(i));
            }
            slots.entry(i).or_default();
        }
        Ok(Self {
            decl,
            allows,
            slots,
            first: vec![None; decl.layout.len()],
            summary: Summary::default(),
        })
    }

    fn slot(&mut self, k: Key) -> Result<&mut Slot, Error> {
        let i = self.decl.param(k)?;
        Ok(self.slots.get_mut(&i).expect("validated layout"))
    }

    fn gather(&mut self, rows: &[Arm]) -> Result<(), Error> {
        for (idx, Arm { key, body }) in rows.iter().enumerate() {
            let k = *key;
            match body {
                Body::Ignore(_) => {
                    self.decl.field(k)?;
                }
                Body::Read(_) => {
                    self.decl.param(k)?;
                }
                Body::Call(arg) => {
                    let input = arg.infer(self.allows)?;
                    let slot = self.slot(k)?;
                    Rc::make_mut(&mut slot.input).extend(input.values);
                    slot.called = true;
                    self.summary.row.extend(input.row);
                }
            }
            self.first[k.tag].get_or_insert(idx);
        }
        if let Some(tag) = self.first.iter().position(Option::is_none) {
            return Err(Error::Missing(Key {
                owner: self.decl.owner,
                tag,
            }));
        }
        Ok(())
    }

    fn dest(&self, k: Key) -> usize {
        self.first[k.tag].expect("coverage and constructor checked")
    }

    fn lower(&mut self, root: Subject) -> Result<Vec<Code>, Error> {
        let mut code = Vec::new();
        let mut pending: Vec<(usize, Box<Subject>)> = Vec::new();
        let mut node = root;
        loop {
            match node {
                Subject::Branch(test, yes, no) => {
                    let s = test.infer(self.allows)?;
                    if !s.values.iter().all(|v| matches!(v, Point::Bit(_))) {
                        return Err(infer::Error::ExpectedBoolean.into());
                    }
                    self.summary.row.extend(s.row);
                    pending.push((code.len(), no));
                    code.push(Code::Test(test, 0));
                    node = *yes;
                    continue;
                }
                Subject::Null(k) => {
                    if self.decl.field(k)?.is_some() {
                        return Err(Error::Arity(k));
                    }
                    code.push(Code::Null(self.dest(k)));
                }
                Subject::Data(k, x) => {
                    let s = x.infer(self.allows)?;
                    self.slot(k)?
                        .values
                        .get_or_insert_default()
                        .extend(s.values);
                    self.summary.row.extend(s.row);
                    code.push(Code::Data(x, self.dest(k)));
                }
                Subject::Fn(k, f) => {
                    let input = self.slot(k)?.input.clone();
                    let c = f.compile_shared(input, self.allows)?;
                    self.summary.row.extend(c.immediate().iter().cloned());
                    self.slot(k)?
                        .functions
                        .get_or_insert_default()
                        .merge(c.latent().clone());
                    code.push(Code::Fn(Box::new(c), self.dest(k)));
                }
            }
            let Some((branch, no)) = pending.pop() else {
                return Ok(code);
            };
            let target = code.len();
            let Code::Test(_, jump) = &mut code[branch] else {
                unreachable!()
            };
            *jump = target;
            node = *no;
        }
    }

    fn check(&mut self, rows: Vec<Arm>) -> Result<Vec<Body>, Error> {
        let mut arms = Vec::with_capacity(rows.len());
        let empty = Domain::new();
        for Arm { key, body } in rows {
            let allows = self.allows;
            match &body {
                Body::Ignore(x) => self.summary.merge(x.infer(allows)?),
                Body::Read(x) => {
                    let slot = self.slot(key)?;
                    if slot.functions.is_some() {
                        return Err(Error::ExpectedData(key));
                    }
                    let s = infer::local(x, slot.values.as_ref().unwrap_or(&empty), allows)?;
                    self.summary.merge(s);
                }
                Body::Call(_) => {
                    if self.slot(key)?.values.is_some() {
                        return Err(Error::ExpectedFunction(key));
                    }
                }
            }
            arms.push(body);
        }
        // Idempotence of set union lets all calls share one latent summary.
        for slot in self.slots.values_mut() {
            if slot.called
                && let Some(out) = slot.functions.take()
            {
                self.summary.merge(out);
            }
        }
        Ok(arms)
    }
}
