//! §4.6. Custom references expose a single run field. A built-in
//! reference carries a cell identity. A branch can choose either.
use super::*;
use bindings::Param;

#[derive(Default)]
pub(super) struct Methods {
    read: Option<u32>,
    get: Option<u32>,
    run: Option<u32>,
}

#[derive(Clone, Copy)]
enum Method {
    // Read takes only a receiver. Get is the curried method and
    // consumes a further unit before the same read can take place.
    Read,
    Get,
    Run,
}

impl Compiler<'_> {
    pub(super) fn reference_read(&mut self, dst: u32, r: Src, site: &Node) -> Check<Src> {
        if !self.facts.custom_reads.contains(site) {
            return Ok(self.produce(dst, Instr::Load(dst, r)));
        }
        let id = self.reference_method(Method::Read)?;
        Ok(self.call(dst, Src::Function(id), &[r]))
    }

    pub(super) fn reference_get(&mut self) -> Check<u32> {
        self.reference_method(Method::Get)
    }

    pub(super) fn reference_run(&mut self) -> Check<u32> {
        self.reference_method(Method::Run)
    }

    // Evaluate the path and RHS once. The implementor of run is
    // free to invoke this transformation zero, one or many times.
    pub(super) fn reference_store(
        &mut self,
        dst: u32,
        r: Src,
        value: Src,
        mut path: Vec<PathItem>,
    ) -> Check<()> {
        let id = self.reference_run()?;
        let mut up = vec![value];
        for item in &mut path {
            if let PathItem::Index(x) = item {
                let index = up.len() as u32;
                up.push(*x);
                *x = Src::Up(index);
            }
        }
        let change = self.callback(&up, |c| {
            if path.is_empty() {
                return Ok(Src::Up(0));
            }
            let i = c.p.updates.len() as u32;
            c.p.updates.push(path);
            Ok(c.produce(c.top, Instr::Patch(c.top, Src::Local(1), Src::Up(0), i)))
        })?;
        self.call(dst, Src::Function(id), &[r, change]);
        Ok(())
    }

    fn reference_method(&mut self, how: Method) -> Check<u32> {
        let previous = match how {
            Method::Read => self.references.read,
            Method::Get => self.references.get,
            Method::Run => self.references.run,
        };
        if let Some(id) = previous {
            return Ok(id);
        }
        let mut params = vec![Param::transparent()];
        if !matches!(how, Method::Read) {
            params.push(Param::transparent());
        }
        let id = self.reserve(&params);
        self.function_code(id, &params, None, None, 0, |c| {
            let dst = c.top;
            let cell = Src::Local(1);
            let actual = Src::Local(2);
            let mut gate = None;
            let mut join = None;
            if !c.facts.reference_args.is_empty() {
                let record = c.project(dst, cell, Projection::IsRecord);
                gate = Some(c.emit(Instr::Unless(record, 0)));
                c.top = dst;
                let run = c.project(dst, cell, Projection::Named("run".into()));
                let value = match how {
                    Method::Read | Method::Get => c.first_value(run)?,
                    Method::Run => c.call(dst, run, &[actual]),
                };
                c.place(dst, value);
                join = Some(c.emit(Instr::Jump(0)));
            }
            if let Some(gate) = gate {
                c.patch(gate);
            }
            c.top = dst;
            let result = match how {
                Method::Read | Method::Get => c.produce(dst, Instr::Load(dst, cell)),
                Method::Run => {
                    let current = c.produce(dst, Instr::Load(dst, cell));
                    let value = c.call(dst, actual, &[current]);
                    let path = c.p.updates.len() as u32;
                    c.p.updates.push(Vec::new());
                    c.emit(Instr::Store(cell, value, path));
                    c.place(dst, Src::Unit)
                }
            };
            if let Some(join) = join {
                c.patch(join);
            }
            Ok(result)
        })?;
        match how {
            Method::Read => self.references.read = Some(id),
            Method::Get => self.references.get = Some(id),
            Method::Run => self.references.run = Some(id),
        }
        Ok(id)
    }

    fn callback(&mut self, up: &[Src], body: impl FnOnce(&mut Self) -> Check<Src>) -> Check<Src> {
        let params = [Param::transparent()];
        let id = self.reserve(&params);
        self.function_code(id, &params, None, None, 0, body)?;
        let capture = self.args(up);
        Ok(self.produce(self.top, Instr::Closure(self.top, id, capture)))
    }

    // Private early return, addressed to this read even across another
    // get. Other operations still propagate through the delimiter.
    fn first_value(&mut self, run: Src) -> Check<Src> {
        let dst = self.top;
        let parent = self.parent("\0ref.get");
        let operation = self.p.parents.len();
        self.p.parents.push(parent);
        self.p.ports.push(Port::default());
        let table = self.p.handlers.len();
        self.p.handlers.push(Handler::default());
        self.emit(Instr::Enter(table, dst));
        let label = self.produce(dst, Instr::Label(dst));
        let callback = self.callback(&[label], |c| {
            Ok(c.produce(
                c.top,
                Instr::Addressed(c.top, operation, Src::Up(0), Src::Local(1)),
            ))
        })?;
        self.call(dst, run, &[callback]);
        let abort = self.builtin(Builtin::Abort)?;
        let message = self.constant(Value::Text(
            "ref.get: run returned without calling the callback".into(),
        ));
        let never = self.call(dst, abort, &[message]);
        self.emit(Instr::Leave(never));
        let pc = self.p.code.len();
        self.p.handlers[table] = Handler {
            owner: None,
            normal: pc,
            arms: vec![Arm {
                operation,
                pc,
                keep: false,
                transfer: None,
                shallow: None,
            }],
        };
        self.top = dst + 1;
        Ok(Src::Local(dst))
    }
}
