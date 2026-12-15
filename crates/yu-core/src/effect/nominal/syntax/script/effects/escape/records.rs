//! ScriptReceiverPort. Use one traversal for packing and opening nested
//! records. The same immutable subtree always has the same relocation
//! inside a packet. Do not unfold the tree once per incoming edge.
use super::*;

struct Frame<'a> {
    source: &'a Rc<Fields>,
    ordered: Vec<(&'a String, &'a Data)>,
    out: Fields,
}

impl<'a> Frame<'a> {
    fn new(source: &'a Rc<Fields>) -> Self {
        let mut ordered: Vec<_> = source.iter().collect();
        ordered.sort_unstable_by_key(|(key, _)| *key);
        Self {
            source,
            ordered,
            out: Fields::with_capacity(source.len()),
        }
    }
}

pub(super) fn rewrite(
    fields: &Rc<Fields>,
    mut leaf: impl FnMut(&mut Data) -> Check<()>,
) -> Check<Rc<Fields>> {
    let mut done = HashMap::new();
    let mut stack = Vec::new();
    let mut frame = Frame::new(fields);
    loop {
        let Some(&(name, v)) = frame.ordered.get(frame.out.len()) else {
            let out = Rc::new(frame.out);
            let Some(parent) = stack.pop() else {
                return Ok(out);
            };
            done.insert(Rc::as_ptr(frame.source), out);
            frame = parent;
            continue;
        };
        let value = if let Data::Record(owner, child) = v {
            let Some(moved) = done.get(&Rc::as_ptr(child)) else {
                stack.push(frame);
                frame = Frame::new(child);
                continue;
            };
            Data::Record(owner.clone(), moved.clone())
        } else {
            let mut item = v.clone();
            leaf(&mut item)?;
            item
        };
        frame.out.insert(name.clone(), value);
    }
}

impl Driver<'_> {
    // A recursive handler can inspect the result of its own reinstallation
    // before we have compiled all return sites. Give each scalar position
    // its own offset, even when the seed is a literal or shares a register
    // with another field. Later arms need not share either fact.
    pub(in super::super) fn return_port(
        &mut self,
        spec: &Template,
        value: Data,
        site: &Node,
    ) -> Check<Port> {
        if let Data::Record(owner, fields) = &value
            && spec.definition.as_ref().is_some_and(|f| f.recursive.get())
        {
            let mut layout = Vec::new();
            let mut append = |s| {
                layout.push(s);
                layout.len() - 1
            };
            let body = rewrite(fields, |v| {
                if let Data::Scalar(_, e) | Data::Inferred(e, _) = v {
                    let i = self.slot(std::mem::replace(e, Expr::Read(0)));
                    *e = Expr::Read(append(Source::Cell(i)) + 1);
                    Ok(())
                } else {
                    relocate(v, site, &mut append)
                }
            })?;
            let to = self.pack_value(Data::Record(owner.clone(), body), layout);
            return Ok(Port::Product(to));
        }
        self.port(value, site)
    }
}

#[test]
fn repeated_subrecords_are_relocated_once_per_packet() {
    let mut tree = Rc::new(Fields::from([(
        "v".into(),
        Data::Scalar(Base::Int, Expr::Read(1)),
    )]));
    for _ in 0..40 {
        let shared = Data::Record(Some("node".into()), tree);
        tree = Rc::new(Fields::from([
            ("x".into(), shared.clone()),
            ("y".into(), shared),
        ]));
    }
    let mut visits = 0;
    let mut copy = rewrite(&tree, |v| {
        visits += 1;
        *v = Data::Scalar(Base::Int, Expr::Read(8));
        Ok(())
    })
    .unwrap();
    assert_eq!(visits, 1);
    for _ in 0..40 {
        let (Data::Record(_, x), Data::Record(_, y)) = (&copy["x"], &copy["y"]) else {
            panic!("missing subrecord");
        };
        assert!(Rc::ptr_eq(x, y));
        copy = x.clone();
    }
    assert!(matches!(copy["v"], Data::Scalar(Base::Int, Expr::Read(8))));
}
