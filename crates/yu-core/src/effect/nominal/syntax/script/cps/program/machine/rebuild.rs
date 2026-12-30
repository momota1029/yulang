//! A call which follows one child, then plugs the result into a
//! constructor in the return position. Read only the selected path.
//! No parent changes during the descent. Unsupported branches return to
//! the unmodified instruction stream with the original arguments.
use super::*;
use value::Components;

struct Parent<'a> {
    fields: &'a [V],
    tag: &'a Arc<Tag>,
    child: usize,
}

fn local(src: Src) -> Option<u32> {
    match src {
        Src::Local(i) | Src::Take(i) => Some(i),
        _ => None,
    }
}

fn constructor(p: &Program, pc: usize, root: u32) -> Option<(&Arc<Tag>, &[Src])> {
    let [
        Instr::Call {
            dest,
            function: Src::Function(id),
            args,
            tail: true,
            edge: Edge::Ordinary,
        },
        Instr::Return(ret),
        ..,
    ] = *p.code.get(pc..)?
    else {
        return None;
    };
    if local(ret)? != dest {
        return None;
    }
    let ctor = &p.functions[id as usize];
    let Entry::Variant(tag) = ctor.entry else {
        return None;
    };
    let mode = CallMode {
        edge: Edge::Ordinary,
        tail: true,
    };
    if args.count as usize != ctor.arity || ctor.enter(p, id, Some(root), mode).0 != 0 {
        return None;
    }
    Some((&p.tags[tag as usize], args.slice(p)))
}

// A base arm has no bindings. Its constructor can contain either
// parameter and nullary tags built by this arm, in operand order.
fn base(p: &Program, mut pc: usize, root: u32, params: [&V; 2]) -> Option<V> {
    let mut tags = SmallVec::<[V; 4]>::new();
    while let Some(&Instr::Tag(dst, k, None)) = p.code.get(pc) {
        if tags.len() == 4 || dst as usize != 3 + tags.len() {
            return None;
        }
        tags.push(V::tagged(p.tags[k as usize].clone(), None));
        pc += 1;
    }
    let read = |s| match local(s)? {
        1 => Some(params[0].clone()),
        2 => Some(params[1].clone()),
        i => tags.get(i.checked_sub(3)? as usize).cloned(),
    };
    if let Some(&Instr::Return(src)) = p.code.get(pc) {
        return read(src);
    }
    let (tag, args) = constructor(p, pc, root)?;
    let values = args
        .iter()
        .copied()
        .map(read)
        .collect::<Option<Components>>()?;
    Some(V::tagged(tag.clone(), Some(V::components(values))))
}

fn choose(p: &Program, mut pc: usize, input: u32, key: &V, fields: &[V]) -> Option<usize> {
    let read = |s| {
        let i = local(s)?;
        if i == input {
            Some(key)
        } else {
            fields.get(i.checked_sub(3)? as usize)
        }
    };
    // Only the used operands need a scalar ordering. Handle two or
    // more consecutive comparisons without assuming a total order
    // for arbitrary Yuami values.
    for _ in 0..8 {
        let Some(&Instr::Binary(dst, op, x, y)) = p.code.get(pc) else {
            return Some(pc);
        };
        let Instr::Unless(cond, miss) = *p.code.get(pc + 1)? else {
            return None;
        };
        if dst as usize != 3 + fields.len() || local(cond)? != dst || miss <= pc + 1 {
            return None;
        }
        let cmp = match (read(x)?, read(y)?) {
            (V::Small(a), V::Small(b)) => a.cmp(b),
            (x, y) => x.text().ok()?.cmp(y.text().ok()?),
        };
        let yes = match op {
            Arithmetic::Less => cmp.is_lt(),
            Arithmetic::Greater => cmp.is_gt(),
            Arithmetic::Eq => cmp.is_eq(),
            _ => return None,
        };
        pc = if yes { pc + 2 } else { miss };
    }
    None
}

impl<const TRACE: bool> Machine<'_, TRACE> {
    pub(super) fn rebuild(&self, id: u32, mode: CallMode, args: &[V]) -> Option<V> {
        let p = self.p;
        let f = &p.functions[id as usize];
        let Instr::Case(Src::Local(tree @ 1..=2), _, _) = p.code[f.pc] else {
            return None;
        };
        if f.lexical != 0
            || f.records != 0
            || f.delayed != 0
            || f.erased != 0
            || !f.lists.is_empty()
            || args.iter().any(V::mobile)
        {
            return None;
        }
        let other = 3 - tree;
        let key = &args[other as usize - 1];
        let mut t = &args[tree as usize - 1];
        let mut budget = self.depth.checked_sub(self.used)?;
        let mut caller = self.calls.last().map(|r| r.root);
        let mut mode = mode;
        let mut path = SmallVec::<[Parent<'_>; 16]>::new();
        let mut result = loop {
            let V::Variant(label, false) = t else {
                return None;
            };
            let (cost, root) = f.enter(p, id, caller, mode);
            budget = budget.checked_sub(cost)?;
            let mut start = f.pc;
            let arm = loop {
                let Instr::Case(Src::Local(subject), arm, miss) = *p.code.get(start)? else {
                    return None;
                };
                if subject != tree || miss <= start || start.checked_sub(f.pc)? > 32 {
                    return None;
                }
                let arm = &p.cases[arm as usize];
                if label.0.name == arm.name {
                    break arm;
                }
                start = miss;
            };
            if arm.payload.is_none() {
                let params = if tree == 1 { [t, key] } else { [key, t] };
                break base(p, start + 1, root, params)?;
            }
            let Instr::Unpack(3, Src::Local(3), n) = *p.code.get(start + 1)? else {
                return None;
            };
            let V::Tuple(fields, false) = label.1.as_ref()? else {
                return None;
            };
            if arm.payload != Some(3) || fields.len() != n as usize || !(2..=6).contains(&n) {
                return None;
            }
            let pc = choose(p, start + 2, other, key, fields)?;
            if let Instr::Return(s) = *p.code.get(pc)? {
                if local(s)? != tree {
                    return None;
                }
                break t.clone();
            }
            let Instr::Call {
                dest,
                function: Src::Function(child),
                args,
                tail: false,
                edge: edge @ (Edge::Invoke | Edge::Ordinary),
            } = *p.code.get(pc)?
            else {
                return None;
            };
            if child != id || args.count != 2 || dest != n + 3 || path.len() >= 256 {
                return None;
            }
            let operands = args.slice(p);
            if local(operands[other as usize - 1])? != other {
                return None;
            }
            let next = local(operands[tree as usize - 1])?.checked_sub(3)? as usize;
            let (tag, operands) = constructor(p, pc + 1, root)?;
            if operands.len() != fields.len() {
                return None;
            }
            // The call must be the sole replacement in an otherwise
            // unchanged product. The constructor tag comes from the
            // instructions, even if the returned arm changes the tag.
            for (index, &src) in operands.iter().enumerate() {
                if local(src)?
                    != if index == next {
                        dest
                    } else {
                        3 + index as u32
                    }
                {
                    return None;
                }
            }
            path.push(Parent {
                fields,
                tag,
                child: next,
            });
            t = fields.get(next)?;
            caller = Some(root);
            mode = CallMode { tail: false, edge };
        };
        while let Some(Parent { fields, tag, child }) = path.pop() {
            let mut parts = Components::with_capacity(fields.len());
            parts.extend(fields[..child].iter().cloned());
            parts.push(result);
            parts.extend(fields[child + 1..].iter().cloned());
            result = V::tagged(tag.clone(), Some(V::components(parts)));
        }
        Some(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TREE: &str = r#"enum tree = leaf | node(tree, int, tree)
my add(t: tree, k: int): tree = case t:
    tree::leaf -> tree::node(tree::leaf, k, tree::leaf)
    tree::node(l, v, r) -> if k < v: tree::node(add(l, k), v, r) else if v < k: tree::node(l, v, add(r, k)) else: t
my walk(t:tree,h:int):int = case t:
    tree::leaf -> h
    tree::node(l,v,r) -> walk(r, std::int::mod (walk(l,h)*31+v) 1000003)
"#;

    fn check(src: &str, n: usize) {
        let lib = Prelude::standard().unwrap();
        let (script, p) = lib.compile_cps_at(src.into(), None).unwrap();
        let mut expected = Vec::new();
        script
            .run_with_host(
                &mut expected,
                65536,
                crate::effect::nominal::syntax::script::Host::Preview,
            )
            .unwrap();
        let mut t = Report::default();
        let actual = execute::<false>(&p.0, 65536, &mut t, None).unwrap();
        assert_eq!(expected, actual);
        assert_eq!(t.rebuilt, n);
        for d in [0, 1, 2, 3, 4, 7, 12, 27, 512] {
            assert_eq!(p.run(d), p.observe(d).map(|r| r.0), "{d}");
        }
    }

    #[test]
    fn a_shared_path_survives_a_duplicate_and_both_directions() {
        check(
            &format!(
                r#"{TREE}
my build n = (0..<n).fold tree::leaf: \t i -> add(t, std::int::mod (i*71) 97)
my a = build 173
my b = add(a,111)
my c = add(a,-1)
say: (walk(a,7),walk(b,7),walk(c,7),walk(add(a,55),7))"#
            ),
            176,
        );
    }

    #[test]
    fn an_effect_on_the_rebuilding_path_is_not_dropped() {
        let src = TREE.replace(
            "tree::node(add(l, k), v, r)",
            "{say k; tree::node(add(l,k),v,r)}",
        );
        check(
            &format!("{src}my a = add(tree::leaf,55)\nsay: walk(add(a,2),7)"),
            1,
        );
    }
}
