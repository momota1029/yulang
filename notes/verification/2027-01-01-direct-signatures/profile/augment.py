"""Extend the pinned verification survey in a fresh disposable archive."""
import sys
from pathlib import Path
root = Path(sys.argv[1]).resolve()
assert not any((p / ".git").exists() for p in (root, *root.parents))
rows = root / "crates/yu-core/src/effect/nominal/syntax/script/rows"
def sub(file, anchor, extra):
    path = rows / file
    s = path.read_text()
    assert s.count(anchor) == 1, anchor
    path.write_text(s.replace(anchor, extra))

sub("source.rs", '    eprintln!("U {}", schemes.is_some() as u8);', '''
    if let Some(ss) = &schemes {
        for (&f, s) in fs.iter().zip(ss) {
            observe_shape(f, s, g.has_casts(), d.selections.is_some());
        }
    }
    eprintln!("U {}", schemes.is_some() as u8);''')
anchor = '                value\n            } else {\n                source.expr(&f.body, *now)?'
sub("source.rs", anchor, '                eprintln!("Y");\n' + anchor)
anchor = "pub fn row(&mut self) -> Id {"
sub("graph.rs", anchor, anchor+' eprintln!("R");')
conditions = (rows / "source/symbolic.rs").read_text().split("if !self.arithmetic",1)[1].split("{",1)[0]
conditions = ("!self.arithmetic" + conditions).strip().split("||")
assert len(conditions)==21
tests = '\n'.join('    note!("'+c.strip().split('.')[1]+'", '+ c.strip().replace('self.', 's.') + ');' for c in conditions)
with (rows / "source.rs").open("a") as fp:
    fp.write(r"""
fn observe_shape(f: &Definition, s: &Scheme, casts: bool, selections: bool) {
    thread_local! {
        static TEXTS: std::cell::RefCell<HashMap<String, usize>> = Default::default();
        static ROOTS: std::cell::RefCell<HashMap<Node, usize>> = Default::default();
    }
    let root = f.body.ancestors().last().unwrap();
    let text_id = ROOTS.with(|r| *r.borrow_mut().entry(root.clone()).or_insert_with(|| {
        TEXTS.with(|m| {
            let mut m = m.borrow_mut();
            let i = m.len();
            *m.entry(root.text().to_string()).or_insert(i)
        })
    }));
    let mut flags = std::collections::BTreeSet::from(["ok"]);
    macro_rules! note {
        ($flag:literal, $b:expr) => { if $b { flags.insert($flag); } }
    }
    note!("annot", f.scheme.is_some() || f.result.is_some());
    note!("receiver", f.receiver.is_some());
    note!("forms", f.local_loop.is_some() || !f.clauses.is_empty());
    note!("binder", !f.params.iter().all(|p| p.plain_binder().is_some()));
    note!("rec", f.recursive.get());
    note!("casts", casts);
    note!("sel", selections);
    note!("complex", s.arithmetic.iter().any(|r| !r.structures.is_empty()));
    note!("div", s.arithmetic.iter().any(|r| r.output.is_some()));
    note!("open", !s.closed_header());
    note!("demand", !s.demands.is_empty());
    note!("dispatch", s.dispatch.is_some());
    TESTS
    let mut tree = vec![(&s.ty, false)];
    while let Some((t, nested)) = tree.pop() {
        match t {
            Ty::Arrow(a,r,b) => {
                note!("nested", nested);
                note!("row", !opening_program::plain(r));
                note!("named", r.named_input);
                tree.push((a, true));
                tree.push((b, nested));
            }
            Ty::Union(xs) => { flags.insert("union"); tree.extend(xs.iter().map(|x| (x,true))); }
            Ty::Product(fields, _) => { flags.insert("prod"); tree.extend(fields.iter().map(|(_,x)| (x,true))); }
            Ty::List(_,x,..) => { flags.insert("list"); tree.push((x,true)); }
            Ty::Enum(_,x) => { flags.insert("enum"); tree.push((x,true)); }
            Ty::Packed(_) => { flags.insert("packed"); }
            Ty::Top => { flags.insert("top"); }
            _ => {}
        }
    }
    let mut t = &s.ty;
    let mut arity = 0;
    let mut capped = true;
    let mut scalar = true;
    while let Ty::Arrow(a,_,b) = t {
        arity += 1;
        scalar &= matches!(&**a,Ty::Input(..));
        capped &= matches!(&**a,Ty::Input(_,Some(_)));
        t = b;
    }
    note!("scalar", scalar && matches!(t, Ty::Output(..)));
    note!("fixed", capped && matches!(t, Ty::Output(v,_) if v.is_empty()));
    note!("layout", matched::Relation::read(s).is_some_and(|r| r.substitution(arity).is_some()));
    note!("atomic", f.body.kind() == K::OperatorChain && f.body.first_child().is_some_and(|p|
        matches!(p.kind(), K::IntegerLiteral | K::FloatLiteral | K::StringLiteral | K::IdentifierExpression)
        && p.next_sibling().is_none()));
    for n in f.body.descendants() {
        match n.kind() {
            K::OperatorChain | K::ParenthesizedExpression | K::IdentifierExpression |
            K::IntegerLiteral | K::FloatLiteral | K::StringLiteral => continue,
            K::MlArgument | K::ColonApplicationTail => { flags.insert("call"); }
            K::IfExpression => { flags.insert("conditional"); }
            k => { flags.insert("other"); note!("infix", format!("{k:?}") == "InfixOperatorUse"); }
        }
    }
    let r = f.body.text_range();
    let snippet = f.body.text().to_string().split_whitespace().collect::<Vec<_>>().join(" ");
    eprintln!("Q {} {} {} {} {} {} {} {:?} {}", site(f), text_id,
        u32::from(r.start()),u32::from(r.end()), arity, f.params.len(),
        flags.into_iter().collect::<Vec<_>>().join(","), f.body.kind(), snippet.chars().take(80).collect::<String>());
}
""".replace('TESTS',tests))
