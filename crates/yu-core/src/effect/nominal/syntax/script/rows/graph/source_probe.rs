//! Inspect strict scalar definitions and their solved interfaces independently.
use super::*;
use crate::effect::nominal::syntax::{Prelude, branch::condition, expressions::strip};
use routes::observations::scc::lower;
use std::cell::RefCell;
use std::collections::BTreeMap;

struct Report {
    source: &'static str,
    pending: HashMap<*const Graph, Vec<(Id, Bound)>>,
    trials: Vec<(String, Vec<Id>, String)>,
}

thread_local! {
    static REPORT: RefCell<Option<Report>> = const { RefCell::new(None) };
}

// A script can use several graphs on this thread. Keep the original
// require calls separate until we see the corresponding solved graph.
pub(super) fn require(g: &Graph, i: Id, b: Bound) {
    REPORT.with_borrow_mut(|slot| {
        if let Some(r) = slot {
            r.pending
                .entry(std::ptr::from_ref(g))
                .or_default()
                .push((i, b));
        }
    });
}

struct Reader<'a, 'lib> {
    d: &'a Driver<'lib>,
    names: Vec<Option<String>>,
    signatures: BTreeMap<Key, (Bound, Bound)>,
}

impl Reader<'_, '_> {
    fn read(&mut self, body: &Node) -> Option<String> {
        let expr = condition::body(body.clone()).ok()?;
        if one(&expr, K::ParenthesizedExpression).is_ok_and(|unit| unit.first_child().is_none()) {
            return Some(".lit .unit".into());
        }
        let chain = strip(&expr).ok()?;
        let parts: Vec<_> = chain.children().collect();
        match parts.as_slice() {
            [head, path, tail]
                if head.kind() == K::IdentifierExpression && path.kind() == K::PathTail =>
            {
                let owner = identifier(head).ok()?;
                if self.names.iter().flatten().any(|v| *v == owner) {
                    return None;
                }
                let catalog = &self.d.effects.catalog;
                let id = catalog
                    .operation(&owner, &identifier(path).ok()?, head)
                    .ok()??;
                if !catalog.return_row(id).is_empty() || catalog.row_family(id).is_some() {
                    return None;
                }
                let (op, Payload::Scalar(input), Payload::Scalar(output)) =
                    catalog.strict_operation(id, &owner, head)?
                else {
                    return None;
                };
                let key = (op.parent, op.op);
                self.signatures.insert(key, (input, output));
                let value = if sequence::unit_arg(tail) {
                    ".lit .unit".into()
                } else {
                    let args = apply::Arguments::read(tail).ok()?;
                    let [(None, x)] = args.items.as_slice() else {
                        return None;
                    };
                    self.read(x)?
                };
                Some(format!(".request {key:?} ({value})"))
            }
            [head] => match head.kind() {
                K::IfExpression => {
                    let (arms, other) = control::branches(head, |c, b| Ok((c, b))).ok()?;
                    let mut result = self.read(&other?)?;
                    for (c, b) in arms.rev() {
                        result = format!(
                            ".branch ({}) ({}) ({result})",
                            self.read(&c)?,
                            self.read(&b)?
                        );
                    }
                    Some(result)
                }
                K::IdentifierExpression => {
                    let name = identifier(head).ok()?;
                    if matches!(name.as_str(), "true" | "false") {
                        return Some(".lit .bool".into());
                    }
                    let i = self.names.iter().position(|v| v.as_ref() == Some(&name))?;
                    Some(format!(".var {i}"))
                }
                K::IntegerLiteral => Some(".lit .int".into()),
                K::FloatLiteral => Some(".lit .float".into()),
                K::StringLiteral
                    if !head.children().any(|p| p.kind() == K::StringInterpolation) =>
                {
                    Some(".lit .str".into())
                }
                _ => None,
            },
            _ => None,
        }
    }
}

fn input(id: Id, cap: Option<Bound>) -> String {
    let upper = cap.map_or("none".to_string(), |x| format!("some {}", lower(x)));
    format!("({id},{upper})")
}

pub(in super::super) fn record(
    g: &Graph,
    d: &Driver<'_>,
    f: &Definition,
    params: &HashMap<String, Id>,
    root: Id,
    scheme: &Scheme,
) {
    REPORT.with_borrow_mut(|r| {
        let Some(r) = r else { return };
        let pending = r.pending.remove(&std::ptr::from_ref(g)).unwrap_or_default();
        // Building the prelude can also generalize definitions on this thread.
        if f.body.ancestors().last().unwrap().text() != r.source {
            return;
        }
        let (trial, units) = measure(g, d, f, params, root, scheme);
        let direct = pending
            .into_iter()
            .map(|(i, b)| format!("({i},{})", lower(b)))
            .collect::<Vec<_>>()
            .join(",");
        r.trials.push((trial, units, direct));
    })
}

fn measure(
    g: &Graph,
    d: &Driver<'_>,
    f: &Definition,
    params: &HashMap<String, Id>,
    root: Id,
    scheme: &Scheme,
) -> (String, Vec<Id>) {
    assert!(f.local_loop.is_none() && f.receiver.is_none() && f.clauses.is_empty());
    assert!(f.result.is_none() && !f.params.is_empty());
    assert!(g.calls.is_empty());
    let mut reader = Reader {
        d,
        names: Vec::new(),
        signatures: BTreeMap::new(),
    };
    let mut v = root;
    let mut row = 0;
    let mut header = Vec::new();
    let mut units = Vec::new();
    for param in &f.params {
        let a = g.ports[v].arrow.unwrap();
        let name = match param {
            Param::Unit => {
                units.push(a.input);
                None
            }
            Param::Pattern {
                node,
                computation: false,
                ..
            } => {
                assert_eq!(node.children().count(), 1, "annotated parameter");
                let id = node.first_child().unwrap();
                assert_eq!(id.kind(), K::IdentifierPattern);
                let name = identifier(&id).unwrap();
                assert_eq!(params[&name], a.input);
                Some(name)
            }
            _ => panic!("not a strict input"),
        };
        header.push(input(a.input, g.ports[a.input].upper));
        reader.names.push(name);
        row = a.latent;
        v = a.output;
    }
    let expression = reader
        .read(&f.body)
        .unwrap_or_else(|| panic!("unsupported {:?} {:#?}", f.body.text(), f.body));
    let signature = reader
        .signatures
        .iter()
        .map(|(k, (x, y))| format!("({k:?},{},{})", lower(*x), lower(*y)))
        .collect::<Vec<_>>()
        .join(",");
    let before: Vec<_> = g.ports.iter().map(|p| &p.before).collect();
    let bounds = g
        .ports
        .iter()
        .map(|p| lower(p.lower))
        .collect::<Vec<_>>()
        .join(",");
    let ops: Vec<_> = g
        .operations
        .iter()
        .map(|(i, k)| (*i, (k.parent, k.op)))
        .collect();
    let mut t = &scheme.ty;
    let mut formals = Vec::new();
    let mut requests = Vec::new();
    while let Ty::Arrow(arg, effects, out) = t {
        let Ty::Input(id, cap) = arg.as_ref() else {
            panic!("structured input {arg:?}")
        };
        formals.push(input(*id, *cap));
        assert!(
            effects.arguments.is_empty()
                && effects.families.is_empty()
                && effects.packets.is_empty()
        );
        if formals.len() < header.len() {
            assert!(effects.result.is_empty());
        }
        for effect in &effects.result {
            let Atom::Op(op, None) = effect else {
                panic!("unexpected effect {effect:?}")
            };
            requests.push((op.parent, op.op));
        }
        t = out;
    }
    let Ty::Output(ids, bound) = t else {
        panic!("unexpected result {t:?}")
    };
    // Conditions can carry the built-in junction delimiter. Supply
    // all of its keys so the checker can exclude any affected send.
    let mut masks: Vec<_> = g.handled.values().flatten().copied().collect();
    masks.sort_unstable();
    let trial = format!(
        "⟨⟨[{}],[{signature}]⟩,{expression},⟨{before:?},[{bounds}],{v},{:?},{ops:?},{row},{masks:?}⟩,[{}],⟨{ids:?},{},{requests:?}⟩⟩",
        header.join(","),
        g.rows,
        formals.join(","),
        lower(*bound)
    );
    (trial, units)
}

#[test]
fn check_structural_source() {
    let prelude = Prelude::standard().unwrap();
    let mut proof = String::from(
        "import Yulang.StructuralSourceInterface\nopen Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay\n",
    );
    let sources = [
        "our choose b x y = if b: x else: y",
        "our choose b = if b: 1 else: 2.5",
        "act ask:\n    our test: () -> bool\n    our read: int -> int\nour choose x = if ask::test(): ask::read x else: 1",
        "act ask:\n    our test: () -> bool\n    our read: int -> int\nour choose () = if ask::test(): ask::read 1 else: 3",
        "act ask:\n    our test: () -> bool\n    our read: int -> int\nour choose x = if ask::test(): ask::read (ask::read x) else: ask::read 3",
        "act ask:\n    our text: () -> str\nour choose b x = if b: ask::text() else: x",
        "act ask:\n    our read: int -> int\nour choose x = ask::read (if true: x else: 3)",
        "act ask:\n    our ratval: () -> rat\nour choose b = if b: ask::ratval() else: 2.5",
        "our choose b x = if b: x else: (if false: x else: true)",
        "our choose () = ()",
        "act read:\n    our get: () -> bool\nact send:\n    our get: bool -> str\nour choose b = if b: send::get (read::get()) else: \"ok\"",
        "act tick:\n    our run: () -> bool\nour choose () = if tick::run(): tick::run() else: false",
        "act ask:\n    our read: rat -> int\nour choose b x = ask::read (if b: x else: x)",
        "act ask:\n    our first: float -> int\n    our second: rat -> int\nour choose b x = if b: ask::first x else: ask::second x",
        "act ask:\n    our test: () -> bool\n    our read: int -> int\nour choose b x y = if (if b: ask::test() else: b): ask::read (if b: x else: y) else: 1",
    ];
    for (i, s) in sources.into_iter().enumerate() {
        REPORT.with_borrow_mut(|r| {
            *r = Some(Report {
                source: s,
                pending: HashMap::new(),
                trials: Vec::new(),
            })
        });
        prelude
            .compile_script(s.into())
            .unwrap_or_else(|e| panic!("{s} {e:?}"));
        let cases = REPORT.with_borrow_mut(|r| r.take().unwrap().trials);
        assert_eq!(cases.len(), 1, "{s}");
        proof.push_str(&format!(
            "private def d{i} : Trial := {}\nexample : check d{i} = true := by decide +kernel\n",
            cases[0].0
        ));
        let units = &cases[0].1;
        let recorded = &cases[0].2;
        proof.push_str(&format!(
            "private def limits{i} : Limits := [{recorded}]\nexample : direct d{i} {units:?} limits{i} := by decide +kernel\n"
        ));
        proof.push_str(&format!(
            "example : maximal d{i} {units:?} := by decide +kernel\n"
        ));
        // The only missing bare representation is Rat in the Int/Float
        // split. Its public numeric closure is still complete.
        let neg = if i == 1 { "¬ " } else { "" };
        proof.push_str(&format!(
            "example : {neg}exactTags d{i} := by decide +kernel\n"
        ));
    }
    // Single-channel changes. Also suppress a real input in *both* the
    // graph and the public output, leaving only the source to catch it.
    for damaged in [
        "{d0 with term := .branch (.var 1) (.var 1) (.var 2)}",
        "{d0 with term := .branch (.var 0) (.var 1) (.var 1)}",
        "{d0 with graph.before := d0.graph.before.set d0.graph.value []}",
        "{d0 with graph.before := d0.graph.before.set d0.graph.value [], publicResult.names := []}",
        "{d0 with formals := d0.formals.reverse}",
        "{d1 with publicResult.lower := ⟨8,false,false⟩}",
        "{d2 with graph.ops := d2.graph.ops.tail}",
        "{d2 with scope.signatures := d2.scope.signatures.tail}",
        "{d2 with graph.masked := d2.publicResult.requests}",
        "{d2 with scope.signatures := d2.scope.signatures.map (fun (k,x,_) => (k,x,x))}",
        "{d2 with publicResult.requests := d2.publicResult.requests.tail}",
        "{d2 with graph.rows := d2.graph.rows.set d2.graph.row []}",
        "{d2 with scope.inputs := [(0,none)], formals := [(0,none)]}",
        "{d4 with publicResult.requests := d4.publicResult.requests ++ d4.publicResult.requests}",
    ] {
        proof.push_str(&format!(
            "example : check {damaged} = false := by decide +kernel\n"
        ));
    }
    // The earlier replay admits all these simultaneous narrowings or
    // alterations to the binder. Each drops legal queries or admits
    // illegal ones, including a restriction on an unused parameter.
    for (change, units) in [
        (
            "{d0 with scope.inputs := [(0,some ⟨2,false,false⟩),(1,some ⟨1,false,false⟩),(2,none)], formals := [(0,some ⟨2,false,false⟩),(1,some ⟨1,false,false⟩),(2,none)]}",
            "[]",
        ),
        (
            "{d2 with scope.inputs := [(0,some ⟨0,false,false⟩)], formals := [(0,some ⟨0,false,false⟩)]}",
            "[]",
        ),
        ("d3", "[]"),
        (
            "{d9 with scope.inputs := [(0,none)], formals := [(0,none)]}",
            "[0]",
        ),
    ] {
        proof.push_str(&format!(
            "example : check {change} ∧ ¬ maximal {change} {units} := by decide +kernel\n"
        ));
    }
    // Removing the weaker Float requirement leaves the inferred Rat
    // upper bound intact. Losing the use is still observable.
    proof.push_str(
        "example : ¬ direct d13 [] (limits13.eraseIdx 1) := by decide +kernel\n\
         example : ¬ direct {d12 with graph.before := d12.graph.before.set 5 []} [] limits12 := by decide +kernel\n\
         example : ¬ direct d2 [] (limits2.set 0 (3,⟨2,false,false⟩)) := by decide +kernel\n",
    );
    // Query input, result and request bounds independently. Names
    // of operations come from declarations, not the inferred rows.
    let both = "(d13.scope.signatures.map Prod.fst)";
    for (id, inputs, result, requests, yes) in [
        (1, "[(0,⟨2,false,false⟩)]", 16, "[]", true),
        (1, "[(0,⟨2,false,false⟩)]", 8, "[]", false),
        (1, "[(0,⟨1,false,false⟩)]", 16, "[]", false),
        (
            13,
            "[(0,⟨2,false,false⟩),(1,⟨1,false,false⟩)]",
            1,
            both,
            true,
        ),
        (
            13,
            "[(0,⟨2,false,false⟩),(1,⟨8,false,false⟩)]",
            16,
            both,
            true,
        ),
        (
            13,
            "[(0,⟨2,false,false⟩),(1,⟨16,false,false⟩)]",
            16,
            both,
            false,
        ),
        (
            13,
            "[(0,⟨2,false,false⟩),(1,⟨8,false,false⟩)]",
            1,
            "[]",
            false,
        ),
        (
            0,
            "[(0,⟨2,false,false⟩),(1,⟨1,false,false⟩),(2,⟨8,false,false⟩)]",
            8,
            "[]",
            true,
        ),
        (
            0,
            "[(0,⟨2,false,false⟩),(1,⟨1,false,false⟩),(2,⟨8,false,false⟩)]",
            1,
            "[]",
            false,
        ),
    ] {
        let neg = if yes { "" } else { "¬ " };
        proof.push_str(&format!(
            "example : {neg}Question.answer ⟨{inputs},⟨{result},false,false⟩,{requests}⟩ d{id} := by decide +kernel\n"
        ));
    }
    if let Some(path) = std::env::var_os("YULANG_SOURCE_REPORT") {
        std::fs::write(path, proof).unwrap();
    }
}
