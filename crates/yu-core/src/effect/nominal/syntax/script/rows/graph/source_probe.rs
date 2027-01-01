//! Inspect strict scalar definitions and their solved interfaces independently.
mod code;
pub(in super::super) mod events;
pub(in super::super) mod orders;
pub(in super::super) mod partial;
mod runs;
mod sequences;
use super::*;
use crate::effect::bytecode::{Program as ByteProgram, Word};
use crate::effect::nominal::syntax::{
    Prelude, binders,
    branch::condition,
    expressions::{number, strip},
    format, list,
    message::Part,
};
use crate::recursive::branch::Value;
use code::Expr as BodyExpr;
use routes::observations::scc::lower;
use std::cell::RefCell;
use std::collections::BTreeMap;

struct Report {
    source: &'static str,
    active: Option<*const Graph>,
    slots: HashMap<Id, usize>,
    events: Vec<events::Event>,
    pending: HashMap<*const Graph, Vec<(Id, Bound)>>,
    trials: Vec<Measurement>,
}

pub(in super::super) fn recording() -> bool {
    // These observers explicitly ask for the discarded graph history.
    REPORT.with_borrow(Option::is_some)
        || sequences::recording()
        || upper_probe::recording()
        || representations::recording()
}

struct Measurement {
    name: String,
    source_and_graph: String,
    program: ByteProgram,
    sites: Vec<usize>,
    events: Vec<events::Event>,
    generalized: String,
    units: Vec<Id>,
    direct: String,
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
    fn read(&mut self, body: &Node) -> Option<BodyExpr> {
        let expr = condition::body(body.clone()).ok()?;
        if one(&expr, K::ParenthesizedExpression).is_ok_and(|unit| unit.first_child().is_none()) {
            return Some(BodyExpr::Lit(Word::Unit));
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
                    BodyExpr::Lit(Word::Unit)
                } else {
                    let args = apply::Arguments::read(tail).ok()?;
                    let [(None, x)] = args.items.as_slice() else {
                        return None;
                    };
                    self.read(x)?
                };
                Some(BodyExpr::Request(
                    head.text_range().start().into(),
                    key,
                    Box::new(value),
                ))
            }
            [head] => match head.kind() {
                K::IfExpression => {
                    let (arms, other) = control::branches(head, |c, b| Ok((c, b))).ok()?;
                    let mut result = self.read(&other?)?;
                    for (c, b) in arms.rev() {
                        result = BodyExpr::Branch(
                            Box::new(self.read(&c)?),
                            Box::new(self.read(&b)?),
                            Box::new(result),
                        );
                    }
                    Some(result)
                }
                K::IdentifierExpression => {
                    let name = identifier(head).ok()?;
                    if matches!(name.as_str(), "true" | "false") {
                        return Some(BodyExpr::Lit(Word::Scalar(Value::Bit(name == "true"))));
                    }
                    let i = self.names.iter().position(|v| v.as_ref() == Some(&name))?;
                    Some(BodyExpr::Var(i))
                }
                K::IntegerLiteral => {
                    Some(BodyExpr::Lit(Word::Scalar(Value::Num(number(head).ok()?))))
                }
                K::FloatLiteral => Some(BodyExpr::Lit(Word::Scalar(Value::float(
                    list::float(head).ok()?,
                )))),
                K::StringLiteral => {
                    let mut text = String::new();
                    for part in format::parts(head).ok()? {
                        let Part::Text(t) = part else { return None };
                        text.push_str(&t);
                    }
                    Some(BodyExpr::Lit(Word::Scalar(Value::Text(text.into()))))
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
    params: &LexicalPorts,
    root: Id,
    scheme: &Scheme,
) {
    sequences::record(f, scheme);
    REPORT.with_borrow_mut(|r| {
        let Some(r) = r else { return };
        let pending = r.pending.remove(&std::ptr::from_ref(g)).unwrap_or_default();
        // Building the prelude can also generalize definitions on this thread.
        if f.body.ancestors().last().unwrap().text() != r.source {
            return;
        }
        let stmt = f
            .body
            .ancestors()
            .find(|n| n.kind() == K::BindingStatement)
            .unwrap();
        let pat = stmt.first_child().unwrap().first_child().unwrap();
        let names = binders::names(&pat).unwrap();
        assert_eq!(names.len(), 1);
        let name = names.into_iter().next().unwrap();
        assert!(r.active.is_none());
        let events = std::mem::take(&mut r.events);
        let program = events::program(&events, &r.slots);
        let (source_and_graph, sites, units) = measure(g, d, f, params, root);
        let generalized = interface(scheme);
        let direct = pending
            .into_iter()
            .map(|(i, b)| format!("({i},{})", lower(b)))
            .collect::<Vec<_>>()
            .join(",");
        r.trials.push(Measurement {
            name,
            source_and_graph,
            program,
            events,
            sites,
            generalized,
            units,
            direct,
        });
    })
}

fn measure(
    g: &Graph,
    d: &Driver<'_>,
    f: &Definition,
    params: &LexicalPorts,
    root: Id,
) -> (String, Vec<usize>, Vec<Id>) {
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
        let a = g.arrow_at(v).unwrap();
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
                assert_eq!(params.get(&name), Some(&a.input));
                Some(name)
            }
            _ => panic!("not a strict input"),
        };
        header.push(input(a.input, g.ports[a.input].upper));
        reader.names.push(name);
        row = a.latent;
        v = a.output;
    }
    let body = reader
        .read(&f.body)
        .unwrap_or_else(|| panic!("unsupported {:?} {:#?}", f.body.text(), f.body));
    let mut sites = Vec::new();
    let expression = body.tree(&mut sites);
    let signature = reader
        .signatures
        .iter()
        .map(|(k, (x, y))| format!("({k:?},{},{})", lower(*x), lower(*y)))
        .collect::<Vec<_>>()
        .join(",");
    let before: Vec<_> = g.before.rows(g.ports.len());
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
    // Conditions can carry the built-in junction delimiter. Supply
    // all of its keys so the checker can exclude any affected send.
    let mut masks: Vec<_> = g.handled.values().flatten().copied().collect();
    masks.sort_unstable();
    let parts = format!(
        "⟨[{}],[{signature}]⟩,{expression},⟨{before:?},[{bounds}],{v},{:?},{ops:?},{row},{masks:?}⟩",
        header.join(","),
        g.rows,
    );
    (parts, sites, units)
}

// For this fragment Scheme::open reads the arrow spine without
// opening a template, captured slots or extra typing obligations.
fn interface(scheme: &Scheme) -> String {
    assert!(scheme.captures.is_none() && scheme.template.is_none());
    assert!(scheme.weak_names.is_empty() && scheme.pure_rows.is_empty());
    assert!(
        scheme.arithmetic.is_empty() && scheme.elements.is_empty() && scheme.displays.is_empty()
    );
    assert!(scheme.error_lifts.is_empty());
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
        if matches!(out.as_ref(), Ty::Arrow(..)) {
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
    format!(
        "[{}],⟨{ids:?},{},{requests:?}⟩",
        formals.join(","),
        lower(*bound)
    )
}

#[test]
fn check_structural_source() {
    let prelude = Prelude::standard().unwrap();
    let mut proof = String::from(
        "import Yulang.StructuralSourcePhysical\nopen Yulang.UnifiedInference.ArrowPackets.Windows\nopen Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay\n",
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
                active: None,
                slots: HashMap::new(),
                events: Vec::new(),
                pending: HashMap::new(),
                trials: Vec::new(),
            })
        });
        let script = prelude
            .compile_script(s.into())
            .unwrap_or_else(|e| panic!("{s} {e:?}"));
        let cases = REPORT.with_borrow_mut(|r| r.take().unwrap().trials);
        let [case] = cases.as_slice() else {
            panic!("expected a unique trial for {s}")
        };
        let [(name, scheme)] = script.schemes() else {
            panic!("expected a unique export for {s}")
        };
        assert_eq!(name, &case.name);
        let published = interface(scheme);
        assert_eq!(
            published, case.generalized,
            "public interface changed for {s}"
        );
        proof.push_str(&format!(
            "private def r{i} : Reading := ⟨{},{published}⟩\nprivate def d{i} := r{i}.trial\nprivate theorem checked{i} : check d{i} = true := by decide +kernel\n",
            case.source_and_graph
        ));
        let units = &case.units;
        let recorded = &case.direct;
        proof.push_str(&format!(
            "private def limits{i} : Limits := [{recorded}]\nexample : direct d{i} {units:?} limits{i} := by decide +kernel\n"
        ));
        proof.push_str(&format!(
            "private theorem maximal{i} : maximal d{i} {units:?} := by decide +kernel\n\
             example {{n}} (l r : Reading.Clients n) (cut : Nat) : ∃ I, r{i}.infer l r cut = some I ∧ r{i}.Published {units:?} I :=\n  r{i}.certified l r cut {units:?} checked{i} maximal{i}\n"
        ));
        let ops = code::instructions(&case.program);
        let sites = &case.sites;
        let visits = events::report(&case.events);
        proof.push_str(&format!(
            "private def ops{i} : List Reading.Instruction := [{ops}]\n\
             private def sites{i} : List Nat := {sites:?}\n\
             private def visits{i} : List Reading.Event := [{visits}]\n\
             private theorem matched{i} : r{i}.checkEvents ops{i} sites{i} visits{i} := by decide +kernel\n\
             private theorem code{i} : r{i}.checkCode ops{i} := r{i}.code ops{i} sites{i} visits{i} matched{i}\n\
             example : Reading.decode ops{i} = some r{i}.body := by rfl'\n\
             example {{n}} (l r : Reading.Clients n) (cut : Nat) :=\n  r{i}.sound ops{i} code{i} l r cut {units:?} checked{i} maximal{i}\n"
        ));
        proof.push_str(&format!(
            "private theorem atlas{i} {{n}} (l r : Reading.Clients n) (cut : Nat) :\n\
             r{i}.Verified ops{i} sites{i} visits{i} matched{i} {units:?} l r cut :=\n  \
             r{i}.verified ops{i} sites{i} visits{i} matched{i} {units:?} l r cut checked{i} maximal{i}\n"
        ));
        runs::record(i, case, &mut proof);
        code::alterations(&case.program, i, &mut proof);
        events::alterations(&case.events, i, &mut proof);
        // The only missing bare representation is Rat in the Int/Float
        // split. Its public numeric closure is still complete.
        let neg = if i == 1 { "¬ " } else { "" };
        proof.push_str(&format!(
            "example : {neg}exactTags d{i} := by decide +kernel\n"
        ));
    }
    proof.push_str(
        r#"
-- The graph does not distinguish the payloads of same-tag literals.
-- Execute the actual emitted expression with concrete arguments as well.
example : r1.observe [.bool true] 20 0 = some (.done (.leaf (.int 1))) := by rfl'
example : r1.observe [.bool false] 20 0 =
    some (.done (.leaf (.float (Yulang.Binary64.ofWord 0x4004000000000000)))) := by rfl'
example : r8.observe [.bool false, .bool false] 20 0 =
    some (.done (.leaf (.bool true))) := by rfl'
example : r10.observe [.bool false] 20 0 = some (.done (.leaf (.str "ok"))) := by rfl'
example : (match r6.observe [.int 42] 20 0 with
  | some (.request _ (.leaf (.int x)) _) => some x
  | _ => none) = some 42 := by rfl'

-- The program under test is the array read back from Term::cells.
open Yulang.UnifiedInference.ArrowPackets.Windows
example : Bytecode.drive (Reading.runtime 0) 20
    (r1.launch ops1 code1 (Reading.inputs [.bool true])) = .done (.leaf (.int 1)) := by rfl'
example : Bytecode.drive (Reading.runtime 0) 20
    (r10.launch ops10 code10 (Reading.inputs [.bool false])) = .done (.leaf (.str "ok")) := by rfl'
example : (match Bytecode.drive (Reading.runtime 0) 20
    (r6.launch ops6 code6 (Reading.inputs [.int 42])) with
  | .request _ (.leaf (.int x)) _ => some x
  | _ => none) = some 42 := by rfl'

private def q1 : Question := ⟨[(0,⟨2,false,false⟩)],⟨16,false,false⟩,[]⟩
example : r1.fits q1 [.bool true] := by decide +kernel
example : ¬ r1.fits q1 [.int 1] := by decide +kernel
example : ¬ r1.fits q1 [] := by decide +kernel
example : ¬ r1.fits q1 [.bool false,.bool true] := by decide +kernel
"#,
    );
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

// Compare the ordered graph edits of two opening interpreters before
// solving can absorb redundant edges or merge the endpoints.
impl Graph {
    pub(in super::super) fn opening_trace(&self) -> impl PartialEq + std::fmt::Debug + use<> {
        let ports = self
            .ports
            .iter()
            .map(|p| (p.lower, p.upper, p.item_origin, p.branch_join()))
            .collect::<Vec<_>>();
        (ports, self.pending.clone())
    }
}
