//! Only the program's owning module can inspect the graph that would
//! survive a round trip. No invocation, host operation or derived native
//! plan is part of the disk format.
use super::{Program, Shape};

impl super::super::Program {
    pub(in super::super::super) fn encode(&self, writer: impl std::io::Write) -> Option<()> {
        let p = &self.0;
        if !p.rules.is_empty()
            || !p.terminals.actions.is_empty()
            || !p.terminals.sites.is_empty()
            || !bounded_shapes(p)
        {
            return None;
        }
        postcard::to_io(p, writer).ok()?;
        Some(())
    }

    pub(in super::super::super) fn decode(bytes: &[u8]) -> Option<Self> {
        let (p, rest) = postcard::take_from_bytes(bytes).ok()?;
        rest.is_empty().then_some(Self(p))
    }
}

// Shape is the only recursive part of the encoding. A DAG can expand
// into a large tree. Bound both recursion and repeated edges before
// committing to serialization, including the cost to read it back.
fn bounded_shapes(p: &Program) -> bool {
    fn visit(shape: &Shape, depth: usize, remaining: &mut usize) -> bool {
        if depth == 0 || *remaining == 0 {
            return false;
        }
        *remaining -= 1;
        let mut child = |s: &Shape| visit(s, depth - 1, remaining);
        match shape {
            Shape::Number(_) | Shape::Dense(_) | Shape::Callback(_) => true,
            Shape::Reference(s) | Shape::List(s) => child(s),
            Shape::Record(fields) => fields
                .iter()
                .filter_map(|field| field.shape.as_ref())
                .all(child),
            Shape::Variant(cases) => cases.iter().all(|(_, s)| child(s)),
            Shape::Structure(xs) | Shape::Tuple(xs) => xs.iter().flatten().all(child),
        }
    }
    let mut remaining = 65536;
    p.conversions
        .iter()
        .chain(p.initial.iter().flatten())
        .chain(
            p.ports
                .iter()
                .flat_map(|port| port.argument.iter().chain(&port.reply)),
        )
        .chain(
            p.functions
                .iter()
                .flat_map(|f| f.lists.iter().map(|(_, s)| s)),
        )
        .all(|s| visit(s, 48, &mut remaining))
}

#[cfg(test)]
mod tests {
    use super::super::super::{Prelude, Program};
    use super::{Shape, bounded_shapes};
    use std::sync::Arc;

    fn round_trip(text: &str, expected: &[u8]) {
        let lib = Prelude::standard().unwrap();
        let p = lib.compile_cps_program_at(text.into(), None).unwrap();
        let mut bytes = Vec::new();
        p.encode(&mut bytes).unwrap();
        let restored = Program::decode(&bytes).unwrap();
        assert_eq!(p.run(65536).unwrap(), expected);
        assert_eq!(restored.run(65536).unwrap(), expected);
        assert_eq!(restored.run(65536).unwrap(), expected);
        bytes.push(0);
        assert!(Program::decode(&bytes).is_none());
    }

    #[cfg(feature = "ssa")]
    #[test]
    fn loop_plans_are_local_to_each_loaded_program() {
        let src = r"act out:
    our give: int -> ()
my numbers n =
    for i in 0..<n: out::give i
my total(x: [out] _, s: int) = catch x:
    out::give v, k -> if v < 5: total(k (), s+v) else: s
    _ -> s
say: total(numbers 64, 7)";
        let p = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(src.into(), None)
            .unwrap();
        let mut bytes = Vec::new();
        p.encode(&mut bytes).unwrap();
        let check = |program: &Program, builds, hits| {
            let (answer, r) = program.evaluate_ssa(65536).unwrap();
            assert_eq!(answer, b"17\n");
            assert_eq!((r.ssa_plan_builds, r.ssa_plan_hits), (builds, hits));
        };
        check(&p, 1, 0);
        let mut warm = Vec::new();
        p.encode(&mut warm).unwrap();
        assert_eq!(bytes, warm);
        let restored = Program::decode(&warm).unwrap();
        check(&restored, 1, 0);
        check(&p, 0, 1);
        check(&restored, 0, 1);
    }

    #[test]
    fn both_encodings_of_a_converted_list_argument_preserve_the_caller() {
        use super::super::{Instr, Src};

        let source = r"my grow(a:list float, i:int): list float = a+[i+0.5]
my initial = [12.0]
say: (0..<3).fold initial grow
say initial";
        let expected = b"[12.0, 0.5, 1.5, 2.5]\n[12.0]\n";
        round_trip(source, expected);
        // Encode the previous form, which read the raw list by copy.
        let mut program = Prelude::standard()
            .unwrap()
            .compile_cps_program_at(source.into(), None)
            .unwrap();
        let mut count = 0;
        for op in &mut program.0.code {
            if let Instr::Cast(_, x, _) = op
                && let Src::Take(i) = *x
            {
                *x = Src::Local(i);
                count += 1;
            }
        }
        assert!(count > 0);
        let mut bytes = Vec::new();
        program.encode(&mut bytes).unwrap();
        let old = Program::decode(&bytes).unwrap();
        assert_eq!(old.run(65536).unwrap(), expected);
    }

    #[test]
    fn a_bare_instance_and_its_constructor_keep_the_same_layout() {
        round_trip(
            "struct marker {} derives Eq\nsay (marker == marker, (marker {}) == marker)",
            b"(true, true)\n",
        );
    }

    #[test]
    fn a_local_numeric_dictionary_follows_the_lexical_captures_on_disk() {
        round_trip(
            r"my f n =
    my g x = (n + x, n)
    (g 1, n + 1.0)
say: f 3
say: f (3/2)",
            b"((4.0, 3), 4.0)\n((2.5, 3/2), 2.5)\n",
        );
    }

    #[test]
    fn tagged_callback_grants_survive_image_loading() {
        round_trip(
            r"pub act ask:
    our get: () -> int
my inside (a:[ask] _) = catch a: ask::get(), k -> k 1
my outside (a:[ask] _) = catch a: ask::get(), k -> k 42
my emit () = ask::get()
pub both (x: :f (() -> [ask] int) | :g (() -> int)) = case x:
    :f f -> inside (f())
    :g g -> inside (g())
say: outside (both (:f emit))
say: outside (both (:g emit))",
            b"1\n42\n",
        );
    }

    #[test]
    fn collection_comparisons_keep_the_element_dictionary() {
        round_trip(
            r#"struct item {v:int, memo:str}
impl Eq item:
    our x.eq y = x.v == y.v
my x = item {v:1,memo:"first"}
my y = item {v:1,memo:"other"}
my xs = [nil, just x]
case xs:
    [nil, just a] -> say: [just a, nil] == [just y, nil]
    _ -> say false
say: [just y, nil] == [just x, nil]
say: [just y, nil] == [nil, just x]"#,
            b"true\ntrue\nfalse\n",
        );
    }

    #[test]
    fn continuations_and_numeric_constants_survive_only_as_code_and_values() {
        round_trip(
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../tools/continuations/cps/workloads/state.yu"
            )),
            b"7\n",
        );
        round_trip(
            r#"act choose:
    our get: () -> int
my resume(action: [choose] _) = catch action:
    choose::get(), k -> k
    v -> (\_ -> v)
my f = resume: 10 + choose::get()
say (f 2, f 3, 1/3, 1.0/(-0.0))"#,
            b"(12, 13, 1/3, -inf)\n",
        );
    }

    #[test]
    fn a_deep_or_exponentially_shared_shape_stays_in_memory() {
        let mut p = Program::default();
        let base = Shape::Number(crate::interval::Base::Int);
        p.0.conversions
            .push((0..100).fold(base.clone(), |s, _| Shape::List(Arc::new(s))));
        assert!(!bounded_shapes(&p.0));
        p.0.conversions[0] = (0..20).fold(base, |s, _| {
            Shape::Tuple(Arc::from([Some(s.clone()), Some(s)]))
        });
        assert!(!bounded_shapes(&p.0));
    }
}
