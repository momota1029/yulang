//! DispatchRegisters.Audit. The Lean side regenerates both input
//! orders. Dropping a missing tag or a blocked jump changes the table.
use super::{Base, ScalarTag as Tag};

fn tag(value: Tag) -> String {
    match value {
        Tag::Exact(b) => format!(".exact .{}", b.name()),
        Tag::Upper(Some(b)) => format!(".upper (some .{})", b.name()),
        Tag::Upper(None) => ".upper none".into(),
    }
}

#[test]
fn check_dispatch_traces_registers() {
    let Some(path) = std::env::var_os("YULANG_REGISTER_REPORT") else {
        return;
    };
    let bases = [Base::Int, Base::Str, Base::Bool, Base::Rat, Base::Float];
    let keys: Vec<_> = std::iter::once(None).chain(bases.map(Some)).collect();
    let tags: Vec<_> = bases
        .map(Tag::Exact)
        .into_iter()
        .chain(keys.iter().copied().map(Tag::Upper))
        .collect();
    let mut out = String::from(
        "import Yulang.DispatchRegisters\nopen Yulang.UnifiedInference.DispatchRegisters.Audit\n",
    );
    for damage in ["", "lost", "frame", "jump"] {
        let mut rows = Vec::new();
        for &t in &tags {
            let mut chosen: Vec<_> = keys.iter().map(|&b| tag(t.recover(b))).collect();
            let mut fixed = t.prepare(true);
            let mut jumps: Vec<_> = tags.iter().map(|&s| t.accepts(s)).collect();
            match (t, damage) {
                (Tag::Upper(None), "lost") => chosen[5] = tag(t),
                (Tag::Upper(Some(Base::Float)), "frame") => fixed = Tag::Upper(None),
                (Tag::Upper(Some(Base::Float)), "jump") => jumps[0] = true,
                _ => (),
            }
            rows.push(format!(
                "({}, [{}], [{}, {}, {}], {jumps:?})",
                tag(t),
                chosen.join(","),
                tag(t.prepare(false)),
                tag(fixed),
                tag(t.reentrant()),
            ));
        }
        out.push_str(&format!(
            "example : check [{}] = {} := by decide +kernel\n",
            rows.join(",\n"),
            damage.is_empty(),
        ));
    }
    std::fs::write(path, out).unwrap();
}

#[test]
fn lazy_selection_preserves_scalar_tags_and_payloads() {
    use super::{Data, Expr};
    let bases = [Base::Int, Base::Str, Base::Bool, Base::Rat, Base::Float];
    let selections = || std::iter::once(None).chain(bases.map(Some));
    let inputs = bases
        .into_iter()
        .map(Tag::Exact)
        .chain(selections().map(Tag::Upper));
    for input in inputs {
        for selected in selections() {
            let mut value = input.data(Expr::Read(37));
            value.recover_representation(|| {
                assert!(!matches!(
                    input.bound(),
                    Some(Base::Bool | Base::Str | Base::Float)
                ));
                selected
            });
            assert_eq!(tag(value.scalar_tag()), tag(input.recover(selected)));
            assert!(matches!(
                value,
                Data::Scalar(_, Expr::Read(37)) | Data::Inferred(Expr::Read(37), _)
            ));
        }
    }
    let mut other = Data::Never(None);
    other.recover_representation(|| panic!("no scalar payload"));
    assert!(matches!(other, Data::Never(None)));
}
