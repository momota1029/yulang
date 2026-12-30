use super::*;

fn save(body: &str) -> Function {
    let lib = Prelude::standard().unwrap();
    let image = lib.compile_script(format!("pub f {body}").into()).unwrap();
    Function::capture(&image.schemes()[0].1, None).unwrap()
}

#[test]
fn a_shape_cannot_supply_a_sibling_scalar() {
    let mut bad = save("x=(x,x)");
    let Part::Tuple(layout, _) = bad.signature.parts[1] else {
        unreachable!()
    };
    bad.signature.parts[2] = Part::Output(vec![layout], Union::NEVER);
    assert!(bad.restore(None).is_none());

    let mut bad = save("x=([],x)");
    let Part::List(center, ..) = bad.signature.parts[2] else {
        unreachable!()
    };
    bad.signature.parts[4] = Part::Output(vec![center], Union::NEVER);
    assert!(bad.restore(None).is_none());
}

#[test]
fn both_the_interval_and_its_witness_must_survive() {
    let mut bad = save("(x:list int)=x");
    bad.signature.parts[1] = Part::Output(Vec::new(), Union::atom(Base::Float));
    assert!(bad.restore(None).is_none());

    let mut bad = save("x=[x]");
    let Part::List(id, ..) = &mut bad.signature.parts[1] else {
        unreachable!()
    };
    *id = usize::MAX;
    assert!(bad.restore(None).is_none());

    let mut bad = save("x=[x]");
    bad.signature.parts[2] = Part::Output(vec![0, 0], Union::NEVER);
    assert!(bad.restore(None).is_none());
}

#[test]
fn only_complete_canonical_products_can_be_read() {
    let mut bad = save("x=(x,x)");
    let Part::Tuple(id, _) = &mut bad.signature.parts[1] else {
        unreachable!()
    };
    *id = usize::MAX;
    assert!(bad.restore(None).is_none());

    let mut bad = save("x=(x,x)");
    bad.signature.parts.pop();
    assert!(bad.restore(None).is_none());

    let mut bad = save("x={z:x,y:1}");
    let Part::Record(_, names) = &mut bad.signature.parts[1] else {
        unreachable!()
    };
    names.reverse();
    assert!(bad.restore(None).is_none());

    let mut bad = save("x=(x,x)");
    bad.signature.parts.push(Part::Output(vec![], Union::NEVER));
    assert!(bad.restore(None).is_none());
}

#[test]
fn nesting_is_bounded_before_construction() {
    let mut bad = save("x=[x]");
    let Part::List(center, ..) = bad.signature.parts[1] else {
        unreachable!()
    };
    bad.signature.parts.splice(
        1..1,
        (0..MAX_DEPTH).map(|_| Part::List(center, Kind::Literal, Origin::Construction, None)),
    );
    assert!(bad.restore(None).is_none());
}
