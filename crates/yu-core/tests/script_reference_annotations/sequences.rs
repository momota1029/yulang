//! §4.6, §6.5. Both sides of the callback must fit an established cell.
use super::*;

#[test]
fn sequence_centers_preserve_the_element_and_reference_row() {
    let lib = Prelude::standard().unwrap();
    for ty in [
        "list float",
        "array str",
        "list (int, int)",
        "list (array int)",
    ] {
        let src = format!("pub read (r:ref _ ({ty})) = r.get()");
        let (_, types) = lib.inspect_script(src.into()).unwrap();
        assert_eq!(
            types,
            [("read".into(), Some(format!("ref 'e ({ty}) -> ['e] {ty}")))]
        );
    }
}

#[test]
fn a_reference_holds_the_entire_stored_sequence_fixed() {
    let lib = Prelude::standard().unwrap();
    for (stored, needed, init) in [
        ("list int", "list float", "[1]"),
        ("array int", "list int", "[1]"),
        ("list int", "array int", "[1]"),
        ("list (array int)", "list (list int)", "[[1]]"),
        ("list (list int)", "list (array int)", "[[1]]"),
        ("list (int,int)", "list (int,int,int)", "[(1,2)]"),
    ] {
        for call in ["read &xs", "my cold()=read &xs\n7"] {
            let src =
                format!("my read (r:ref _ ({needed}))=r.get()\nmy $xs:{stored}={init}\n{call}");
            let error = lib.compile_script(src.clone().into()).err().unwrap();
            if needed == "list (int,int,int)" {
                // A call may report the tuple width directly. In an
                // uncalled function this is a failed interval check.
                assert!(
                    matches!(error.cause, Cause::Arity | Cause::InconsistentTypes),
                    "{src}: {error:?}"
                );
            } else {
                assert_eq!(error.cause, Cause::InconsistentTypes, "{src}");
            }
        }
    }
}

#[test]
fn aliases_and_conditional_references_keep_every_write_constraint() {
    let lib = Prelude::standard().unwrap();
    for source in [
        "my push (r:ref _ (list int))=r.update (\\v -> v+[1])\nmy $xs=[2]\npush &xs\nmy v:array int = $xs\nv",
        "my read (r:ref _ (list float))=r.get()\nmy $xs:list float=[1.0]\nmy $ys:array float=[2.0]\nread (if true: &xs else: &ys)",
        "type pairs=list (int,int)\nmy bad(r:ref _ pairs)=r.update (\\_ -> [(1,false)])\n7",
        "my $xs:list int=[1]\nmy a:ref _ _ = &xs\na.update (\\_ -> [true])",
        r#"my read(r:ref _ (list float))=r.get()
my bad=ref {run: \f -> {f ["bad"]; ()}}
read bad"#,
    ] {
        let error = lib.compile_script(source.into()).err().unwrap();
        assert_eq!(error.cause, Cause::InconsistentTypes, "{source}");
    }
}
