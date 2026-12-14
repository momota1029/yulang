//! §3.1, §5.2. The declared return type of the raw continuation
//! supplies the operands even before the enclosing function is called.
use super::*;

#[test]
fn two_resumptions_read_the_same_nested_field() {
    let src = r#"act q:
    our take: {child?: {x?:int}} -> int
our test r = catch q::take r:
    q::take {child:{x}}, k -> k x + k x
    q::take _, k -> 50
catch (test {}): q::take _, k -> 0
catch (test {child:{x:3,},}): q::take _, k -> 0"#;
    let (definition, _) = src.split_once("\ncatch ").unwrap();
    check(definition, &[("test", "{child?: {x?: int}} -> [q] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["50", "6"]);
}

#[test]
fn two_numeric_resumes_retain_the_action_row() {
    let src = r#"act q:
    our take: {x:int} -> int
our f r = catch q::take r:
    q::take {x}, k -> k x + k 1
catch (f {x:8,}): q::take _,k -> 0"#;
    let (definition, _) = src.split_once("\ncatch ").unwrap();
    check(definition, &[("f", "{x: int} -> [q] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["9"]);
}

#[test]
fn addition_of_text_resumes_concatenates() {
    let src = r#"act q:
    our take: {x:str} -> str
our f r = catch q::take r:
    q::take {x}, k -> k x + k "!"
catch (f {x:"hello",}): q::take _,k -> "bad""#;
    let (definition, _) = src.split_once("\ncatch ").unwrap();
    check(definition, &[("f", "{x: str} -> [q] str")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["\"hello!\""]
    );
}

#[test]
fn integer_resumes_divide_to_a_rational() {
    let src = r#"act q:
    our take: {x:int} -> int
our f r = catch q::take r:
    q::take {x}, k -> k x / k 2
catch (f {x:1,}): q::take _,k -> 0"#;
    let (definition, _) = src.split_once("\ncatch ").unwrap();
    check(definition, &[("f", "{x: int} -> [q] rat")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["1/2"]);
}

#[test]
fn an_intermediate_float_widens_the_next_result() {
    let src = r#"act q:
    our take: {x:int} -> int
our f r = catch q::take r:
    q::take {x}, k -> k x * 2.5 - k 1
catch (f {x:4,}): q::take _,k -> 0"#;
    let (definition, _) = src.split_once("\ncatch ").unwrap();
    check(definition, &[("f", "{x: int} -> [q] float")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["9.0"]);
}

#[test]
fn the_other_operand_can_emit_a_different_operation() {
    let src = r#"act q:
    our take: {x:int} -> int
act a:
    our get: () -> int
our f r = catch q::take r:
    q::take {x}, k -> k x + a::get()
catch (f {x:9,}):
    q::take _,k -> 0
    a::get(),k -> k 3"#;
    let (definition, _) = src.split_once("\ncatch ").unwrap();
    check(definition, &[("f", "{x: int} -> [a, q] int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["12"]);
}
