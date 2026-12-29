//! §6.5. The argument of a supplied function is converted at each
//! invocation with the rules of the original application.
use super::*;

#[test]
fn a_callback_keeps_the_callers_rules_across_a_second_module() {
    check(
        r"struct U {raw:int}
my u=U {raw:7}
my us:list U=[u, U {raw:8}]
my inc(n:int)=n+1
my use(f:U -> int) = f u
cast(x:U): int=x.raw + 100
mod a:
    cast(x:U): int=x.raw + 10
    pub f()=(us.map inc, us.map (\(x:int) -> x+1), use inc)
(a::f(), us.map inc, us[0].raw)",
        &[("a::f", "() -> (list int, list int, int)")],
        &["(([18, 19], [18, 19], 18), [108, 109], 7)"],
    );
}

#[test]
fn scalar_columns_reach_nominal_inputs_of_both_callback_forms() {
    check(
        r"struct U {raw:int}
my h(x:U)=x.raw+1
my xs:list int=[7,8]
mod a:
    cast(x:int): U=U {raw:x+10}
    pub f()=(xs.map h,xs.map (\v -> h v))
(a::f(), xs)",
        &[("a::f", "() -> (list int, list int)")],
        &["(([18, 19], [18, 19]), [7, 8])"],
    );
}

#[test]
fn products_are_converted_per_call_without_changing_the_input_rows() {
    check(
        r"struct U {raw:int}
my g(p:{x:int})=p.x+1
my add(p:(int,int))=p.0+p.1
my u=U {raw:7}
my xs:list {x:U,y:int}=[{x:u,y:2}]
my ps:list (U,int)=[(u,2)]
my send f v=f v
mod a:
    cast(x:U): int=x.raw+10
    pub f()=(xs.map g,ps.map add,send g xs[0])
(a::f(),xs[0].x.raw)",
        &[("a::f", "() -> (list int, list int, int)")],
        &["(([18], [19], 18), 7)"],
    );
}

#[test]
fn input_and_result_conversions_can_come_from_different_scopes() {
    check(
        r"struct U {raw:int}
my step(x:U)=U {raw:x.raw+1}
my use(f:int -> int)=f 7
cast(n:int): U=U {raw:n+200}
mod a:
    cast(x:U): int=x.raw+10
    pub f()=use step
a::f()",
        &[("a::f", "() -> int")],
        &["218"],
    );
}

#[test]
fn a_rule_needs_both_a_visible_path_and_the_right_input_shape() {
    for src in [
        r"struct U {raw:int}
my inc(n:int)=n+1
my xs:list U=[U {raw:7}]
mod a:
    cast(x:U): int=x.raw+10
    pub f()=xs.map inc
xs.map inc",
        r"struct U {raw:int}
struct R {x:U}
my xs:list R=[R {x:U {raw:7}}]
cast(x:U): int=x.raw+10
my g(p:{x:int})=p.x+1
xs.map g",
        r"struct U {raw:int}
my inc(n:int)=n+1
my send f v=f v
cast(x:U): int=x.raw+10
send inc true",
    ] {
        let err = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .expect(src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}
