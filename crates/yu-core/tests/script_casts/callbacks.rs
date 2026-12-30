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

#[test]
fn a_forwarder_keeps_the_callback_domain_until_the_actual_call() {
    check(
        r#"struct U {raw:int}
cast(x:U): int=x.raw+100
my pass x=x
my get x y=x
my apply f x=f x
my inc (i:int)=i+1
my u=U {raw:7}
my us:list U=[u]
((pass inc) u, us.map (pass inc), (get inc false) u, us.map (apply pass inc), u.raw)"#,
        &[],
        &["(108, [108], 108, [108], 7)"],
    );
    check(
        r#"struct U {raw:int}
my pass x=x
my inc (i:int)=i+1
my u=U {raw:7}
my xs:list U=[u]
cast(x:U): int=x.raw+100
mod a:
    cast(x:U): int=x.raw+10
    pub g()=xs.map (pass inc)
(a::g(),xs.map (pass inc),u.raw)"#,
        &[("a::g", "() -> list int")],
        &["([18], [108], 7)"],
    );
    check(
        r#"struct U {raw:int}
my pass x=x
my inc (i:int)=i+1
my u=U {raw:7}
cast(x:U): int=x.raw+100
mod a:
    cast(x:U): int=x.raw+10
    pub f=pass (\v -> inc v)
a::f u"#,
        &[("a::f", "int -> int")],
        &["18"],
    );
}

#[test]
fn mixed_products_keep_their_own_tags_at_each_callback_call() {
    check(
        r#"struct U {raw:int}
cast(x:int): U=U {raw:x+10}
my u=U {raw:2}
my f (p:(U,int))=p.0.raw
my echo a=\p -> a p
my go()=
    my g=echo f
    (g (7,4), g (u,4))
go()"#,
        &[],
        &["(17, 2)"],
    );
    check(
        r#"struct U {raw:int}
cast(x:int): U=U {raw:x+10}
my u=U {raw:2}
my f (p:((U,int),int))=p.0.0.raw
my echo a=\p -> a p + p.1
my go()=
    my g=echo f
    (g ((u,3),4),g ((7,3),4))
go()"#,
        &[],
        &["(6, 21)"],
    );
    check(
        r#"struct U {raw:int}
cast(x:int): U=U {raw:x+10}
my u=U {raw:2}
my f (p:{x:U,y:int})=p.x.raw
my echo a=\p -> a p
my go()=
    my g=echo f
    (g {y:4,x:7},g {x:u,y:4})
go()"#,
        &[],
        &["(17, 2)"],
    );
    check(
        r#"struct U {raw:int}
cast(x:int): U=U {raw:x+10}
my u=U {raw:2}
my f (p:(U,int))=p.0.raw
my pass x=x
my echo a=\p -> a p
my go()=
    my g=pass (echo f)
    (g (7,4),g (u,4),g (3,4))
go()"#,
        &[],
        &["(17, 2, 13)"],
    );
}

#[test]
fn reopening_a_value_prefix_keeps_the_lexical_callback_conversion() {
    check(
        r#"struct U {raw:int}
cast(x:int): U=U {raw:x+10}
my u=U {raw:2}
my f (p:U)=p.raw
my echo a x=a x
my go()=
    my g=echo f
    (g 7,g u)
go()"#,
        &[],
        &["(17, 2)"],
    );
    check(
        r#"struct U {raw:int}
cast(x:int): U=U {raw:x+10}
my u=U {raw:2}
my f (p:U)=p.raw
my inc n=n+1
my comp a b x=a (b x)
my go()=
    my g=comp inc (\x -> (f x)-1)
    (g 7,g u)
go()"#,
        &[],
        &["(17, 2)"],
    );
}

#[test]
fn a_callback_still_checks_each_component_and_each_scope() {
    let lib = Prelude::standard().unwrap();
    for src in [
        r#"struct U {raw:int}
cast(x:int): U=U {raw:x+10}
my u=U {raw:2}
my f (p:(U,int))=p.0.raw
my echo a=\p -> a p
my go()=
    my g=echo f
    (g (7,4),g (u,true))
go()"#,
        r#"struct U {raw:int}
cast(x:int): U=U {raw:x+10}
my u=U {raw:2}
my f (p:(U,int))=p.0.raw
my echo a=\p -> a p
my go()=
    my g=echo f
    (g (7,4),g (u,4),g ("bad",4))
7"#,
        r#"struct U {raw:int}
cast(x:int): U=U {raw:x+10}
my u=U {raw:2}
my f (p:(list U,int))=p.0[0].raw
my echo a=\p -> a p
my go()=
    my g=echo f
    my xs:list int=[7]
    (g (xs,4),g ([u],4))
go()"#,
        r#"struct U {raw:int}
my inc (i:int)=i+1
my pass x=x
my u=U {raw:7}
mod a:
    cast(x:U): int=x.raw+10
    pub g()=(pass inc) u
(pass inc) u"#,
        r#"struct U {raw:int}
my pass x=x
my inc (i:int)=i+1
cast(x:U): int=x.raw+10
my bad()=(pass inc) false
7"#,
    ] {
        let err = lib.compile_script(src.into()).err().expect(src);
        assert_eq!(err.cause, Cause::InconsistentTypes, "{src}");
    }
}
