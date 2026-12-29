//! §6.2–4. The declaration and both inputs determine the dictionary.
//! A specialized key never fixes a different occurrence of a scheme.
use super::*;

#[path = "attached/initializer.rs"]
mod initializer;

const PICK: &str = "role Pick 'container 'key:
    type answer
    our container.pick: 'key -> answer";
const PAIR: &str = "struct pair 'left 'right { right: 'right, left: 'left } with:
    impl Pick int:
        type answer = 'left
        our p.pick _ = p.left
    impl Pick bool:
        type answer = 'right
        our p.pick _ = p.right";
const AT: &str = "'a -> 'b -> 'c where 'a: Pick('b, answer = 'c)";

#[test]
fn a_generic_method_cannot_assume_a_tuple_width_for_its_parameter() {
    let source = "struct Pair 'x 'y {v:'x,a:'y}
role Extract 'a:
    type out
    our a.extract: out
impl Extract (Pair 'x 'y):
    type out = 'x
    our x.extract = x.v.0";
    let lib = Prelude::standard().unwrap();
    for tail in ["", "\n(Pair {v:(3,4),a:true}).extract"] {
        let input = format!("{source}{tail}");
        let issue = lib
            .compile_script(input.clone().into())
            .err()
            .expect(&input);
        assert_eq!(issue.cause, Cause::InconsistentTypes);
        assert_eq!(&input[issue.range], "x.v.0");
    }
    let tuple = source.replace("x.v.0", "(x.v,42).0");
    let input = format!("{tuple}\n(Pair {{v:(3,4),a:true}}).extract");
    assert_eq!(
        compile(&input).run(&mut Vec::new(), 32).unwrap(),
        ["(3, 4)"]
    );
}

const EXTRACT: &str = "role Extract 'a:
    type out
    our a.extract: out";
const RECORD: &str = "impl Extract ({v:'x,a:'y,..'r}):
    type out = 'x
    our x.extract = x.v";

#[test]
fn an_open_record_receiver_preserves_the_selected_fields_whole_type() {
    for head in [RECORD.to_owned(), RECORD.replace("v:'x,a:'y", "a:'y,v:'x")] {
        let source = format!(
            "{EXTRACT}
{head}
pub f r=r.extract
my r={{v:5,a:true,extract:11}}
(r.extract,f r,(f {{a:1,v:[2,3]}})[0],(f {{v:(4,7),a:true}}).1,(f {{a:0,v:{{k:9,}}}}).k)"
        );
        let lib = Prelude::standard().unwrap();
        let (script, types) = lib.inspect_script(source.clone().into()).unwrap();
        assert_eq!(
            types,
            [(
                "f".into(),
                Some("'a -> 'b where 'a: Extract(out = 'b)".into())
            )],
            "{source}"
        );
        assert_eq!(
            script.run(&mut Vec::new(), 256).unwrap(),
            ["(11, 5, 2, 7, 9)"]
        );
    }
}

#[test]
fn required_record_fields_select_a_unique_impl_before_resolving_its_output() {
    let lib = Prelude::standard().unwrap();
    let fail = |src: String| lib.compile_script(src.clone().into()).err().expect(&src);
    for (arg, receiver) in [("{v:5,}", "record"), ("(Box {v:5,a:true})", "Box")] {
        let src = format!(
            "{EXTRACT}
{RECORD}
struct Box {{v:int,a:bool}}
pub f x=x.extract
f {arg}"
        );
        let issue = fail(src.clone());
        assert_eq!(&src[issue.range], "extract");
        assert_eq!(
            issue.cause,
            Cause::MissingImpl {
                method: "extract".into(),
                receiver: receiver.into(),
            }
        );
    }
    let overlap = format!(
        "{EXTRACT}
{RECORD}
impl Extract ({{a:'z,..'rest}}):
    type out = 'z
    our x.extract = x.a
pub f x=x.extract
f {{v:5,a:true}}"
    );
    assert!(
        matches!(fail(overlap).cause, Cause::AmbiguousImpl {method,candidates}
        if method == "extract" && candidates.len() == 2)
    );
    for wrong in ["x.a", "x.v.0", "x.other", "[x.v]"] {
        let src = format!(
            "{EXTRACT}\n{}\n0",
            RECORD.replace("= x.v", &format!("= {wrong}"))
        );
        assert_eq!(fail(src.clone()).cause, Cause::InconsistentTypes, "{src}");
    }
}

#[test]
fn a_record_impl_uses_only_keys_guaranteed_by_the_receivers_type() {
    let entries = "impl Extract ({v:'x,..'r}):
    type out='x
    our x.extract=x.v
impl Extract ({a:'x,..'r}):
    type out='x
    our x.extract=x.a
pub f x=x.extract";
    let source = format!(
        "{EXTRACT}
{entries}
pub g(r:{{v:int,a?:bool}})=f r
pub choose(b:bool)=f (if b: ({{v:3,a:true}}) else: ({{v:4,}}))
(g {{v:1,a:true}},g {{v:2,}},choose true,choose false)"
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 256).unwrap(),
        ["(1, 2, 3, 4)"]
    );
    let source = format!(
        "{EXTRACT}
{RECORD}
pub f x=x.extract
pub g(r:{{v:int,a?:bool}})=f r
g {{v:1,a:true}}"
    );
    let issue = Prelude::standard()
        .unwrap()
        .compile_script(source.into())
        .err()
        .unwrap();
    assert!(matches!(issue.cause,Cause::MissingImpl {method,..} if method=="extract"));
}

#[test]
fn the_declaration_survives_modules_currying_and_instantiation() {
    for body in ["at x k=x.pick k", "at x=x.pick"] {
        let source = format!(
            "{PICK}
mod methods:
    pub {body}
use methods::at as select
our relay x k=select x k"
        );
        let types = [("methods::at", AT), ("relay", AT)];
        check(&source, &types);
        let src = format!(
            "{source}
{PAIR}
my p=pair {{left:10,right:false}}
(relay p 0, select p true)"
        );
        check(&src, &types);
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 64).unwrap(),
            ["(10, false)"]
        );
    }
}

#[test]
fn sharing_needs_the_same_role_and_the_same_input_variables() {
    let src = format!(
        "{PICK}
role Read 'a 'k:
    type value
    our a.read: 'k -> value
our same x k=(x.pick k,x.pick k)
our different x k=(x.pick k,x.read k)
our chain x k=x.read (x.pick k)"
    );
    check(
        &src,
        &[
            (
                "same",
                "'a -> 'b -> ('c, 'c) where 'a: Pick('b, answer = 'c)",
            ),
            (
                "different",
                "'a -> 'b -> ('c, 'd) where 'a: Pick('b, answer = 'c), 'a: Read('b, value = 'd)",
            ),
            (
                "chain",
                "'a -> 'b -> 'c where 'a: Pick('b, answer = 'd), 'a: Read('d, value = 'c)",
            ),
        ],
    );
}

#[test]
fn associated_answers_flow_to_later_owners_and_keys() {
    let src = format!(
        "{PICK}
{PAIR}
our at x k=x.pick k
our left x=at (pair {{left:x,right:false}}) 0
our right x=at (pair {{left:x,right:false}}) true
our nested x=at (at (pair {{left:pair {{left:0,right:x}},right:false}}) 0) true
our other x=at (pair {{left:1,right:false}}) (at (pair {{left:true,right:x}}) 0)
(left 42, right 5, nested \"text\", other 0)"
    );
    check(
        &src,
        &[
            ("at", AT),
            ("left", "'a -> 'a"),
            ("right", "any -> bool"),
            ("nested", "'a -> 'a"),
            ("other", "any -> bool"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        [r#"(42, false, "text", false)"#]
    );
}

#[test]
fn a_failed_keyed_lookup_keeps_the_diagnostic_of_a_literal_key() {
    for (decl, key, cause) in [
        (PAIR.to_owned(), "\"s\"", Cause::Unknown("Pick".into())),
        (
            PAIR.replace("Pick bool", "Pick int"),
            "0",
            Cause::Ambiguous("pick".into()),
        ),
    ] {
        let prelude = Prelude::standard().unwrap();
        for call in ["p.pick", "read p"] {
            let issue = |arg: &str| {
                let src = format!(
                    "{PICK}
{decl}
my p=pair {{left:1,right:false}}
my read x k=x.pick k
{call} {arg}"
                );
                prelude.compile_script(src.into()).err().unwrap()
            };
            let plain = issue(key);
            let indexed = issue(&format!("[{key}][0]"));
            assert_eq!(indexed.cause, cause);
            assert_eq!(indexed.range, plain.range);
        }
    }
}

#[test]
fn even_unused_concrete_calls_require_a_unique_matching_impl() {
    for (decl, key, error) in [
        (PAIR.to_owned(), "\"s\"", Cause::Unknown("Pick".into())),
        (
            PAIR.replace("Pick bool", "Pick int"),
            "0",
            Cause::Ambiguous("Pick".into()),
        ),
        (PAIR.to_owned(), "true", Cause::InconsistentTypes),
    ] {
        let src = format!(
            "{PICK}
{decl}
our at x k=x.pick k
our bad x: int=at (pair {{left:1,right:false}}) {key}
0"
        );
        let issue = Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .unwrap();
        assert_eq!(issue.cause, error);
    }
}

#[test]
fn a_known_field_wins_but_an_open_dictionary_cannot_be_replaced_at_the_call() {
    let src = format!(
        r#"{PICK}
struct carrier 'a {{pick:'a, n:int}} with:
    impl Pick int:
        type answer=int
        our p.pick _=p.n
our at x k=x.pick k
our test ()=(carrier {{pick:(\x -> 22), n:9}}).pick 0
my c=carrier {{pick:(\x -> 22),n:9}}
(test(),c.pick 0,at c 0)"#
    );
    check(&src, &[("at", AT), ("test", "() -> int")]);
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 64).unwrap(),
        ["(22, 22, 9)"]
    );
}

#[test]
fn the_key_is_strict_even_when_the_projection_ignores_it() {
    let src = format!(
        "{PICK}
{PAIR}
mod methods:
    pub via f g=(f()).pick (g())
use methods::via
act get:
    our key: () -> int
my nums ()=pair {{left:7,right:false}}
my ix ()=get::key()
our h (x:[get] int)=catch x: get::key(), k -> k 0 + k 1
our run ()=h (via nums ix)
run()"
    );
    check(
        &src,
        &[
            (
                "methods::via",
                "(() -> ['e] 'a) -> (() -> ['e1] 'b) -> ['e, 'e1] 'c where 'a: Pick('b, answer = 'c)",
            ),
            ("h", "int ['r[get]] -> ['r] int"),
            ("run", "() -> [get] int"),
        ],
    );
    assert_eq!(compile(&src).run(&mut Vec::new(), 64).unwrap(), ["14"]);
}

const DECODE: &str = "type meters=int
type flag=bool
role Decode 'a:
    type value
    our a.decode: value
impl Decode meters:
    type value = flag
    our n.decode = n == 0
impl Decode(bool, value = int):
    our b.decode = if b: 1 else: 0
our read x = x.decode";

#[test]
fn unary_roles_select_on_the_receiver_and_share_the_associated_result() {
    let src = format!(
        "{DECODE}
our both x = (x.decode, x.decode)
our num () = read 0
our roundtrip () = read (read 0)
my apply f x = f x
(0).decode
apply read true
read 1
both 0
num()
roundtrip()"
    );
    check(
        &src,
        &[
            ("read", "'a -> 'b where 'a: Decode(value = 'b)"),
            ("both", "'a -> ('b, 'b) where 'a: Decode(value = 'b)"),
            ("num", "() -> bool"),
            ("roundtrip", "() -> int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["true", "1", "false", "(true, true)", "true", "1"]
    );
}

#[test]
fn an_associated_row_is_reopened_with_the_selected_unary_dictionary() {
    let src = "act ask:
    our get: () -> int
role Decode 'a:
    type value
    type effects
    our a.decode: [effects] value
impl Decode int:
    type value = int
    type effects = [ask]
    our n.decode = ask::get()
impl Decode bool:
    type value = int
    type effects = []
    our b.decode = 1
our read x = x.decode
our num () = read 0
our pure () = read true
catch num(): ask::get(), k -> k 42
pure()";
    check(
        src,
        &[
            (
                "read",
                "'a -> ['e] 'b where 'a: Decode(value = 'b, effects = 'e)",
            ),
            ("num", "() -> [ask] int"),
            ("pure", "() -> int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["42", "1"]);
    let bad = src.replace("type effects = [ask]", "type effects = []");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .is_err()
    );
}

#[test]
fn a_result_annotation_cannot_supply_or_choose_a_unary_dictionary() {
    let lib = Prelude::standard().unwrap();
    for bad in [
        "our bad (): bool = read \"x\"",
        "our bad () = read [0]",
        "impl Decode int:\n    type value=int\n    our n.decode=n\nour bad (): bool = read 1",
        "impl Decode str:\n    type value=int\n    our s.decode=false",
    ] {
        let src = format!("{DECODE}\n{bad}");
        assert!(lib.compile_script(src.into()).is_err(), "{bad}");
    }
}

#[test]
fn concrete_results_are_method_types_and_the_dictionary_stays_open() {
    let src = "role Measure 'a:
    our a.score: int
    our a.active: bool
impl int: Measure:
    our x.score = x + 2
    our x.active = x == 2
impl Measure bool:
    our x.score = if x: 4 else: 5
    our x.active = x
our measure x = (x.score, x.active)
measure 2
measure false";
    check(src, &[("measure", "'a -> (int, bool) where 'a: Measure")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["(4, true)", "(5, false)"]
    );
    let unused = src.split_once("our measure").unwrap().0;
    let lib = Prelude::standard().unwrap();
    for bad in [
        unused.replace("x + 2", "false"),
        unused.replace("    our x.active = x == 2\n", ""),
        unused.replace("x.active = x == 2", "x.other = x == 2"),
    ] {
        assert!(lib.compile_script(bad.into()).is_err());
    }
}

#[test]
fn a_concrete_result_can_still_have_an_associated_row() {
    let src = "act ask:
    our get: () -> int
role Read 'a:
    type effects
    our a.read: [effects] int
impl int: Read:
    type effects = [ask]
    our x.read = ask::get()
impl Read bool:
    type effects = []
    our x.read = if x: 3 else: 4
our read x = x.read
our num () = read 1
our pure () = read true
catch num(): ask::get(), k -> k 42
pure()";
    check(
        src,
        &[
            ("read", "'a -> ['e] int where 'a: Read(effects = 'e)"),
            ("num", "() -> [ask] int"),
            ("pure", "() -> int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["42", "3"]);
    let bad = src.replace("type effects = [ask]", "type effects = []");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .is_err()
    );
}

#[test]
fn failed_receiver_selection_points_to_the_method_and_only_matching_impls() {
    let prelude = Prelude::standard().unwrap();
    let role = "role Measure 'a:
    our a.score: int
impl bool: Measure { our b.score = 9 }";
    for call in [
        "1.score",
        "our bad () = 1.score",
        "our read x = x.score\nour bad () = read 1",
    ] {
        let src = format!("{role}\n{call}");
        let err = prelude.compile_script(src.as_str().into()).err().unwrap();
        assert_eq!(&src[err.range], "score");
        assert_eq!(
            err.cause,
            Cause::MissingImpl {
                method: "score".into(),
                receiver: "int".into(),
            }
        );
    }

    let entries = "impl Measure int:
    our x.score = 1
impl int: Measure:
    our y.score = 2";
    let src = format!("{role}\n{entries}\n1.score");
    let err = prelude.compile_script(src.as_str().into()).err().unwrap();
    let sites = ["x.score", "y.score"].map(|text| {
        let start = src.find(text).unwrap() + 2;
        ("Measure.score".to_owned(), start..start + "score".len())
    });
    assert_eq!(err.range, src.rfind("score").unwrap()..src.len());
    assert_eq!(
        err.cause,
        Cause::AmbiguousImpl {
            method: "score".into(),
            candidates: sites.into(),
        }
    );
    let selected = format!("{role}\n{entries}\ntrue.score");
    assert_eq!(compile(&selected).run(&mut Vec::new(), 128).unwrap(), ["9"]);
}

const COMMAND: &str = "act query:
    our get: () -> int
struct prefix { mark:str }
struct upper { mark:str }
struct plain { mark:str }
struct command 'format { value:str, format:'format }
role Render 'backend 'format:
    type repr
    type effects
    our backend.render: command 'format -> [effects] repr
impl prefix: Render upper:
    type repr = str
    type effects = []
    our b.render req = b.mark + req.format.mark + req.value
impl Render prefix plain:
    type repr = int
    type effects = [query]
    our b.render req = query::get()
our render b req = b.render req
our marked b = render b (command {format:upper {mark:\"*\"}, value:\"yes\"})";

#[test]
fn a_nested_dictionary_input_survives_generalization_and_reopens_its_row() {
    let src = format!("{COMMAND}
our pure () = marked (prefix {{mark:\"+\"}})
our action () = render (prefix {{mark:\"#\"}}) (command {{format:plain {{mark:\"!\"}}, value:\"no\"}})
catch action(): query::get(), k -> k 42
pure()");
    check(
        &src,
        &[
            (
                "render",
                "'a -> command 'b -> ['e] 'c where 'a: Render('b, repr = 'c, effects = 'e)",
            ),
            (
                "marked",
                "'a -> ['e] 'b where 'a: Render(upper, repr = 'b, effects = 'e)",
            ),
            ("pure", "() -> str"),
            ("action", "() -> [query] int"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["42", "\"+*yes\""]
    );
}

#[test]
fn a_command_cannot_bypass_the_argument_shape_or_select_by_result() {
    let lib = Prelude::standard().unwrap();
    let src = format!("{COMMAND}
struct other {{ mark:str }}
struct wrong 'format {{ value:str, format:'format }}
our read (): str = render (prefix {{mark:\"+\"}}) (command {{format:upper {{mark:\"!\"}}, value:\"ok\"}})");
    check(
        &src,
        &[
            (
                "render",
                "'a -> command 'b -> ['e] 'c where 'a: Render('b, repr = 'c, effects = 'e)",
            ),
            (
                "marked",
                "'a -> ['e] 'b where 'a: Render(upper, repr = 'b, effects = 'e)",
            ),
            ("read", "() -> str"),
        ],
    );
    for bad in [
        src.replace("(command {format:", "(wrong {format:"),
        src.replace("format:upper", "format:other"),
        src.replace("impl Render prefix plain:", "impl Render prefix upper:"),
        src.replace("type effects = [query]", "type effects = []"),
        src.replace("req.format.mark", "req.format.nonexistent"),
        src.replace("command 'format ->", "command 'backend ->"),
    ] {
        assert!(lib.compile_script(bad.as_str().into()).is_err(), "{bad}");
    }
}

#[test]
fn a_scalar_column_can_select_a_dictionary_inside_a_nominal_argument() {
    let src = "struct backend { label:str }
struct command 'key { format:'key, value:str }
role Render 'backend 'key:
    type repr
    our backend.render: command 'key -> repr
impl backend: Render int:
    type repr = str
    our b.render req = b.label + req.value
impl Render backend bool:
    type repr = bool
    our b.render req = req.format
our run b req = b.render req
my backend_value = backend {label:\"Hi \"}
run backend_value (command {format:true, value:\"ok\"})
run backend_value (command {format:1, value:\"there\"})";
    check(
        src,
        &[(
            "run",
            "'a -> command 'b -> 'c where 'a: Render('b, repr = 'c)",
        )],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["true", "\"Hi there\""]
    );
}

// Y2 examples/yumark_value_model_poc2.yu, with the explicit dictionary
// row of §6.1. The constructor and the role method share a spelling.
// The format selects the instance, while the body reads the other field.
#[test]
fn yumark_render_text_preserves_the_format_and_the_payload() {
    let src = r#"struct markdown_format { marker: str }
struct markdown_backend { label: str }
struct render_text 'format { format: 'format, value: str }

role YumarkRender 'backend 'format:
    type repr
    type effects
    our backend.render_text: render_text 'format -> [effects] repr

impl markdown_backend: YumarkRender markdown_format:
    type repr = str
    type effects = []
    our backend.render_text command = backend.label + ":text(" + command.value + ")"

my markdown_format_value(): markdown_format = markdown_format { marker: "markdown" }
our run backend value = backend.render_text (render_text { format: markdown_format_value(), value: value })
run (markdown_backend {label: "md"}) "text""#;
    check(
        src,
        &[(
            "run",
            "'a -> str -> ['e] 'b where 'a: YumarkRender(markdown_format, repr = 'b, effects = 'e)",
        )],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [r#""md:text(text)""#]
    );
}

#[test]
fn unary_roles_accept_explicit_and_implicit_struct_receivers() {
    let shape = "role Shape 's:
    our s.area: int
struct sq { side: int }
impl Shape sq:
    our s.area = s.side * s.side
our measure s = s.area
measure (sq {side:6})";
    check(shape, &[("measure", "'a -> int where 'a: Shape")]);
    assert_eq!(compile(shape).run(&mut Vec::new(), 64).unwrap(), ["36"]);
    let size = "role Size 'a:
    our a.size: int
struct bag { count: int } with:
    impl Size:
        our b.size = b.count
(bag {count:42}).size";
    assert_eq!(compile(size).run(&mut Vec::new(), 64).unwrap(), ["42"]);
    let reject = |src: String| {
        Prelude::standard()
            .unwrap()
            .compile_script(src.into())
            .err()
            .unwrap()
            .cause
    };
    let duplicate = shape.replace(
        "our measure",
        "impl Shape sq:\n    our s.area = 2\nour measure",
    );
    assert!(
        matches!(reject(duplicate),Cause::AmbiguousImpl{method,candidates} if method=="area" && candidates.len()==2)
    );
    let other = shape.replace("measure (sq", "struct other {side:int}\nmeasure (other");
    assert!(
        matches!(reject(other),Cause::MissingImpl{method,receiver} if method=="area" && receiver=="other")
    );
}

#[test]
fn unary_associated_types_open_with_the_actual_owner_arguments() {
    let decl = "role Container 'a:
    type item
    our a.get: item
struct box 'a { value: 'a }
impl Container (box 'x):
    type item = 'x
    our b.get = b.value";
    let source = format!(
        "{decl}
our read b = b.get
our number () = read (box {{value:42}})
our string () = read (box {{value:\"abc\"}})
(number(), string())"
    );
    check(
        &source,
        &[
            ("read", "'a -> 'b where 'a: Container(item = 'b)"),
            ("number", "() -> int"),
            ("string", "() -> str"),
        ],
    );
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 64).unwrap(),
        ["(42, \"abc\")"]
    );
    let invalid = decl.replace("b.value", "1");
    assert_eq!(
        Prelude::standard()
            .unwrap()
            .compile_script(invalid.into())
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn strict_binary_premises_preserve_operand_order_beyond_the_call_depth() {
    let mut src = String::from(
        "role Eval 'c 'k:
    type value
    our c.eval: 'k -> value
struct leaf {v:int} with:
    impl Eval int:
        type value=int
        our x.eval i=x.v + i
struct pair 'a 'b {l:'a,r:'b} with:
    impl Eval int:
        type value=int
        our x.eval i=x.l.eval i - x.r.eval i
my tree () =
    my n0=leaf {v:1000}\n",
    );
    for i in 1..=100 {
        src.push_str(&format!(
            "    my n{i}=pair {{l:n{}, r:leaf {{v:2}}}}\n",
            i - 1
        ));
    }
    src.push_str("    n100\n(tree()).eval 1");
    assert_eq!(compile(&src).run(&mut Vec::new(), 20).unwrap(), ["701"]);
    // A missing right dictionary is still an error, even at the deepest node.
    let bad = src.replacen("r:leaf {v:2}", "r:2", 1);
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .is_err()
    );
}

#[test]
fn unary_premises_project_both_outputs_and_enforce_bounds() {
    let source = "act ask:
    our get: int -> int
role Observe 'c:
    type value
    type effects
    our c.observe: [effects] value
struct inner {x:int} with:
    impl Observe:
        type value=int
        type effects=[ask]
        our p.observe=ask::get p.x
struct wrapper 'a {x:'a}
impl Observe (wrapper 'a) where Observe('a,value='v,effects='e):
    type value='v
    type effects='e
    our p.observe=p.x.observe
our at c=c.observe
our probe ()=at (wrapper {x:inner {x:9}})
catch probe(): ask::get x,k -> k 17";
    let types = [
        (
            "at",
            "'a -> ['e] 'b where 'a: Observe(value = 'b, effects = 'e)",
        ),
        ("probe", "() -> [ask] int"),
    ];
    check(source, &types);
    assert_eq!(compile(source).run(&mut Vec::new(), 20).unwrap(), ["17"]);
    let implicit = source
        .replace(" where Observe('a,value='v,effects='e)", "")
        .replace("value='v", "value=int")
        .replace("effects='e", "effects=[ask]");
    check(&implicit, &types);
    for bad in [
        implicit.replace("value=int\n    type", "value=str\n    type"),
        implicit.replace("effects=[ask]\n    our", "effects=[]\n    our"),
        source.replace("Observe('a,", "Observe('a,int,"),
        source.replace("Observe('a,", "Observe(wrapper 'a,"),
    ] {
        assert!(
            Prelude::standard()
                .unwrap()
                .compile_script(bad.clone().into())
                .is_err(),
            "{bad}"
        );
    }
}

#[test]
fn attached_unary_where_sees_later_scalar_instances_and_unused_premises() {
    let src = "role Read 'c:
    type value
    our c.read: value
struct wrapper 'a {x:'a} with:
    impl Read where 'a: Read(value='b):
        type value='b
        our p.read=p.x.read
impl Read int:
    type value=int
    our n.read=n+1
our probe ()=(wrapper {x:wrapper {x:4}}).read
probe()";
    check(src, &[("probe", "() -> int")]);
    assert_eq!(compile(src).run(&mut Vec::new(), 20).unwrap(), ["5"]);
    let unused = src
        .replace("type value='b", "type value=int")
        .replace("p.x.read", "0");
    assert_eq!(compile(&unused).run(&mut Vec::new(), 20).unwrap(), ["0"]);
    let missing = unused.replace("x:4", "x:true");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(missing.into())
            .is_err()
    );
}

const TREE: &str = "struct leaf {v:int}
struct group 'a 'b {left:'a,right:'b}";

#[test]
fn a_closed_child_does_not_freeze_an_open_sibling() {
    check(
        &format!(
            "{TREE}
our build x=group {{left:leaf {{v:1}},right:x}}
my a:int=(build 1).right
my b:str=(build \"str\").right"
        ),
        &[("build", "'a -> group(leaf, 'a)")],
    );
}

#[test]
fn a_large_closed_tree_keeps_its_entire_public_type() {
    use std::fmt::Write;
    let mut source = format!("{TREE}\nour doc () =\n");
    let mut ty = String::from("leaf");
    const N: usize = 1024;
    for i in N..2 * N {
        writeln!(source, "    my n{i}=leaf {{v:1}}").unwrap();
    }
    for i in (1..N).rev() {
        writeln!(
            source,
            "    my n{i}=group {{left:n{},right:n{}}}",
            2 * i,
            2 * i + 1
        )
        .unwrap();
    }
    source.push_str("    n1");
    for _ in 0..N.ilog2() {
        ty = format!("group({ty}, {ty})");
    }
    check(&source, &[("doc", &format!("() -> {ty}"))]);
}

const NOMINAL_RENDER: &str = "struct tag {text:str}
struct token {v:str}
struct wrap 'a {x:'a}
role Render 'self 'key:
    type out
    our self.render: 'key -> out
impl Render token int:
    type out=tag
    our t.render _ = tag {text:t.v}
impl Render (wrap 'a) int:
    type out=tag
    our t.render n = t.x.render n
";

#[test]
fn nominal_delegation_does_not_use_a_call_frame_per_wrapper() {
    use std::fmt::Write;
    let mut source = format!("{NOMINAL_RENDER}my n0 = token {{v:\"yes\"}}\n");
    for i in 0..100 {
        writeln!(source, "my n{} = wrap {{x:n{i}}}", i + 1).unwrap();
    }
    source.push_str("(n100.render 1).text");
    assert_eq!(
        compile(&source).run(&mut Vec::new(), 128).unwrap(),
        ["\"yes\""]
    );
    let bad = source.replace("x:n0}", "x:1}");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .is_err()
    );
}

#[test]
fn a_selected_associated_struct_can_be_the_next_receiver() {
    let src = format!(
        "{NOMINAL_RENDER}role Name 'a:
    type result
    our a.name: result
impl Name tag:
    type result=str
    our t.name=t.text
our run x = (wrap {{x:token {{v:x}}}}).render 1
our get x = (run x).name
get \"abc\""
    );
    let lib = Prelude::standard().unwrap();
    for program in [
        src.to_owned(),
        src.replace(") int:", ") int where Render('a,int,out=tag):"),
        src.replace(
            ") int:\n    type out=tag",
            ") int where Render('a,int,out='b):\n    type out='b",
        ),
    ] {
        check(&program, &[("run", "str -> tag"), ("get", "str -> str")]);
        assert_eq!(
            compile(&program).run(&mut Vec::new(), 128).unwrap(),
            ["\"abc\""]
        );
    }
    // Do not let the downstream Name method reject a wrong child for us.
    let src = src.split("role Name").next().unwrap();
    for program in [
        src.to_owned(),
        src.replace(") int:", ") int where Render('a,int,out=tag):"),
    ] {
        let wrong = program
            .replacen("out=tag", "out=alien", 1)
            .replace("tag {text:t.v}", "alien {text:t.v}");
        let bad = format!(
            "struct alien {{text:str}}\n{wrong}our run x = (wrap {{x:token {{v:x}}}}).render 1\nrun \"abc\""
        );
        assert_eq!(
            lib.compile_script(bad.into()).err().unwrap().cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn a_closed_associated_sequence_keeps_its_kind_and_invariant_element() {
    let source = "struct Box {xs:array int}
role Items 'b:
    type out
    our b.items: out
impl Items Box:
    type out = array int
    our x.items = x.xs
our vals x=x.items
our direct (x:Box) = x.items";
    let get = "\nmy b=Box {xs:[1],}\n";
    for kind in ["array", "list"] {
        let program = source.replace("out = array", &format!("out = {kind}"));
        check(
            &program,
            &[
                ("vals", "'a -> 'b where 'a: Items(out = 'b)"),
                ("direct", &format!("Box -> {kind} int")),
            ],
        );
        let src = format!(
            "{program}{get}my c:list int=vals b\nmy xs:array int=b.xs\n(c,direct b,xs,c[0])"
        );
        assert_eq!(
            compile(&src).run(&mut Vec::new(), 32).unwrap(),
            ["([1], [1], [1], 1)"]
        );
    }
    let alias = format!(
        "type I = int\ntype A = array (I)\n{}",
        source.replace("out = array int", "out = (A)")
    );
    check(
        &alias,
        &[
            ("vals", "'a -> 'b where 'a: Items(out = 'b)"),
            ("direct", "Box -> array int"),
        ],
    );
    let converted = source
        .replace("out = array int", "out = array float")
        .replace("= x.xs", "= [1]");
    assert_eq!(
        compile(&format!("{converted}{get}vals b"))
            .run(&mut Vec::new(), 32)
            .unwrap(),
        ["[1.0]"]
    );

    let lib = Prelude::standard().unwrap();
    for bad in [
        source.replace("xs:array int", "xs:list int"),
        source.replace("out = array int", "out = array float"),
        source.replace("= x.xs", "= [1]+[2]"),
        source.replace("= x.xs", "= [true]"),
        format!("{source}{get}my c:list float=vals b\nc"),
        format!(
            "{}{get}my c:array int=vals b\nc",
            source.replace("out = array", "out = list")
        ),
    ] {
        assert_eq!(
            lib.compile_script(bad.clone().into())
                .err()
                .expect(&bad)
                .cause,
            Cause::InconsistentTypes,
            "{bad}"
        );
    }
}

#[test]
fn a_nominal_output_checks_the_open_body_even_for_a_direct_field() {
    let source = "struct tag {text:str}
struct token {v:tag}
role Render 'self 'key:
    type out
    our self.render: 'key -> out
impl Render token int:
    type out=tag
    our t.render _ = t.v";
    let lib = Prelude::standard().unwrap();
    for rhs in ["t.v", "{ t.v }"] {
        let source = source.replace("= t.v", &format!("= {rhs}"));
        let program = format!(
            "{source}\nour run x = (token {{v:tag {{text:x}}}}).render 1\n(run \"abc\").text"
        );
        check(&program, &[("run", "str -> tag")]);
        assert_eq!(
            compile(&program).run(&mut Vec::new(), 128).unwrap(),
            ["\"abc\""]
        );
        let wrong = format!(
            "struct other {{text:str}}\n{}",
            source.replace("v:tag", "v:other")
        );
        assert_eq!(
            lib.compile_script(wrong.into()).err().unwrap().cause,
            Cause::InconsistentTypes
        );
    }
}

#[test]
fn scalar_and_keyed_dictionaries_preserve_nominal_results() {
    let src = "struct tag {text:str}
role Label 't:
    type out
    our t.label: out
impl Label str:
    type out=tag
    our s.label=tag {text:s}
our tag_of x = x.label
our marked () = tag_of \"a\"
marked().text";
    check(
        src,
        &[
            ("tag_of", "'a -> 'b where 'a: Label(out = 'b)"),
            ("marked", "() -> tag"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["\"a\""]);
    let src = format!(
        "struct tag {{text:str}}\n{}\nour html () = marked (prefix {{mark:\"+\"}})\nhtml().text",
        COMMAND
            .replace("type repr = str", "type repr = tag")
            .replace(
                "b.mark + req.format.mark + req.value",
                "tag {text:b.mark + req.format.mark + req.value}"
            )
    );
    check(
        &src,
        &[
            (
                "render",
                "'a -> command 'b -> ['e] 'c where 'a: Render('b, repr = 'c, effects = 'e)",
            ),
            (
                "marked",
                "'a -> ['e] 'b where 'a: Render(upper, repr = 'b, effects = 'e)",
            ),
            ("html", "() -> tag"),
        ],
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 128).unwrap(),
        ["\"+*yes\""]
    );
}

#[test]
fn closed_list_receivers_select_by_element_and_preserve_the_associated_row() {
    let src = r#"act ask:
    our get: () -> int
struct book {title:str,year:int}
role Read 'a:
    type effects
    our a.read: [effects] int
impl Read str:
    type effects = []
    our text.read = 5
impl Read (list int):
    type effects = [ask]
    our numbers.read = ask::get()
impl Read (list str):
    type effects = []
    our words.read = builtin::length words
impl Read (list book):
    type effects = []
    our books.read = books[0].year
our read x = x.read
my ask_list(values:list int) = read values
our selected() = read [2]
our first() = read [book {title:"A",year:2026}]
catch ask_list []: ask::get(), k -> k 42
read "text"
read ["one","two"]
first()"#;
    check(
        src,
        &[
            ("read", "'a -> ['e] int where 'a: Read(effects = 'e)"),
            ("selected", "() -> [ask] int"),
            ("first", "() -> int"),
        ],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["42", "5", "2", "2026"]
    );
    let wrong = src.replace("books[0].year", "books[0].title");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(wrong.into())
            .is_err()
    );
}

const FIRST: &str = "role Input 'a:
    type v
    our a.src: v
impl Input (list int):
    type v = int
    our xs.src=xs[0]
impl Input (list rat):
    type v = rat
    our xs.src=xs[0]
impl Input (list float):
    type v = float
    our xs.src=xs[0]
my f x=x.src";

#[test]
fn a_selected_list_method_sees_its_numeric_element_representation() {
    for body in [
        "(f [1,2.0], ([1,1/2]).src, f ([1]+[2.0]))",
        "my go xs=f xs\nmy mk ()=[1,1/2]\n(go [1,2.0],go (mk()),go ([1.0]+[2]))",
    ] {
        let src = format!("{FIRST}\n{body}");
        let out = compile(&src).run(&mut Vec::new(), 32).unwrap();
        assert_eq!(out, ["(1.0, 1/1, 1.0)"], "{src}");
    }
}

#[test]
fn a_list_method_can_use_evidence_from_a_range_or_a_mapped_division() {
    let src = format!(
        r"{FIRST}
(f [..(1..2)], f ([1,2].map: \x -> x/3))"
    );
    let out = compile(&src).run(&mut Vec::new(), 32).unwrap();
    assert_eq!(out, ["(1, 1/3)"]);
}

#[test]
fn a_mapped_list_cell_converts_writes_at_the_selected_element_type() {
    let src = format!(
        r"{FIRST}
my $xs=[1,2].map: \x -> x/3
&xs[0]=2
f $xs"
    );
    let out = compile(&src).run(&mut Vec::new(), 32).unwrap();
    assert_eq!(out, ["()", "2/1"]);
    let bad = src.replace("[0]=2", "[0]=true");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .is_err()
    );
}

#[test]
fn a_list_instance_must_agree_with_all_writes_even_if_the_body_ignores_the_list() {
    let methods = "role Read 'a:
    our a.read: int
impl Read (list bool) {our xs.read=1}
impl Read (list int) {our xs.read=2}
my read x=x.read";
    let prelude = Prelude::standard().unwrap();
    for write in [
        "&xs=[false]",
        "&xs[0]=false",
        "my $ys = $xs\n&ys=[false]",
        "my $ys = $xs\n&ys[0]=false",
    ] {
        let src = format!("{methods}\nmy $xs=[1]\nmy chosen=read $xs\n{write}\nchosen");
        assert!(
            prelude.compile_script(src.as_str().into()).is_err(),
            "{src}"
        );
    }
}

#[test]
fn closed_list_receivers_do_not_match_other_elements_or_break_ties() {
    let prelude = Prelude::standard().unwrap();
    let src = "struct pair {v:int}
struct other {v:int}
role Read 'a:
    our a.read: int
impl Read (list pair):
    our xs.read = 1
impl Read (list int):
    our xs.read = 2
my read x = x.read";
    for input in ["[other {v:1,}]", "[true]"] {
        let source = format!("{src}\nread {input}");
        let err = prelude
            .compile_script(source.as_str().into())
            .err()
            .unwrap();
        assert_eq!(&source[err.range], "read");
        assert!(matches!(err.cause, Cause::MissingImpl {receiver,..} if receiver=="list"));
    }
    let duplicate = format!("{src}\nimpl Read (list int):\n    our ys.read = 3\nread [1]");
    let err = prelude.compile_script(duplicate.into()).err().unwrap();
    assert!(matches!(err.cause, Cause::AmbiguousImpl {candidates,..} if candidates.len()==2));
}
