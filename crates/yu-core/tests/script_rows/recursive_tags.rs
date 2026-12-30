//! A recursive frame reuses the nominal family and projects the
//! selected payload at runtime. The emitted loop is independent of fuel.
use super::*;

#[test]
fn displaying_a_recursive_result_returns_the_spacing_of_each_child() {
    let src = r#"enum tree = leaf | node(tree,int,tree)
my put(t:tree,k:int):tree = case t:
    tree::leaf -> tree::node(tree::leaf,k,tree::leaf)
    tree::node(l,v,r) ->
        if k<v: tree::node(put(l,k),v,r)
        else: tree::node(l,v,put(r,k))
my a=put(tree::leaf,4)
my b=put(a,9)
my c=put(b,1)
say: (a,b,c)
say: just a
say: just b
say: (put(b,7)).show
say: b.debug"#;
    let (script, program) = Prelude::standard()
        .unwrap()
        .compile_cps_at(src.into(), None)
        .unwrap();
    let mut out = Vec::new();
    script.run(&mut out, 256).unwrap();
    assert_eq!(program.run(256).unwrap(), out);
    assert_eq!(program.observe(256).unwrap().0, out);
    assert_eq!(
        String::from_utf8(out).unwrap(),
        "(node leaf 4 leaf, node(leaf, 4, node leaf 9 leaf), node(node leaf 1 leaf, 4, node leaf 9 leaf))\n\
         just(node leaf 4 leaf)\n\
         just node(leaf, 4, node leaf 9 leaf)\n\
         node leaf 4 node(node leaf 7 leaf, 9, leaf)\n\
         tree::node(tree::leaf, 4, tree::node tree::leaf 9 tree::leaf)\n"
    );
}

#[test]
fn root_rendering_uses_the_instantiated_tree_and_quoted_payload() {
    let src = r#"enum chain 'a = stop | link 'a (chain 'a)
my build (i:int): chain str =
    if i==0: chain::stop
    else: chain::link "a b" (build (i-1))
build 0
build 2
build 3"#;
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        [
            "chain::stop",
            r#"chain::link("a b", chain::link "a b" chain::stop)"#,
            r#"chain::link "a b" chain::link("a b", chain::link "a b" chain::stop)"#
        ]
    );
}

#[test]
fn same_recipe_siblings_are_captured_before_the_parent() {
    let src = "enum expr = num int | add expr expr
use expr::*
our digits (e:expr): int =
    case e:
        num n -> n
        add l r -> 10 * digits l + digits r
my child = add (num 2) (num 3)
digits (add (num 8) child)
digits (add child (num 8))
digits (add child child)
digits (add (num 1) (add (num 4) (add (num 8) (num 9))))";
    check(src, &[("digits", "expr -> int")]);
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["103", "238", "253", "139"]
    );
    let invalid = src.replace("add child child", "add child (true)");
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(invalid.into())
            .is_err()
    );
}

#[test]
fn scalar_and_recursive_fields_have_distinct_slots() {
    let src = "enum chain = empty | cons int chain
use chain::*
my number xs =
    case xs:
        empty -> 0
        cons n rest -> n + 10 * number rest
number (cons 1 (cons 2 (cons 3 empty)))";
    assert_eq!(compile(src).run(&mut Vec::new(), 256).unwrap(), ["321"]);
}

#[test]
fn recursive_record_payload_keeps_the_labels_of_reordered_fields() {
    let src = "enum expr:
    atom int
    fork { left:expr, right:expr }
use expr::*
my digits e =
    case e:
        atom n -> n
        fork {left:l,right:r} -> 10 * digits l + digits r
digits (fork {right:fork {right:atom 3,left:atom 2},left:atom 8})";
    assert_eq!(compile(src).run(&mut Vec::new(), 256).unwrap(), ["103"]);
}

#[test]
fn two_child_lists_keep_distinct_arrays_and_offsets() {
    let src = "enum doc = num int | split(list doc,list doc)
use doc::*
our total (d:doc): int =
    case d:
        num n -> n
        split l r -> 10 * count l + count r
our count (xs:list doc):int =
    case xs:
        [] -> 0
        [x,..more] -> total x + count more
total (split [num 4,num 5] [num 1,num 2,num 3])";
    assert_eq!(compile(src).run(&mut Vec::new(), 256).unwrap(), ["96"]);
}

#[test]
fn recursive_results_reuse_their_checked_family_across_callers() {
    let src = "enum expr = num int | add expr expr
use expr::*
our build (n:int): expr = if n == 0: num 0 else: add (num n) (build (n - 1))
my change e =
    case e:
        num n -> num (n + 1)
        add l r -> add (change l) (change r)
my eval e =
    case e:
        num n -> n
        add l r -> eval l + eval r
my original = build 10
eval (change original)
eval original
eval (build 5)";
    for source in [
        src.to_owned(),
        src.replace("our build (n:int): expr", "my build n"),
    ] {
        assert_eq!(
            compile(&source).run(&mut Vec::new(), 512).unwrap(),
            ["66", "55", "15"]
        );
    }
}

#[test]
fn swapping_roots_and_reusing_a_child_preserves_sharing() {
    let src = "enum digits = num int | pair digits digits
use digits::*
my left x = case x: num n -> n, pair a b -> left a
our combine (n:int) (x:digits) (y:digits):digits =
    if n == 0: x else: combine (n - 1) y (pair x x)
left (combine 40 (num 11) (num 42))
left (combine 41 (num 11) (num 42))";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 512).unwrap(),
        ["11", "42"]
    );
}

#[test]
fn rebuilt_siblings_pass_through_the_existing_table() {
    let src = "enum expr = num int | add expr expr
use expr::*
my score e =
    case e:
        num i -> if i > 2: score (add (num 2) (num (i - 2))) else: i
        add l r -> score l + score r
score (num 37)";
    assert_eq!(compile(src).run(&mut Vec::new(), 256).unwrap(), ["37"]);
}

#[test]
fn a_fold_over_recursive_children_visits_nested_arrays_in_order() {
    let src = r#"enum json = num int | array (list json)
use json::*
my total t =
    case t:
        num k -> k
        array xs -> xs.fold 0: \n x -> n + total x
total (array [array [],num 9,array [num 20,num 22]])
total (array [])
[num 20,num 22].fold 0: \n x -> n + total x"#;
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["51", "0", "42"]
    );
}

#[test]
fn indexing_checks_the_slice_before_reading_another_recursive_child() {
    use yu_core::effect::nominal::syntax::script::RunError;
    let src = "enum json = num int | array (list json)
use json::*
my read i t =
    case t:
        num k -> k
        array xs ->
            case xs:
                [_, ..middle, _] -> read i middle[i]
                _ -> 0
my xs = array [num 9,num 42,num 8]
read 0 xs";
    assert_eq!(compile(src).run(&mut Vec::new(), 256).unwrap(), ["42"]);
    for index in ["-1", "1", "18446744073709551617"] {
        let invalid = src.replace("read 0 xs", &format!("read ({index}) xs"));
        assert!(matches!(
            compile(&invalid).run(&mut Vec::new(), 256),
            Err(RunError::Abort(msg)) if &*msg == format!("index {index} out of bounds for length 1")
        ));
    }
}

#[test]
fn recursive_column_prefix_and_loop_respect_both_slice_bounds() {
    let src = r#"enum expr = digit int | items (list expr)
use expr::*
our total (e:expr):int =
    case e:
        digit i -> i
        items xs ->
            case xs:
                [_, ..middle, _] -> middle.fold 0: \v x -> 10 * v + total x
                _ -> 0
total (items [digit 7,digit 4,digit 2,digit 8])
total (items [digit 1,digit 2])"#;
    assert_eq!(compile(src).run(&mut Vec::new(), 256).unwrap(), ["42", "0"]);
    let length = src.replace(
        "middle.fold 0: \\v x -> 10 * v + total x",
        "builtin::length middle",
    );
    assert_eq!(
        compile(&length).run(&mut Vec::new(), 256).unwrap(),
        ["2", "0"]
    );
}

#[test]
fn shared_layout_for_new_nodes_and_back_edges() {
    let source = |n| {
        format!(
            "enum node:
    text int
    nested node
our depth (n:node) acc =
    case n:
        node::text i -> if i == 0: acc else: depth (node::nested (node::text (i - 1))) (acc + 1)
        node::nested child -> depth child acc
depth (node::text {n}) 0"
        )
    };
    let short = compile(&source(1));
    let long = compile(&source(1000));
    assert_eq!(short.control_words(), long.control_words());
    assert_eq!(long.run(&mut Vec::new(), 8192).unwrap(), ["1000"]);
}

#[test]
fn dynamic_input_and_nested_choices_keep_the_chosen_payload() {
    let src = "enum node:
    text int
    nested node
our depth (n:node): int =
    case n:
        node::text i -> i
        node::nested child -> depth child + 1
my choose b = if b: node::text 3 else: node::nested (node::text 5)
depth (choose false)
depth (node::nested (choose true))";
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["6", "4"]);
}

#[test]
fn recursive_slices_use_both_offsets_and_preserve_order() {
    let src = r#"enum node:
    text str
    paragraph (list node)
our read (n:node): str =
    case n:
        node::text i -> i
        node::paragraph xs -> collect xs
our collect (xs:list node): str =
    case xs:
        [a, ..inner, z] -> read a + collect inner + read z
        [x] -> read x
        [] -> ""
collect [node::text "a", node::paragraph [], node::paragraph [node::text "b",node::text "c"], node::text "d"]"#;
    check(
        src,
        &[("read", "node -> str"), ("collect", "list (node) -> str")],
    );
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        [r#""abcd""#]
    );
}

#[test]
fn both_shots_resume_the_same_tree_with_a_private_cursor() {
    let src = "act ask:
    our get: () -> int
enum node:
    text int
    inject (() -> [ask] node)
    paragraph (list node)
our source (): [ask] node = node::text (ask::get())
our total (n:node): [ask] int =
    case n:
        node::text i -> i
        node::inject f -> total (f())
        node::paragraph xs -> count xs
our count (xs:list node): [ask] int =
    case xs:
        [] -> 0
        [x, ..more] -> total x + count more
my tree = node::paragraph [node::text 1,node::paragraph [node::inject source,node::text 3]]
my h (a: [ask] int) = catch a:
    ask::get(), k -> h (k 2) + h (k 5)
    v -> v
h (total tree)";
    check(
        src,
        &[
            ("source", "() -> [ask] node"),
            ("total", "node -> [ask] int"),
            ("count", "list (node) -> [ask] int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 512).unwrap(), ["15"]);
    let bare = src.replace("h (k 2) + h (k 5)", "k 2 + k 5");
    let issue = Prelude::standard()
        .unwrap()
        .inspect_script(bare.into())
        .err()
        .unwrap();
    assert!(matches!(issue.cause, Cause::Unhandled(_)));
}

#[test]
fn reinstall_a_record_in_label_order_after_reordering_and_swapping_fields() {
    let src = "act ask:
    our get: () -> int
struct backend { a: int, b: int }
my h (p:backend) (a:[ask] int) = catch a:
    ask::get(), k -> h (backend { b:p.a, a:p.b }) (k p.a)
    v -> v + p.b
h (backend {a:2,b:7}) (ask::get() + ask::get())";
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["16"]);
}

#[test]
fn a_declared_field_grants_its_named_row_on_the_next_crossing_only() {
    for (decl, body, arg) in [
        (
            "enum task = defer (() -> [ask] int)",
            "case t: task::defer f -> catch f(): ask::get(), k -> k 1",
            "task::defer source",
        ),
        (
            "struct task {run: () -> [ask] int}",
            "catch t.run(): ask::get(), k -> k 1",
            "task {run:source}",
        ),
    ] {
        let src = format!(
            "act ask:
    our get: () -> int
{decl}
my source () = ask::get()
our inside (t:task) = {body}
catch inside ({arg}): ask::get(), k -> k 2"
        );
        assert_eq!(compile(&src).run(&mut Vec::new(), 128).unwrap(), ["1"]);
        // With no resumption the shallow handler removes the only visible key.
        check(&src.replace("-> k 1", "-> 1"), &[("inside", "task -> int")]);
    }
}

#[test]
fn a_field_permission_cannot_cancel_a_previous_hidden_boundary() {
    let src = "act ask:
    our get: () -> int
struct task 'e {run: () -> [ask,'e] int}
my source () = ask::get()
our inside (t:task 'e) = catch t.run(): ask::get(), k -> 1
our relay f = inside (task {run:f})
catch relay source: ask::get(), k -> k 2";
    check(
        src,
        &[
            ("inside", "task 'e -> ['e] int"),
            ("relay", "(() -> ['e] int) -> ['e] int"),
        ],
    );
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["2"]);
}

#[test]
fn recursive_arguments_and_results_retain_one_checked_instantiation() {
    let src = "enum tree 'a = empty | node 'a (tree 'a) (tree 'a)
use tree::*
my sum t =
    case t:
        empty -> 0
        node n l r -> n + sum l + sum r
my insert x t =
    case t:
        empty -> node x empty empty
        node k l r -> if x < k: node k (insert x l) r else: node k l (insert x r)
my ctor = tree::node 12
my left = ctor empty
my a = left (node 30 empty empty)
my b = insert 15 a
sum a
sum b
sum (insert 20 b)
sum a";
    let explicit = src.replace("my insert x t", "our insert (x:int) (t:tree int):tree int");
    // This constructor is lowered before the empty arm can supply the
    // result type. The first child already contains a recursive call.
    let reversed = src
        .replace(
            "empty | node 'a (tree 'a) (tree 'a)",
            "node 'a (tree 'a) (tree 'a) | empty",
        )
        .replace("        empty -> node x empty empty\n", "")
        .replace(
            "(insert x r)",
            "(insert x r)\n        empty -> node x empty empty",
        );
    for source in [src, &explicit, &reversed] {
        assert_eq!(
            compile(source).run(&mut Vec::new(), 128).unwrap(),
            ["42", "57", "77", "42"]
        );
    }
    let bad = src
        .replace("my a =", "my a:tree int =")
        .replace("node 30", "node \"bad\"");
    assert_eq!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn a_tree_argument_can_be_instantiated_again_with_different_parameters() {
    let src = r#"enum tree 'k 'v = empty | node 'k 'v (tree 'k 'v) (tree 'k 'v)
use tree::*
my find k x =
    case x:
        empty -> nil
        node key v l r -> if key == k: just v else: if k < key: find k l else: find k r
find 2 (node 1 "hi" empty (node 2 "yes" empty empty))
find "a" (node "b" 1 (node "a" 2 empty empty) empty)
find "z" (node "b" 42 empty empty)"#;
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        [r#"opt::just "yes""#, "opt::just 2", "opt::nil"]
    );
}

#[test]
fn generic_children_in_a_record_and_in_a_list_unpack_their_own_payloads() {
    let record = "enum tree 'a = leaf | node {left:tree 'a,value:'a,right:tree 'a}
use tree::*
my total t =
    case t:
        leaf -> 0
        node {left:l,right:r,value:n} -> n + total l + total r
total (node {right:leaf,left:node {left:leaf,right:leaf,value:8}, value:9})";
    assert_eq!(compile(record).run(&mut Vec::new(), 128).unwrap(), ["17"]);
    let list = r#"enum tree 'a = leaf 'a | branch (list (tree 'a))
use tree::*
my total t =
    case t:
        leaf n -> n
        branch xs -> xs.fold 0: \a x -> a + total x
total (branch [leaf 1, branch [leaf 2,leaf 3]])
total (branch [])"#;
    assert_eq!(compile(list).run(&mut Vec::new(), 128).unwrap(), ["6", "0"]);
}

#[test]
fn closed_positional_variants_can_be_partially_applied_too() {
    let src = "enum expr = num int | add expr expr
my inc = expr::add (expr::num 1)
my eval e =
    case e:
        expr::num n -> n
        expr::add l r -> eval l + eval r
eval (inc (expr::num 41))";
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["42"]);
}

#[test]
fn recursive_record_with_children_projects_only_the_selected_node() {
    let src = r#"struct node { n:int, sons:list node }
my total (x:node) =
    x.sons.fold x.n: \n y -> n + total y
my first (x:node) =
    if builtin::length x.sons == 0: x.n
    else: first x.sons[0]
my leaf = node {n:1,sons:[]}
my a = node {n:20,sons:[node {n:20,sons:[leaf]},leaf]}
my b = node {n:0,sons:[a,leaf,a]}
total leaf
total a
total b
first b"#;
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["1", "42", "85", "1"]
    );
    let bad = format!(
        "struct other {{ n:int, sons:list other }}\n{}",
        src.replace("my leaf = node", "my leaf = other")
    );
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .is_err()
    );
}

#[test]
fn recursive_structure_result_works_with_and_without_an_annotation() {
    let src = r#"struct node { n:int, sons:list node }
my total (x:node) =
    x.sons.fold x.n: \n y -> n + total y
my build n =
    if n == 1: node {n:1,sons:[]}
    else: node {n:n,sons:[build (n - 1)]}
total (build 10)"#;
    let explicit = src.replace("my build n", "our build (n:int):node");
    let generic = src
        .replace(
            "node { n:int, sons:list node }",
            "node 'a { n:'a, sons:list (node 'a) }",
        )
        .replace("x:node", "x:node int");
    for source in [src, &explicit, &generic] {
        assert_eq!(compile(source).run(&mut Vec::new(), 256).unwrap(), ["55"]);
    }
}

#[test]
fn recursive_struct_checks_concrete_parameters_inside_the_children() {
    let src = r#"struct node 'a { n:'a, sons:list (node 'a) }
my total (x:node int) =
    x.sons.fold x.n: \n y -> n + total y
my a = node {n:20,sons:[]}
my b = node {n:22,sons:[a]}
my branch flag = if flag: b else: a
total (branch true)
total (branch false)"#;
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["42", "20"]
    );
    let bad = r#"struct node 'a { value:'a, kids:list (node 'a) }
my see (x:node int) = 1
see (node {value:20,kids:[node {value:"bad",kids:[]}]})"#;
    assert_eq!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn optional_children_capture_their_actual_tags_and_distinct_branches() {
    let src = "struct tree { value:int, left:opt tree, right:opt tree }
my total (x:tree) =
    my a = case x.left:
        nil -> 0
        just y -> total y
    my b = case x.right:
        nil -> 0
        just y -> total y
    x.value + 10 * a + b
my leaf = tree {value:1,left:nil,right:nil}
my branch = tree {value:2,left:just leaf,right:nil}
total (tree {value:3,left:just branch,right:just leaf})
total (tree {value:3,left:just leaf,right:just branch})";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["124", "25"]
    );
}

#[test]
fn optional_children_can_be_built_in_a_recursive_frame_or_a_branch() {
    let src = "struct node { value:int, tail:opt node }
my sum (x:node) =
    case x.tail:
        nil -> x.value
        just y -> x.value + sum y
my build n =
    if n == 1: node {value:1,tail:nil}
    else: node {value:n,tail:just (build (n-1))}
my first flag = node {value:20,tail:if flag: just (node {value:22,tail:nil}) else: nil}
sum (first true)
sum (first false)
sum (build 9)";
    assert_eq!(
        compile(src).run(&mut Vec::new(), 256).unwrap(),
        ["42", "20", "45"]
    );
}

#[test]
fn option_retains_its_parent_family_and_parameter() {
    let src = "enum chain 'a = link 'a (opt (chain 'a))
use chain::*
my sum (x:chain int) =
    case x:
        link n t -> case t:
            nil -> n
            just y -> n + sum y
sum (link 20 (just (link 22 nil)))";
    let closed = src
        .replace(
            "chain 'a = link 'a (opt (chain 'a))",
            "chain = link int (opt chain)",
        )
        .replace("x:chain int", "x:chain");
    for source in [src, &closed] {
        assert_eq!(compile(source).run(&mut Vec::new(), 128).unwrap(), ["42"]);
    }
    let bad = r#"struct node 'a { value:'a, tail:opt (node 'a) }
my accept (x:node int) = 1
accept (node {value:1,tail:just (node {value:"bad",tail:nil})})"#;
    assert_eq!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .err()
            .unwrap()
            .cause,
        Cause::InconsistentTypes
    );
}

#[test]
fn finite_products_in_type_parameters_have_distinct_leaf_slots() {
    let src = r#"enum tree 'a = empty | branch (tree 'a,tree 'a) | leaf 'a
use tree::*
my total t =
    case t:
        empty -> 0
        leaf n -> n.1.0
        branch l r -> total l + total r
my a = branch empty (leaf (1,(20,"a")))
my b = branch (leaf (2,(22,"b"))) a
total (branch a b)"#;
    assert_eq!(compile(src).run(&mut Vec::new(), 128).unwrap(), ["62"]);
    let records = src
        .replace("n.1.0", "n.value")
        .replace(r#"(1,(20,"a"))"#, r#"{value:20,name:"a"}"#)
        .replace(r#"(2,(22,"b"))"#, r#"{name:"b",value:22}"#);
    assert_eq!(compile(&records).run(&mut Vec::new(), 128).unwrap(), ["62"]);
    let bad = src.replace(r#"(2,(22,"b"))"#, r#"(2,(22,"b",0))"#);
    assert!(
        Prelude::standard()
            .unwrap()
            .compile_script(bad.into())
            .is_err()
    );
}

#[test]
fn a_missing_parameter_payload_gets_its_layout_from_the_checked_port() {
    let src = r#"enum tree 'a = empty | node 'a (tree 'a) (tree 'a)
use tree::*
our build (n:int):tree (int,str) =
    if n == 0: empty
    else: node (n,"item") empty (build (n - 1))
my total (t:tree (int,str)) =
    case t:
        empty -> 0
        node n l r -> n.0 + total l + total r
total empty
total (build 0)
total (build 9)"#;
    assert_eq!(
        compile(src).run(&mut Vec::new(), 128).unwrap(),
        ["0", "0", "45"]
    );
    let record = src
        .replace("(int,str)", "{k:int,label:str}")
        .replace("n.0", "n.k")
        .replace(r#"(n,"item")"#, r#"{label:"item",k:n}"#);
    assert_eq!(
        compile(&record).run(&mut Vec::new(), 128).unwrap(),
        ["0", "0", "45"]
    );
}

#[test]
fn stored_arrow_and_enum_share_the_declared_key_slot() {
    let src = r#"enum pair 'k 'v = box 'k 'v | vacant
struct checked 'k 'v 'e { less:'k -> ['e] 'k -> ['e] bool, value:pair 'k 'v }
my make less x = checked {less:less,value:x}
my lt (x:int) =
    say x
    \y -> x < y
my a = make lt (pair::box 2 "b")
case a.value:
    pair::box k v -> a.less 1 k
    pair::vacant -> false"#;
    let mut output = Vec::new();
    assert_eq!(compile(src).run(&mut output, 128).unwrap(), ["true"]);
    assert_eq!(output, b"1\n");
    output.clear();
    let empty = src.replace(r#"pair::box 2 "b""#, "pair::vacant");
    assert_eq!(compile(&empty).run(&mut output, 128).unwrap(), ["false"]);
    assert!(output.is_empty());
    let bad = src.replace("pair::box 2", r#"pair::box "oops""#);
    let issue = Prelude::standard()
        .unwrap()
        .compile_script(bad.into())
        .err()
        .unwrap();
    assert_eq!(issue.cause, Cause::InconsistentTypes);
}

const TREE_FOLD: &str = r#"enum tree 'k 'v = tip | node 'k 'v (tree 'k 'v) (tree 'k 'v)
use tree::*
my visit t z f =
    case t:
        tip -> z
        node k v l r -> visit r (f (visit l z f) (k,v)) f
struct bag 'k 'v {root:tree 'k 'v} with:
    impl Fold:
        type item = ('k,'v)
        our p.fold z f = visit p.root z f
my b = bag {root:node 2 "b" (node 1 "a" tip tip) (node 3 "c" tip tip)}"#;

#[test]
fn recursive_in_order_fold_uses_the_callback_result_shape_on_both_branches() {
    let src = format!(
        r#"{TREE_FOLD}
my gather s item = s + [item]
my save (s:list (int,str)) (p:(int,str)) = s + [p]
my empty_bag = bag {{root:tip}}
say: empty_bag.fold [] gather
say: b.fold [] gather
say: b.fold [] save
say: b.map: \p -> p.1
say: (each b).list
for (k,v) in b:
    if k == 2: next
    say (k,v)"#
    );
    let mut out = Vec::new();
    compile(&src).run(&mut out, 512).unwrap();
    assert_eq!(out, b"[]\n[(1, a), (2, b), (3, c)]\n[(1, a), (2, b), (3, c)]\n[a, b, c]\n[(1, a), (2, b), (3, c)]\n(1, a)\n(3, c)\n");
}

#[test]
fn explicit_loop_targets_survive_recursive_callback_windows() {
    let src = format!(
        r#"{TREE_FOLD}
my $once = true
for 'outer (i,word) in b:
    for j in 0..3:
        if i == 2: next 'outer
        if i == 3: 'outer.last
        say j
        if $once:
            &once = false
            'outer.redo
        last
    say word
say 9"#
    );
    let mut output = Vec::new();
    compile(&src).run(&mut output, 128).unwrap();
    assert_eq!(output, b"0\n0\na\n9\n");
}

const GENERIC_TREE: &str = r#"enum bush 'a = tip | twig 'a (bush 'a) (bush 'a)
use bush::*
my prepend x xs =
    case xs:
        tip -> twig x tip tip
        twig k l r -> twig x (prepend k l) r
my visit t acc f =
    case t:
        tip -> acc
        twig k l r -> visit l (visit r (f acc k) f) f
my values t = visit t []: \a k -> a + [k]
my gather xs = xs.fold tip: \t x -> prepend x t"#;

#[test]
fn generic_tree_arguments_follow_the_instantiated_item_and_callback() {
    let src = format!(
        r#"{GENERIC_TREE}
say: values (gather [(2,"b"),(1,"a")])
say: values (gather [[1,2],[3]])
say: values (gather [nil,just 2])
my a = prepend {{x:1,k:[2,3]}} tip
my c = prepend {{x:2,k:[4,5,6]}} a
say: values c
say: values a"#
    );
    let mut out = Vec::new();
    compile(&src).run(&mut out, 256).unwrap();
    assert_eq!(
        String::from_utf8(out).unwrap(),
        concat!(
            "[(1, a), (2, b)]\n[[3], [1, 2]]\n[just 2, nil]\n",
            "[{k: [4, 5, 6], x: 2}, {k: [2, 3], x: 1}]\n[{k: [2, 3], x: 1}]\n"
        )
    );
}

#[test]
fn empty_tree_has_no_item_on_which_to_specialize_a_predicate() {
    let src = format!(
        r#"{GENERIC_TREE}
my count test xs =
    case xs:
        tip -> 0
        twig k l r -> (if test k: 1 else: 0) + count test l + count test r
my check k =
    say 99
    k.0 == 2
say: count check tip
say: count check (gather [])"#
    );
    let mut out = Vec::new();
    compile(&src).run(&mut out, 256).unwrap();
    assert_eq!(out, b"0\n0\n");
}

#[test]
fn duplicate_keys_survive_nested_construction_and_empty_slices() {
    let src = r#"enum folder = leaf int | children (list (str, folder))
use folder::*
my keys t =
    case t:
        leaf n -> ""
        children pairs -> pairs.fold "": \s p -> s + p.0 + keys p.1
my branch = children [("B", leaf 1), ("A", leaf 2)]
say: keys (children [("X",branch),("X",branch),("",children [])])
say: keys (children [])"#;
    let mut output = Vec::new();
    compile(src).run(&mut output, 256).unwrap();
    assert_eq!(output, b"XBAXBA\n\n");
}

#[test]
fn pair_layout_in_a_child_list_includes_its_field_order() {
    let src = r#"enum node = leaf int | edges(list (str,node),list (node,int),list node)
use node::*
my sum t =
    case t:
        leaf n -> n
        edges a b c -> (if a[0].0 == "key": 3 else: 0) + sum a[0].1 + b[0].1 + sum b[0].0 + sum c[0]
say: sum (edges [("key",leaf 1)] [(leaf 2, 7)] [leaf 29])"#;
    let mut output = Vec::new();
    compile(src).run(&mut output, 256).unwrap();
    assert_eq!(output, b"42\n");
}

#[test]
fn items_in_a_subslice_retain_their_key_and_child() {
    let src = r#"enum expr = atom int | items (list (str,expr))
use expr::*
my total t =
    case t:
        atom n -> n
        items ps ->
            case ps:
                [_, ..inner, _] -> inner.fold 0: \s pair -> s + total pair.1
                _ -> 0
my t = items [("a",atom 100),("k",atom 40),("k",atom 2),("b",atom 200)]
say: total t
say: total (items [("!",t),("x",t),("?",t)])"#;
    let mut output = Vec::new();
    compile(src).run(&mut output, 256).unwrap();
    assert_eq!(output, b"42\n42\n");
}

#[test]
fn recursive_list_argument_visits_each_pair_once() {
    let src = r#"enum expr = atom int | items (list (str,expr))
use expr::*
our total (v:expr): int =
    case v:
        atom n -> n
        items ps -> walk ps
our walk (xs:list (str,expr)):int =
    case xs:
        [p,..rest] -> total p.1 + walk rest
        [] -> 0
say: total (items [("a",atom 1),("a",items [("b",atom 41)])])"#;
    let mut output = Vec::new();
    compile(src).run(&mut output, 256).unwrap();
    assert_eq!(output, b"42\n");
}

#[test]
fn child_type_is_specialized_across_keyed_edges() {
    let src = r#"enum tree 'a = leaf 'a | path (list (str, tree 'a))
use tree::*
my total t =
    case t:
        leaf k -> k
        path xs -> xs.fold 0: \n x -> n + total x.1
my a:tree int = path [("k",leaf 1),("b",leaf 41)]
say: total a"#;
    let mut output = Vec::new();
    compile(src).run(&mut output, 256).unwrap();
    assert_eq!(output, b"42\n");
}

#[test]
fn keys_and_children_are_checked_separately() {
    for source in [
        r#"enum expr = v int | entries (list (str, expr))
use expr::*
my bad = entries [(1,v 2)]
say 0"#,
        r#"enum expr = v int | entries (list (str, expr))
use expr::*
my bad = entries [("x",2)]
say 0"#,
        r#"enum tree 'a = leaf 'a | path (list (str, tree 'a))
use tree::*
my total t =
    case t:
        leaf k -> k
        path xs -> xs.fold 0: \n x -> n + total x.1
my a:tree int = path [("k",leaf 1),("b",leaf true)]
say: total a"#,
    ] {
        assert!(
            Prelude::standard()
                .unwrap()
                .compile_script(source.into())
                .is_err(),
            "{source}"
        );
    }
}

#[test]
fn a_list_reader_constrains_the_payload_even_if_it_never_visits_a_node() {
    const TREE: &str = "enum t 'a:
    leaf
    node 'a (t 'a)
my f (xs:list (t int)) = xs
my g xs = f xs";
    let src = format!(
        "{TREE}
my empty:list (t int) = []
g empty
case (g [t::node 7 t::leaf])[0]: t::node x _ -> x, t::leaf -> 0"
    );
    assert_eq!(
        compile(&src).run(&mut Vec::new(), 256).unwrap(),
        ["[]", "7"]
    );

    let lib = Prelude::standard().unwrap();
    for body in [
        "f [t::node true t::leaf]",
        "g [t::node \"hello\" t::leaf]",
        "my unused () = g [t::node [1] t::leaf]",
        "my ignore (xs:list (t int)) = 2\nignore [t::node true t::leaf]",
    ] {
        let src = format!("{TREE}\n{body}");
        for error in [
            lib.inspect_script(src.clone().into()).err().expect(&src),
            lib.compile_script(src.clone().into()).err().expect(&src),
        ] {
            assert_eq!(error.cause, Cause::InconsistentTypes, "{src}");
        }
    }
}

#[test]
fn an_early_call_can_select_a_callback_supplied_on_a_later_back_edge() {
    let src = r#"enum tree 'v = tip | fork 'v (tree 'v)
my plus (x:int) n=x+n
my walk n t = case t:
    tree::tip -> 0
    tree::fork f r ->
        if n==0: f 3 else: walk (n-1) (tree::fork (plus 12) r)
walk 0 (tree::fork (plus 7) tree::tip)
walk 2 (tree::fork (plus 7) tree::tip)"#;
    assert_eq!(
        compile(src).run(&mut Vec::new(), 512).unwrap(),
        ["10", "15"]
    );
}
