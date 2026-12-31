//! §2.2. `our` on a member of a companion or a role stops at its band.
use super::*;

const SHAPES: &str = r#"pub struct p {v: int} with:
    pub q.open = q.v
    our q.band = 2
    our q.sized n = q.v + n
    our q.lt(other: p) = q.v < other.v
    my q.secret = 5
    pub q.all = q.band + q.secret
pub struct pair(int, int) with:
    pub q.open = 1
    our q.band = 2
pub type w 'a with:
    struct self {inner: 'a}
    pub q.open = 1
    our q.band = 2
pub make() = p {v: 1,}
pub make_pair() = pair(1, 2)
pub make_w() = w {inner: 1,}
pub read(x: p) = x.band
pub loose x = x.band
pub inside() = loose(make())
"#;

const ROLE: &str = r#"pub role r 'a:
    pub a.open: int
    our a.band: int
    pub a.both = a.open + a.band
impl int: r:
    our x.open = 1
    our x.band = 2
pub struct own {v: int}
impl own: r:
    our x.open = 3
    our x.band = 4
pub make() = own {v: 1,}
pub sum(x: 'a) =
    where 'a: r
    x.open + x.band
pub loose x = x.band
"#;

const MAKE: &str = r#"pub role make 'r:
    pub text: str -> 'r
    our quiet: str -> 'r
impl make str:
    our text x = x
    our quiet x = "quiet " + x
pub here(): str = make::quiet "a"
"#;

fn accept(p: &Project, main: &str, expected: &str) {
    p.write("main.yu", main);
    p.ok(&["check", "main.yu"]);
    assert_eq!(p.ok(&["run", "main.yu"]), expected, "{main}");
}

fn reject(p: &Project, main: &str, hint: &str) {
    p.write("main.yu", main);
    p.fails(&["check", "main.yu"], hint);
    p.fails(&["run", "main.yu"], "");
}

#[test]
fn a_companion_exports_its_public_methods_but_not_its_band_methods() {
    let p = Project::new();
    p.write("shapes.yu", SHAPES);
    let shapes = "use realm/shapes::{make, make_pair, make_w, read, inside}\n";
    for (body, expected) in [
        ("say: make().open", "1\n"),
        ("say: make_pair().open", "1\n"),
        ("say: make_w().open", "1\n"),
        // The body of a public name still reads the whole companion.
        ("say: make().all", "7\n"),
        ("say: read: make()", "2\n"),
        ("say: inside()", "2\n"),
    ] {
        accept(&p, &format!("{shapes}{body}\n"), expected);
    }
    for (body, hint) in [
        ("say: make().band", "{band}"),
        ("say: make_pair().band", "{band}"),
        ("say: make_w().band", "{band}"),
        ("say: make().sized 3", "{sized}"),
        ("say: make() < make()", "InconsistentTypes"),
        // The receiver is known only after the function.
        ("our f x = x.band\nsay: f(make())", "{band}"),
        ("say: [make()].map \\x -> x.band", "{band}"),
        // An unused body follows the same rule.
        ("our f() = make().band\nsay 3", "InconsistentTypes"),
        ("our f = make().sized\nsay 3", "{sized}"),
    ] {
        reject(&p, &format!("{shapes}{body}\n"), hint);
    }
    // Every file of the band sees them, and nothing else changes for it.
    accept(
        &p,
        "mod shapes;\nuse shapes::*\nsay: make().band + make().sized 3\nsay: make() < make()\nsay: make_pair().band + make_w().band\n",
        "6\nfalse\n4\n",
    );
}

#[test]
fn a_hidden_method_leaves_its_name_to_the_reader() {
    let p = Project::new();
    p.write("shapes.yu", SHAPES);
    accept(
        &p,
        "use realm/shapes::make\nstruct z {w: int} with:\n    our q.band = 7\nstruct y {band: int}\nour f x = x.band\nsay: f(z {w: 1,}) + f(y {band: 1,})\nsay: make().open\n",
        "8\n1\n",
    );
}

#[test]
fn a_generic_function_selects_at_its_own_band() {
    let p = Project::new();
    p.write(
        "tools.yu",
        "pub label_of x = x.label\npub total xs =\n    my $n = 0\n    for x in xs: &n = $n + x\n    $n\n",
    );
    let main = "use realm/tools::*\nstruct z {w: int} with:\n    pub q.label = 7\nsay: label_of(z {w: 1,})\n";
    accept(&p, main, "7\n");
    reject(&p, &main.replace("pub q.label", "our q.label"), "{label}");
    // The library acts for its caller, so a loop finds the fold of a
    // program although the program does not publish it.
    accept(
        &p,
        "use realm/tools::*\nstruct bag {xs: list int} with:\n    our b.fold z f = b.xs.fold z f\nmy $n = 0\nfor x in (bag {xs: [1, 2],}): &n = $n + x\nsay $n\nsay: total [3, 4]\n",
        "3\n7\n",
    );
}

#[test]
fn a_role_exports_its_public_members_but_not_its_band_members() {
    let p = Project::new();
    p.write("roles.yu", ROLE);
    let roles = "use realm/roles::{make, sum, loose}\n";
    for (body, expected) in [
        ("say: 1.open + make().open", "4\n"),
        ("say: 1.both", "3\n"),
        ("say: sum 1 + sum(make())", "10\n"),
        ("say: loose 1", "2\n"),
        (
            "our f(x: 'a) =\n    where 'a: r\n    x.open\nsay: f 1",
            "1\n",
        ),
        // The name is free here, also for a role of this band.
        ("struct z {band: int}\nsay: (z {band: 5,}).band", "5\n"),
        (
            "struct z {w: int} with:\n    our q.band = 6\nsay: (z {w: 5,}).band",
            "6\n",
        ),
        (
            "role mine 'a:\n    our a.band: str\nimpl int: mine:\n    our x.band = \"mine\"\nsay: 1.band",
            "mine\n",
        ),
    ] {
        accept(&p, &format!("{roles}{body}\n"), expected);
    }
    for (body, hint) in [
        ("say: 1.band", "Unknown(\"band\")"),
        ("say: make().band", "{band}"),
        ("our f x = x.band\nsay: f(make())", "{band}"),
        ("our f() = make().band\nsay 3", "InconsistentTypes"),
        (
            "our f(x: 'a) =\n    where 'a: r\n    x.band\nsay: f 1",
            "InconsistentTypes",
        ),
    ] {
        reject(&p, &format!("{roles}{body}\n"), hint);
    }
    p.write("child.yu", "pub seen() = 1.band\npub read x = x.band\n");
    accept(
        &p,
        &format!("mod child;\nuse child::*\n{ROLE}say: seen() + read(make())\n"),
        "6\n",
    );
}

#[test]
fn an_impl_supplies_only_the_members_that_its_band_sees() {
    let p = Project::new();
    p.write("roles.yu", ROLE);
    let own = "use realm/roles::sum\nstruct z {w: int}\nimpl z: r:\n    our x.open = 5\n";
    // The member without a default can come from nowhere else.
    reject(&p, &format!("{own}say 3\n"), "InconsistentTypes");
    reject(
        &p,
        &format!("{own}    our x.band = 6\nsay 3\n"),
        "Unknown(\"band\")",
    );
    p.write(
        "roles.yu",
        "pub role r 'a:\n    pub a.base: int\n    our a.twice = a.base * 2\n    pub a.four = a.twice * 2\npub y = 1\n",
    );
    let own = "use realm/roles::y\nstruct z {w: int}\nimpl z: r:\n    our x.base = x.w\n";
    accept(&p, &format!("{own}say: (z {{w: 5,}}).four\n"), "20\n");
    reject(
        &p,
        &format!("{own}    our x.twice = 1\nsay 3\n"),
        "Unknown(\"twice\")",
    );
}

#[test]
fn a_member_without_a_receiver_follows_the_same_rule() {
    let p = Project::new();
    p.write("makes.yu", MAKE);
    let makes = "use realm/makes::here\n";
    for (body, expected) in [
        ("say: here()", "quiet a\n"),
        ("our f(): str = make::text \"a\"\nsay: f()", "a\n"),
        (
            "use make::*\nour quiet x = x + \"!\"\nour f(): str = quiet(text \"a\")\nsay: f()",
            "a!\n",
        ),
    ] {
        accept(&p, &format!("{makes}{body}\n"), expected);
    }
    for (body, hint) in [
        ("our f(): str = make::quiet \"a\"\nsay: f()", "make::quiet"),
        ("use make::quiet\nsay 3", "Unknown(\"quiet\")"),
        (
            "use make::*\nour f(): str = quiet \"a\"\nsay 3",
            "Unknown(\"quiet\")",
        ),
        (
            "impl make int:\n    our text x = 1\n    our quiet x = 2\nsay 3",
            "Unknown(\"quiet\")",
        ),
    ] {
        reject(&p, &format!("{makes}{body}\n"), hint);
    }
    p.write("child.yu", "pub seen(): str = make::quiet \"b\"\n");
    accept(
        &p,
        &format!("mod child;\nuse child::seen\n{MAKE}say: seen()\n"),
        "quiet b\n",
    );
}

#[test]
fn the_library_keeps_its_internal_members() {
    let p = Project::new();
    let series =
        "use std::stats::dataframe::*\nmy c = int_series {values:[1,2],present:[true,true]}\n";
    accept(
        &p,
        &format!("{series}say: c.running_sum.values\n"),
        "[1, 3]\n",
    );
    reject(
        &p,
        &format!("{series}say: c.offset_size\n"),
        "{offset_size}",
    );
    reject(
        &p,
        "use std::physics::*\nsay: catch world::advance 3: world::advance n, k -> n\n",
        "Unknown(\"advance\")",
    );
    // A program can write its own handler of a junction.
    accept(
        &p,
        "our pick() = if junction::or(): 1 else: 2\nsay: pick()\nsay: catch (if (catch junction::or(): junction::or(), k -> k false): 1 else: 2): v -> v\n",
        "1\n2\n",
    );
}
