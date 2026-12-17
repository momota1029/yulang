// Exercise the original sources separately from the examples ported to the UI.
// Requires the yulang2-oracle tag, compiled Wasm builds and the native CLI.
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import ts from "typescript";
import { initSync, Playground } from "../src/wasm/yu_playground.js";
import { familySource, familyTypes } from "./family-rows.mjs";
import { armGuardSource, armGuardTypes, armSource, armTypes, choiceSource, choiceTypes, guardSource, guardTypes, junctionGuardSource, junctionGuardTypes, shotsSource, shotsTypes } from "./multiplicity.mjs";
import { localEchoSource, localEchoTypes } from "./local-echo.mjs";

const [, , legacyPath, cli] = process.argv;
if (!legacyPath || !cli) throw new Error("Expected the old wasm-bindgen directory and yulang binary");
const root = fileURLToPath(new URL("../../../", import.meta.url));
const tag = "yulang2-oracle";
const git = (...args) => execFileSync("git", args, { cwd: root, encoding: "utf8" });
const original = file => git("show", tag + ":" + file);

// Read cooked strings (including the callback lambda and escaped backticks)
// without executing historical JavaScript or requiring a browser.
function playgroundSources(source, imported = false) {
    const file = ts.createSourceFile("main.ts", source, ts.ScriptTarget.Latest);
    const field = (obj, key) => obj.properties.find(p => p.name.getText(file) === key).initializer;
    const result = new Map();
    const files = new Map();
    if (imported) {
        for (const decl of file.statements.filter(ts.isImportDeclaration)) {
            const path = decl.moduleSpecifier.text;
            if (!path?.endsWith(".yu?raw")) continue;
            const data = readFileSync(resolve(root, "web/playground/src", path.slice(0, -4)), "utf8");
            files.set(decl.importClause.name.text, data);
        }
    }
    for (const item of file.statements.filter(ts.isVariableStatement)) {
        for (const decl of item.declarationList.declarations) {
            if (decl.name.getText(file) !== "examples") continue;
            for (const example of decl.initializer.elements) {
                const name = field(field(example, "label"), "en").text;
                const text = field(example, "source");
                assert.ok(!result.has(name), name);
                assert.ok(imported ? ts.isIdentifier(text) : ts.isNoSubstitutionTemplateLiteral(text), name);
                result.set(name, imported ? files.get(text.text) : text.text);
            }
        }
    }
    return result;
}

const old = await import(pathToFileURL(resolve(legacyPath, "wasm.js")));
old.initSync({ module: readFileSync(resolve(legacyPath, "wasm_bg.wasm")) });
initSync({ module: readFileSync(new URL("../src/wasm/yu_playground_bg.wasm", import.meta.url)) });
const playground = new Playground();
const invalid = new Map([
    ["Type Mismatch", "InconsistentTypes"],
    ["Parameter Provenance", "InconsistentTypes"],
    ["Tuple Arity", "Arity"],
]);
// Both require the full historical library. The historical Wasm tests
// check all four route lines and require 8080 and api for Config.
const fullLibrary = new Map([
    ["String Match", ["GET color", "SET color = deep-blue", "user alice", "unknown"]],
    ["Config", ["(port, just 8080)", "(service, just \"api\")"]],
]);
const archived = playgroundSources(original("web/playground/src/main.ts"));
assert.equal(archived.size, 19);
const current = playgroundSources(readFileSync(resolve(root, "web/playground/src/examples.ts"), "utf8"), true);
let matched = 0;
let displayed = 0;
let rejected = 0;
let checked = 0;
for (const [name, source] of archived) {
    assert.equal(current.get(name), source, name);
    const out = JSON.parse(playground.run(source));
    if (invalid.has(name)) {
        // The compact legacy profile cannot generate full diagnostics.
        assert.equal(out.error?.message, invalid.get(name), name);
        assert.ok(out.error.start < out.error.end, name);
        assert.equal(out.stdout, "", name);
        rejected++;
    } else if (fullLibrary.has(name)) {
        const lines = fullLibrary.get(name);
        assert.equal(out.error, null, name);
        assert.equal(out.stdout, lines.join("\n") + "\n", name);
        assert.deepEqual(out.roots, lines.map(() => "()"), name);
        checked++;
    } else if (name === "Nondet Once") {
        // The compact profile has the search but lacks the display instance.
        // Compare the actual UI output to the old value before .say.
        assert.equal(out.error, null, name);
        const value = source.replace(/\.once\.say\s*$/, ".once\n");
        assert.notEqual(value, source);
        const baseline = old.run(value, "en");
        assert.equal(baseline.ok, true, name);
        assert.deepEqual(baseline.results.map(r => r.value), ["just (3, 4, 5)"], name);
        assert.equal(out.stdout, baseline.results[0].value + "\n", name);
        displayed++;
    } else {
        assert.equal(out.error, null, name);
        const baseline = old.run(source, "en");
        assert.equal(baseline.ok, true, name);
        assert.ok(out.stdout, name);
        let line = 0;
        const numbered = out.stdout.replace(/^.+/gm, text => "Out " + (++line) + ": " + text);
        assert.equal(numbered, baseline.stdout, name);
        matched++;
    }
}
assert.equal(rejected, invalid.size);
assert.equal(displayed, 1);
assert.equal(checked, fullLibrary.size);
assert.equal(matched + displayed + rejected + checked, 19);
console.log("Playground:", archived.size, "identical sources,", matched, "matching stdout,", displayed, "displayed value,", checked, "expected outputs,", rejected, "expected diagnostics");

// Additional cross-version probes. Separately check the public type
// in 0.2.0-preview so a successful specialized call alone cannot pass.
const gather = "our results xs = (each xs).list\n";
const scheme = ["results", "'a -> list 'b where 'a: Fold(item = 'b)"];
const iterations = ["[3,1,3]", "(2..4)", "(2..<4)", "[]", "[true,false]"].map(
    xs => [gather + "results " + xs, [scheme]]);
iterations.push([gather + "our pair xs ys = (results xs, results ys)\npair [1] [false]",
    [scheme, ["pair", "'a -> 'b -> (list 'c, list 'd) where 'a: Fold(item = 'c), 'b: Fold(item = 'd)"]]]);
// The older lightweight library needs the explicit import on references
// to branch and reject. Compare tags including the new qualification.
const search = "use std::control::nondet::*\n";
const first = [["first", "'a [nondet, 'r] -> ['r] opt 'a"]];
const saved = [
    [search + "our first (x:[nondet] _) = nondet::once x\nfirst (if nondet::branch(): 7 else: 9)", first],
    [search + "our first (x:[nondet] _) = x.once\nfirst (if nondet::branch(): (if nondet::branch(): nondet::reject() else: 5) else: 6)", first],
    [search + "our first (x:[nondet] _) = once x\nfirst (if nondet::branch(): nondet::reject() else: nondet::reject())", first],
    [search + "our front (xs:[nondet] _) = (each xs).once\nfront (if nondet::branch(): [] else: [7,8])",
        [["front", "'a [nondet, 'r] -> ['r] opt 'b where 'a: Fold(item = 'b)"]]],
    ...["[1,2]", "[]", "(2..<5)", "[true,false]"].map(xs =>
        ["our front xs = (each xs).once\nfront " + xs, [["front", "'a -> opt 'b where 'a: Fold(item = 'b)"]]]),
].map(([source, types]) => [source, types, "opt::"]);
const constructors = [
    ["enum maybe 'a = gone | present 'a\nour f x = maybe::present x\nour g x = if x: f 7 else: maybe::gone\ng true",
        [["f", "'a -> maybe 'a"], ["g", "bool -> maybe int"]], "maybe::"],
];
const conditions = [
    ["our f x=case x: b if b==any [2,3] -> 1, _ -> 2\nf 3", [["f", "float -> int"]]],
    [`our f x=catch x:
    b if all [true,false] -> 1
    _ -> 2
f true`, [["f", "any -> int"]]],
    [junctionGuardSource, junctionGuardTypes],
    ["our test b = if b: 7 elsif true: 4 else: 3\ntest false", [["test", "bool -> int"]]],
    ["if any [false,true]: 7 else: 8", []],
    ["our f xs = if any xs == 2: 7 else: 8\nf [1,2]",
        [["f", "'a -> int where 'a: Fold(item = ('b & float))"]]],
    ["use std::control::junction::*\njunction::junction: any [true,false]", []],
    ["if all [1,2] < any [1,2,3]: 1 else: 0", []],
];
const reduce = "our reduce xs z f = xs.fold z f\n";
const reduction = "'a -> 'b -> (('b | 'c) -> ['e] 'd -> ['e1] 'c) -> ['e, 'e1] ('b | 'c) where 'a: Fold(item = 'd)";
const numeric = "'a -> ('b | int) where 'a: Fold(item = ('b & float))";
const branch = "our f x = (x.fold 0 (\\s x -> if nondet::branch(): s+x else: s))";
const folds = [
    [search + reduce + "our run () = reduce [1,2,3] 0 (\\s x -> if nondet::branch(): x else: s)\nrun().list",
        [["reduce", reduction], ["run", "() -> [nondet] int"]]],
    [search + branch + ".list\nf (1..3)", [["f", "'a -> list ('b | int) where 'a: Fold(item = ('b & float))"]]],
    [search + branch + ".once\nf [1,2,3]", [["f", "'a -> opt ('b | int) where 'a: Fold(item = ('b & float))"]], "opt::"],
    [search + `our t xs = (xs.fold 0 (\\s x -> if nondet::branch(): x else: s)).list
struct box 'a { value: 'a } with:
    impl Fold:
        type item = 'a
        our xs.fold z f = f z xs.value
t (box {value:2})`, [["t", "'a -> list ('b | int) where 'a: Fold(item = 'b)"]]],
    [`struct duo 'a { left: 'a, right: 'a } with:
    impl Fold:
        type item = 'a
        our p.fold z f = f (f (f z p.right) p.left) p.right
our gather a b = (each (duo {left:a,right:b})).list
our visit () = (duo {left:1,right:2}).fold 0 (\\s x -> s*10+x)
visit()`, [["gather", "'a -> 'b -> list ('a | 'b)"], ["visit", "() -> int"]]],
    [`struct box 'a { value: 'a }
impl Fold (box 'v):
    type item = 'v
    our xs.fold z f = f z xs.value
our f x = (each (box {value:x})).list
f 9`, [["f", "'a -> list 'a"]]],
    ["my f a b = a + b\n[1,2,3].fold(0,f)", []],
    ["my z = [1,2,3].fold 1\nz (\\a b -> a*b)", []],
    ["our total xs = xs.fold 0: \\a b -> a + b\ntotal [1,2,3]", [["total", numeric]]],
    ["our gather xs = xs.fold [] (\\s x -> s + [x])\ngather (1..3)",
        [["gather", "'a -> list 'b where 'a: Fold(item = 'b)"]]],
    ["our result xs = xs.fold 1 (\\s x -> s * x)\nresult [2,3,5]", [["result", numeric]]],
    [reduce + "our alias xs z f = reduce xs z f\nour run () = reduce [1,2,3] 0 (\\s x -> s + x)\nrun()",
        [["reduce", reduction], ["alias", reduction], ["run", "() -> int"]]],
];
const visit = ["visit", "'a -> ('b -> ['e[loop]] any) -> ['e] () where 'a: Fold(item = 'b)"];
const control = [
    ...["loop::for_in xs f", "\n    for x in xs: f x"].map(body => [
        `our visit xs (f: _ -> [loop] _) = ${body}
our stop x = last
my go () =
    visit [1] stop
    7
go()`, [visit, ["stop", "any -> [loop] never"]]]),
    ...["loop::for_in (1..5): \\x ->", "for x in 1..5:"].map(head => [
        `my go () =
    my $count = 0
    ${head}
        &count = $count + 1
        if $count < 5: redo
        if x == 2: next
        if x == 4: last
    $count
go()`, []]),
    [`my go () =
    my $n = 0
    my step x =
        &n = $n + 1
        if $n < 5: redo
        if x == 2: next
        if x == 4: last
    loop::for_in (1..5) step
    $n
go()`, []],
    [`my go () =
    my $n = 0
    for i in 1..1:
        if ({ my x = any [1,2]; &n = $n + 1; if $n == 1: redo; false }): 7
    $n
go()`, []],
];
const askState = "act ask:\n    our get: () -> int\n";
const shallow = "'a ['r[ask]] -> int -> ['r] ('a | int)";
const closed = "any [ask, 'r] -> int -> ['r] int";
const callbackType = mask => `(() -> ['e${mask}] int) -> 'a [ask, 'r] -> ['e, 'r] 'a`;
function callbackReply(grant, relay = false) {
    return askState + `    our next_value: () -> int
my ask_more ()=ask::next_value()
our h(f${grant}, x:[ask] _)=catch x:
    ask::get(), k -> h(f, k (f ()))
    ask::next_value(), j -> h(f, j 7)
${relay ? "my relay f=h(f,ask::get())\nour g ()=relay ask_more" : "our g ()=h(ask_more,ask::get())"}
catch g (): ask::next_value(), j -> j 42`;
}
function exchange(params, action) {
    return askState + `    our more: () -> int
my left ()=ask::more()+1
my right ()=ask::more()+2
our h(${params},x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f ()))
    ask::more(), j -> h(f,g,j 7)
our run ()=h(left,right,${action})
catch run(): ask::more(),j -> 42`;
}
const firstGranted = "f: () -> [ask] int,g";
const secondGranted = "f,g: () -> [ask] int";
const exchanged = (a, b) => [["h", `(() -> ['e${a}] int) -> (() -> ['e1${b}] int) -> 'a [ask, 'r] -> ['e, 'r, 'e1] 'a`],
    ["run", "() -> [ask] int"]];
const feedPayload = "act feed:\n    our push: int -> int\nmy one ()=1\n";
const feedRun = "our run n=h(one,feed::push(n)*10000+feed::push(n+1)*100+feed::push(n+2))\nrun 4";
const feedTypes = [["h", "(() -> ['e] int) -> 'a [feed, 'r] -> ['e, 'r] 'a"], ["run", "int -> int"]];
const indices = [
    "our at xs i=xs[i]\nour run (n:int)=at [n,n+1] 1\nrun 4",
    "our first xs=xs[0]\nfirst [23]",
    "our at xs i=xs.index i\n(at [true] 0,at [1] 0)",
    "our read xs i=(xs[i],xs[i])\nread [1] 0",
    "our at xs i=xs[i]\nour go x=at [x] 0\ngo 7",
].map(source => ["use std::list::*\n" + source]);
const handlers = [
    ...["f () * 10 + n", "n"].map(body => [feedPayload + `our h(f,x:[feed] _)=catch x:
    feed::push n, k -> h((\\_ -> ${body}),k (f ()))
` + feedRun, feedTypes]),
    [feedPayload + `our h(f,x:[feed] _)=catch x:
    feed::push n, k -> {my y=n+2;h((\\_ -> f () + y),k (f ()))}
` + feedRun, feedTypes],
    [feedPayload + `our h(f,x:[feed] _)=catch x:
    feed::push n, k -> {my y=[n];h((\\_ -> f () + y[0]),k (f ()))}
` + feedRun, feedTypes],
    [feedPayload + `our h(f,x:[feed] _)=catch x:
    feed::push n, k -> h((\\_ -> f () * 10 + n),k (f ()))
    v -> (v, f ())
` + feedRun, [["h", "(() -> ['e] ('a & int)) -> 'b [feed, 'r] -> ['e, 'r] ('b, ('a | int))"],
        ["run", "int -> (int, int)"]]],
    [feedPayload + `our h(f,x:[feed] _)=catch x:
    feed::push n, k -> h((\\_ -> f () + n),k (f ()))+h((\\_ -> f () + n*10),k (f ()))
our run n=h(one,feed::push(n+1)*100+feed::push(n+2))
run 4`, [["h", feedTypes[0][1] + " where 'a: Add"], feedTypes[1]]],
    [`act feed:
    our push: (int,int) -> int
my one ()=1
our h(f,x:[feed] _)=catch x:
    feed::push (n,m), k -> h((\\_ -> f () * 10 + n + m),k (f ()))
our run n=h(one,(feed::push (n,1))*10000+(feed::push (n+1,1))*100+(feed::push (n+2,1)))
run 4`, feedTypes],
    ...["n", "f () + n", "f () * 10 + n"].map(body => [askState + `my one ()=1
our h(f,n:int,x:[ask] _)=catch x:
    ask::get(), k -> h((\\_ -> ${body}),n+1,k (f ()))
our run n=h(one,n,ask::get()*10000+ask::get()*100+ask::get())
run 4`, [["h", "(() -> ['e] int) -> int -> 'a [ask, 'r] -> ['e, 'r] 'a"], ["run", "int -> int"]]]),
    [askState + `my one ()=1
my h(f,n:int,x:[ask] _)=catch x:
    ask::get(), k -> h((\\_ -> f () + n),n+1,k (f ()))+h((\\_ -> f () + n*10),n+2,k (f ()))
h(one,4,ask::get()*100+ask::get())`, []],
    [exchange(firstGranted, "ask::get()"), exchanged("[ask]", "")],
    ...["f: int -> [ask] int,g", "f,g: int -> [ask] int"].map(params => [askState + `my h(${params},x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f 5))
our run a b=h((\\x -> x+a),(\\x -> x+b),ask::get()*100+ask::get())
(run 1 2, run 3 4)`, [["run", "int -> int -> int"]]]),
    ...["[ask]", "[_]"].map(mask => [callbackReply(": () -> " + mask + " int"),
        [["h", callbackType(mask)], ["g", "() -> int"]]]),
    [askState + `    our next_value: () -> int
my make c n=if c: (\\_ -> ask::next_value()+n) else: (\\_ -> n)
our h(f: () -> [ask] int, x:[ask] _)=catch x:
    ask::get(), k -> h(f, k (f ()))
    ask::next_value(), j -> h(f,j 2) + h(f,j 3)
our g c n=h(make c n,ask::get()+ask::get())
(g true 2,g false 3)`, [["h", callbackType("[ask]") + " where 'a: Add"], ["g", "bool -> int -> int"]]],
    [askState + `my inc x=x+1
my double x=x*2
our h(x:[ask] _, f) = catch x:
    ask::get(), k -> h(k (f 5), f)
my a=h (ask::get()+ask::get())
(a inc,a double)`, [["h", "'a [ask, 'r] -> (int -> ['e] int) -> ['e, 'r] 'a"]]],
    [askState + `my h(f,g,x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f 5))
our run a b=h((\\x -> x+a),(\\x -> x+b),ask::get()*100+ask::get())
(run 1 2, run 3 4)`, [["run", "int -> int -> int"]]],
    [askState + `my inc x=x+1
my double x=x*2
our h(f,g,w,x:[ask] _)=catch x:
    ask::get(), k -> h(g,w,f,k (f 5))
h(inc,double,(\\x -> x*3),ask::get()*10000+ask::get()*100+ask::get())`,
        [["h", "(int -> ['e] int) -> (int -> ['e1] int) -> (int -> ['e2] int) -> 'a [ask, 'r] -> ['e, 'r, 'e1, 'e2] 'a"]]],
    [askState + `my inc x=x+1
our h(f, n:int, x:[ask] _)=catch x:
    ask::get(), k -> h(f,n+1,k (f n)) + h(f,n+2,k (f (n+10)))
h(inc,1,ask::get()*100+ask::get())`,
        [["h", "(int -> ['e] int) -> int -> 'a [ask, 'r] -> ['e, 'r] 'a where 'a: Add"]]],
    // The delimiter around k starts before the reply is computed.
    ...[
        ["h (j 7)", "ask::get()", "g ()", "'a [ask, 'r] -> ['r] 'a", "() -> int"],
        ["h (j 7)", "ask::get()+ask::get()", "g ()", "'a [ask, 'r] -> ['r] 'a", "() -> int"],
        ["h (j 2) + h (j 3)", "ask::get()+ask::get()", "g ()", "'a [ask, 'r] -> ['r] 'a where 'a: Add", "() -> int"],
        ["j 7", "ask::get()+ask::get()", "catch g(): ask::get(), k -> k 100", "'a ['r[ask]] -> ['r, ask] 'a", "() -> [ask] int"],
        ["catch j 7: ask::get(), m -> m 12", "ask::get()+ask::get()", "g ()", "'a ['r[ask]] -> ['r, ask] 'a", "() -> [ask] int"],
    ].map(([arm, action, run, h, g]) => [askState + `    our next_value: () -> int
our h (x:[ask] _)=catch x:
    ask::get(), k -> h (k (ask::next_value()))
    ask::next_value(), j -> ${arm}
our g ()=h (${action})
${run}`, [["h", h], ["g", g]]]),
    [askState + `    our next_value: () -> int
our h(x:[ask] _,n:int)=catch x:
    ask::get(), k -> h(k (ask::next_value()+n), n+1)
    ask::next_value(), j -> h(j n,n+1)
    v -> v*10+n
our g ()=h(ask::get(),2)
g ()`, [["h", "('a & float) [ask, 'r] -> int -> ['r] ('a | int)"], ["g", "() -> int"]]],
    // Within the arm, open the returned function before deciding
    // whether to call it again, forward it or return a new function.
    ...[
        ["my n=f 7; \\x -> n+x", "_", "(\\x -> x*10)", "ask::get()"],
        ["\\x -> f x + 1", "_", "(\\x -> x*10)", "ask::get()"],
        ["\\x -> f x + f x", "_", "(\\x -> x*10)", "ask::get()"],
        ["my n=(f 7)+(f 5); \\x -> n+x", "_", "(\\x -> x*10)", "ask::get()"],
        ["my n=7 | f; \\x -> n+x", "_", "(\\x -> x*10)", "ask::get()+ask::get()"],
        ["if f 2 == 20: h(k 6) else: f", "_", "(\\x -> x*10)", "ask::get()"],
        ["if f 2 == 20: h(k 6) else: f", "j", "j 7", "ask::get()"],
    ].map(([body, resume, stop, request]) => [askState + `    our stop: () -> int
my h (a:[ask] _) = catch a:
    ask::get(), k -> {my f=h(k 4); ${body}}
    ask::stop(), ${resume} -> ${stop}
our run c = h(({my n=${request}; my m=if c: ask::stop() else: 1; \\x -> n + m + x}), 3)
(run false,run true)`, null]),
    // The recursive arm forwards the closure without unpacking it.
    // The other two exits each have their own tag and captures.
    [askState + `    our stop: () -> int
my h (a:[ask] _) = catch a:
    ask::get(), k -> h(k 4)
    ask::stop(), _ -> (\\x -> x * 10)
our run c = h(({my n=ask::get(); my m=if c: ask::stop() else: 1; \\x -> n + m + x}), 3)
(run false,run true)`, null],
    [askState + `my h(n:int,a:[ask] _) = catch a: ask::get(), k -> h(n+1,k n)
h(19,({my x=ask::get(); my y=ask::get(); \\v -> x+y+v}),3)`, null],
    [askState + `our state(x:[ask] _,n:int) = catch x:
    ask::get(), k -> state(k n,n+1)
    v -> v+n
our run () = state(ask::get()+ask::get(),2)
run ()`, [["state", "('a & float) [ask, 'r] -> int -> ['r] ('a | int)"], ["run", "() -> int"]]],
    ...[
        ["k n", "99", shallow, "() -> [ask] int"],
        ["h(k 1, n*10+1) + h(k 2, n*10+2) + n", "n", closed, "() -> int"],
        ["ask::get()", "99", "any [ask, 'r] -> int -> ['r, ask] int", "() -> [ask] int"],
        ["n", "99", closed, "() -> int"],
    ].map(([arm, value, ty, run]) => [askState + `our h(x: [ask] _, n: int) = catch x:
    ask::get(), k -> ${arm}
    v -> ${value}
our run () = h(ask::get()+ask::get(), 2)
catch run(): ask::get(), j -> j 22`, [["h", ty], ["run", run]]]),
    [askState + `my h(x: [ask] _, n: int) = catch x:
    ask::get(), k -> k n
    v -> 99
our delay (x: [ask] _) = h x
our relay (x: [ask] _) = delay x 20
catch relay(ask::get() + ask::get()): ask::get(), j -> j 22`,
        [["delay", shallow], ["relay", "'a ['r[ask]] -> ['r] ('a | int)"]]],
    [askState + `our h(n: int, x: [ask] _) = catch x:
    ask::get(), k -> h(n+1, k n)
    v -> (v,n)
our visit (x: [ask] _) = h(4,x)
visit (ask::get()+ask::get())`,
        [["h", "int -> 'a [ask, 'r] -> ['r] ('a, int)"], ["visit", "'a [ask, 'r] -> ['r] ('a, int)"]]],
];
// §4.7. Supplying a value leaves a waiting function polymorphic.
// Computing that same argument shares the weak slots across consumers.
const stored = [
    ...[["1", "'a [ask, 'r] -> ['r] 'a"], ["(0+1)", "'_a [ask, 'r] -> ['r] ('_a | int)"]]
        .map(([arg, ty]) => [askState + `my h(n:int, x:[ask] _) = catch x:
    ask::get(), k -> h(n, k n)
our saved = h ${arg}
our a ()=saved (ask::get())
a ()`, [["saved", ty], ["a", "() -> int"]]]),
    ...[["1", "('a & float) -> ('a | int)"], ["(0+1)", "('_a & float) -> ('_a | int)"]]
        .map(([arg, ty]) => [`our plus x y=x+y
our p=plus ${arg}
our a ()=p 2
a ()`, [["plus", "'a -> 'a -> 'a where 'a: Add"], ["p", ty], ["a", "() -> int"]]]),
    ...[["true", "'a -> 'a", "int", "bool"], ["(1==1)", "'_a -> ('_a | int | bool)", "int | bool", "int | bool"]]
        .map(([arg, ty, a, b]) => [`my choose x y = y
our p=choose ${arg}
our a ()=p 2
our b ()=p true
(a (), b ())`, [["p", ty], ["a", "() -> " + a], ["b", "() -> " + b]]]),
    ...[["1", "'a -> 'a"], ["(0+1)", "'_a -> ('_a | int)"]]
        .map(([arg, ty]) => [`mod m:
    my choose x y=y
    pub p=choose ${arg}
our a ()=m::p 2
a ()`, [["m::p", ty], ["a", "() -> int"]]]),
];
const callback = `act ask:
    our get: () -> int
my id x=x
my read ()=ask::get()
`;
const recordCallback = alias => `act a:
    our get: () -> int
act b:
    our get: () -> int
my ra ()=a::get()
my rb ()=b::get()
my id x=x
my p=id id
my q=${alias}
our f ()=(p {u:ra,}).u ()
our g ()=(q {u:rb,}).u ()
(catch f (): a::get(), k -> k 3, catch g (): b::get(), k -> k 4)`;
const structured = [
    ...[["read", "p"], ["id", "p read"], ["id", "(p {f:read,}).f"]].map(([arg, use]) =>
        [callback + `my p=id ${arg}
our use_it ()=${use} ()
catch use_it (): ask::get(), k -> k 2`, null]),
    // §4.7 keeps one weak instance at the two uses of the same p.
    [recordCallback("p"), [["f", "() -> [a, b] int"], ["g", "() -> [a, b] int"]]],
    [recordCallback("id id"), null],
    [callback + `my p=id id
my q=p
our f ()=p read ()
our g ()=q (\\x->true) ()
(catch f (): ask::get(), k -> k 3, g ())`,
        [["f", "() -> [ask] int | bool"], ["g", "() -> [ask] int | bool"]]],
];
const arithmetic = [
    `our twice x = x+x
our repeat x = twice (twice x)
repeat "a"`,
    `our twice x = x+x
our relay x = twice x
(relay 3,relay "ab",relay [1])`,
    `our sum x y = x.add y
our diff x y = x.sub y
our product x y = x.mul y
our ratio x y = x.div y
(sum "a" "b",diff 5 3,product 3 2,ratio 1 3)`,
    `our plus x y = x+y
our same x = x.add x
our square x = x*x
our ratio x y = x/y
our show x = x.add
(plus 1 3,same "abc",square 2,ratio 1 2,show 3 4)`,
];
const consoleHandlers = [
    [`our listen (a:[out] _) = catch a:
    out::write s,k -> s
    _ -> ""
our writer () = say 42
our main () = listen (writer ())
main ()`,
        [["listen", "any [out, 'r] -> ['r] str"], ["writer", "() -> [out] ()"], ["main", "() -> str"]]],
    [`our write ()=say 7
our relay (x:[out] _)=catch x: out::write s,k -> relay (k ())
our main () = relay {write ();say 8}
main ()`,
        [["write", "() -> [out] ()"], ["relay", "'a [out, 'r] -> ['r] 'a"], ["main", "() -> ()"]]],
    [`our log x=say x
our write s=out::write s
our line s=println s
our plain s=print s`, null],
    [`our log x=x.say
our show_it x=x.show
my listen (a:[out] _) = catch a:
    out::write s,k -> s
    _ -> ""
(listen (log true),show_it 7)`, null],
];
const listExchange = `act batch:
    our change: list int -> list int
our h (a:[batch] list int) = catch a: batch::change xs,k -> h (k (xs + [1])) + h (k (xs + [2]))
our work n={my xs=batch::change [n]; batch::change xs}
our use_it n=h (work n)
use_it 7`;
const exchangeTypes = [["h", "list int [batch, 'r] -> ['r] list int"],
    ["work", "int -> [batch] list int"], ["use_it", "int -> list int"]];
const guardMiss = armGuardSource.replace("k 7", "k 12");
const resumedSum = `act ask:
    our get: () -> int
our h (a:[ask] _)=catch a:
    ask::get(), k -> h (k 1) + h (k 3)
    x -> x * 2 + 1
h (ask::get()+ask::get())`;
const numericHandler = [["h", "('a & float) [ask, 'r] -> ['r] ('a | int)"]];
const probes = [[armGuardSource, armGuardTypes(true)], [guardMiss, armGuardTypes(true)],
    [resumedSum, numericHandler],
    [resumedSum.replace("x * 2 + 1", "2 * x * x + 1"), numericHandler],
    [armSource, armTypes(true)], [shotsSource, shotsTypes(true)], [guardSource, guardTypes(true)], [choiceSource, choiceTypes(true)], [familySource, familyTypes(true)], [localEchoSource, localEchoTypes(true)], [listExchange, exchangeTypes], ...consoleHandlers, ...iterations, ...saved, ...constructors, ...conditions, ...folds, ...control, ...indices, ...handlers, ...stored,
    ["our end x={my y=x}\nend 3", null], ["our end x={my y:int=x}\nend 3", null],
    ...structured, ...arithmetic.map(source => [source, null])];
function checkCurrent(source, values, expected, stdout = "") {
    const result = JSON.parse(playground.run(source));
    assert.equal(result.error, null, source);
    assert.deepEqual(result.roots, values, source);
    assert.deepEqual(result.types, expected, source);
    assert.equal(result.stdout, stdout, source);
    const run = args => execFileSync(cli, [...args, "-"], {encoding: "utf8", input: source, timeout: 5000});
    assert.equal(run(["run", "--print-roots"]), stdout + "run roots [" + values.join(", ") + "]\n", source);
    assert.equal(run(["check", "--types"]), expected.map(([k, v]) => k + ": " + v + "\n").join(""), source);
}
for (const [source, types, prefix = ""] of probes) {
    const baseline = old.run(source, "en");
    assert.equal(baseline.ok, true, source);
    const values = baseline.results.map(r => prefix + r.value);
    if (source === armGuardSource || source === guardMiss) {
        assert.deepEqual(baseline.types.map(({name, ty}) => [name, ty]), armGuardTypes(false));
        assert.deepEqual(values, [source === guardMiss ? "12" : "1"]);
    }
    if (source === armSource) {
        assert.deepEqual(baseline.types.map(({name, ty}) => [name, ty]), armTypes(false));
        assert.deepEqual(values, ["25"]);
    }
    if (source === shotsSource) {
        assert.deepEqual(baseline.types.map(({name, ty}) => [name, ty]), shotsTypes(false));
        assert.deepEqual(values, ["14"]);
    }
    if (source === choiceSource) {
        assert.deepEqual(baseline.types.map(({name, ty}) => [name, ty]), choiceTypes(false));
        assert.deepEqual(values, ["(7, 7)"]);
    }
    if (source === guardSource) {
        assert.deepEqual(baseline.types.map(({name, ty}) => [name, ty]), guardTypes(false));
        assert.deepEqual(values, ["1"]);
    }
    if (source === familySource) {
        assert.deepEqual(baseline.types.map(({name, ty}) => [name, ty]), familyTypes(false));
        assert.deepEqual(values, ["[7, 2]"]);
    }
    if (source === localEchoSource) {
        assert.deepEqual(baseline.types.map(({name, ty}) => [name, ty]), localEchoTypes(false));
        assert.deepEqual(values, ["[7, 7, 7, 7]"]);
    }
    // The console cases capture every write before it reaches the host.
    if (consoleHandlers.some(([s]) => s === source)) assert.equal(baseline.stdout, "", source);
    // For unanchored arithmetic the two versions agree on the complete
    // schemes, including the name and result of the associated type.
    checkCurrent(source, values, types ?? baseline.types.map(({name, ty}) => [name, ty]));
}
// Y2 also publishes the struct constructor. Compare every function
// scheme and both input heads across the CLI and the two playgrounds.
const pickSource = `role Pick 'container 'key:
    type value
    our container.pick: 'key -> value
struct pair 'left 'right { left: 'left, right: 'right } with:
    impl Pick int:
        type value = 'left
        our p.pick _ = p.left
    impl Pick bool:
        type value = 'right
        our p.pick _ = p.right
our at x k=x.pick k
our left x=at (pair {left:x,right:false}) 0
our right x=at (pair {left:x,right:false}) true
our nested x=at (at (pair {left:pair {left:0,right:x},right:false}) 0) true
(left 42, right 5, nested "text")`;
const originalPick = old.run(pickSource, "en");
assert.equal(originalPick.ok, true);
const [constructorType, ...picked] = originalPick.types.map(({name, ty}) => [name, ty]);
assert.equal(constructorType[0], "pair");
assert.deepEqual(originalPick.results.map(r => r.value), ['(42, false, "text")']);
checkCurrent(pickSource, ['(42, false, "text")'], picked);
console.log("Attached Pick: four function schemes and the nested projection agree");
const computedSource = `role Pick 'c 'k:
    type answer
    our c.pick: 'k -> answer
struct duo 'a {left:'a, right:'a}
impl Pick (duo 'b) bool:
    type answer = 'b
    our p.pick flag = if flag: p.left else: p.right
our at x k = x.pick k
our read x k = at (duo {left:x,right:x}) k
our use_it x = read x true
(use_it 4, read "text" false)`;
const computed = old.run(computedSource, "en");
assert.equal(computed.ok, true);
assert.equal(computed.types[0].name, "duo");
assert.deepEqual(computed.results.map(r => r.value), ['(4, "text")']);
checkCurrent(computedSource, ['(4, "text")'], computed.types.slice(1).map(({name, ty}) => [name, ty]));
console.log("Standalone Pick: the computed method and three function schemes agree");
// §6.2–3. Self calls, mutually recursive members, overloads and
// rebuilding the receiver must agree with the original implementation.
for (const source of [
  `role Step 'c 'k:
    type value
    our c.walk: 'k -> value
struct counter {n:int} with:
    impl Step int:
        type value=int
        our p.walk i=if i == 0: p.n else: p.walk (i - 1)
our go c i=c.walk i
go (counter {n:7}) 3`,
  `role Step 'c 'k:
    type value
    our c.walk: 'k -> value
    our c.step: 'k -> value
struct counter {n:int} with:
    impl Step int:
        type value=int
        our p.walk i=if i == 0: p.n else: p.step (i - 1)
        our p.step i=if i == 0: p.n + 1 else: p.walk (i - 1)
our go c i=c.walk i
go (counter {n:7}) 13`,
  `role Step 'c 'k:
    type value
    our c.walk: 'k -> value
struct counter {n:int} with:
    impl Step int:
        type value=int
        our p.walk i=if i == 0: p.n else: p.walk true
    impl Step bool:
        type value=int
        our p.walk b=if b: p.walk 0 + 1 else: 0
our go c i=c.walk i
(go (counter {n:7}) 1,go (counter {n:4}) false)`,
  `role Step 'c 'k:
    type value
    our c.walk: 'k -> value
struct counter {n:int,m:int} with:
    impl Step int:
        type value=int
        our p.walk i=if i == 0: p.n else: (counter {n:p.m,m:p.n}).walk (i - 1)
our go c i=c.walk i
go (counter {n:7,m:3}) 5`,
  `role Step 'c 'k:
    type value
    our c.walk: 'k -> value
struct counter {n:int} with:
    impl Step int:
        type value=int
        our p.walk i=if i == 0: p.n else: (counter {n:p.n + i}).walk (i - 1)
our go c i=c.walk i
go (counter {n:7}) 3`,
]) {
  const previous = old.run(source, "en");
  assert.equal(previous.ok, true);
  assert.equal(previous.types[0].name, "counter");
  checkCurrent(source, previous.results.map(r => r.value),
    previous.types.slice(1).map(({name, ty}) => [name, ty]));
}
console.log("Recursive Step: five programs agree on exported schemes and results");
// §6.3. A constant method still needs evidence for its entire input.
const nestedPrerequisite = `role Pick 'c 'k:
    type value
    our c.pick: 'k -> value
struct inner {x:int} with:
    impl Pick int:
        type value=int
        our p.pick i=p.x+i
struct wrapper 'a {x:'a}
impl Pick (wrapper 'a) int:
    where 'a: Pick int
    type value=int
    our p.pick i=42
our at c i=c.pick i
at (wrapper {x:wrapper {x:inner {x:7}}}) 1`;
for (const source of [nestedPrerequisite,
    nestedPrerequisite.replace("'a: Pick int", "Pick 'a int")]) {
  const oldPick = old.run(source, "en");
  assert.equal(oldPick.ok, true);
  assert.deepEqual(oldPick.types.slice(0, 2).map(t => t.name), ["inner", "wrapper"]);
  checkCurrent(source, oldPick.results.map(r => r.value),
    oldPick.types.slice(2).map(({name, ty}) => [name, ty]));
}
// §7.3. A protected input can be unused, delayed or evaluated strictly.
checkCurrent(`act ask:
    our get: () -> int
our compose f g x = f (g x)
my source x = ask::get()
my drop (a: [ask] _) = 1
my later (a: [ask] _) y = a
my strict x = 2
my outer (a: [ask] _) = catch a: ask::get(), k -> 20
our ignored x = compose drop source x
our deferred x = compose later source x
our eager x = compose strict source x
ignored 1
outer (deferred 1 2)
outer (eager 1)`, ["1", "20", "20"], [
    ["compose", "('a ['e] -> ['d] 'b) -> ('c -> ['e] 'a) -> 'c -> ['d, 'e?] 'b"],
    ["ignored", "any -> int"],
    ["deferred", "any -> any -> [ask] int"],
    ["eager", "any -> [ask] int"],
]);

// Associated rows can be forwarded through multiple child dictionaries.
checkCurrent(`act ask:
    our get: () -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct inner {x:int} with:
    impl Pick int:
        type value=int
        type effects=[ask]
        our p.pick i=ask::get() + p.x + i
struct wrapper 'a {x:'a}
impl Pick (wrapper 'a) int where 'a: Pick(int,value='v,effects='e):
    type value='v
    type effects='e
    our p.pick i=p.x.pick i
our at c i=c.pick i
our wrap x=at (wrapper {x:x}) 1
our run n=wrap (wrapper {x:wrapper {x:inner {x:n}}})
catch run 7: ask::get(), k -> k 4 + k 5`, ["25"], [
  ["at", "'a -> 'b -> ['e] 'c where 'a: Pick('b, value = 'c, effects = 'e)"],
  ["wrap", "'a -> ['e] 'b where Pick(wrapper 'a, int, value = 'b, effects = 'e)"],
  ["run", "int -> [ask] int"],
]);
console.log("Nested dictionaries: two Y2 agreements and a 0.2.0-preview associated row with both resumptions");
const siblings = `act a:
    our get: () -> int
act b:
    our get: () -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct left {v:int} with:
    impl Pick int:
        type value=int
        type effects=[a]
        our x.pick k=x.v + a::get()
struct right {v:int} with:
    impl Pick int:
        type value=int
        type effects=[b]
        our x.pick k=x.v + b::get()
struct duo 'a 'b {one:'a,two:'b}
impl Pick (duo 'p 'q) int where Pick('p,int,value='v,effects='e), 'q: Pick(int,value='v,effects='f):
    type value='v
    type effects='f
    our x.pick k=x.two.pick k
our read n=(duo {one:left {v:0},two:right {v:n}}).pick 1
catch read 7: b::get(), k -> k 9`;
checkCurrent(siblings, ["16"], [["read", "int -> [b] int"]]);
const common = siblings.replaceAll("='f", "='e");
assert.equal(JSON.parse(playground.run(common)).error?.message, "InconsistentTypes");
const same = common.replace("effects=[a]", "effects=[b]").replace("a::get()", "b::get()")
    .replace("k 9", "k 4 + k 5");
checkCurrent(same, ["23"], [["read", "int -> [b] int"]]);
checkCurrent(same.replace("effects='e):", "effects='e), 'q: Pick(int,effects='[b]):"),
    ["23"], [["read", "int -> [b] int"]]);
// Each premise input comes from a different parameter. Carry the row
// through two uses, keeping the method's sends separate from its argument.
const keyedSource = `act a:
    our get: () -> int
act b:
    our get: () -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct cell {v:int} with:
    impl Pick int:
        type value=int
        type effects=[a]
        our x.pick i=x.v + a::get() + i
    impl Pick bool:
        type value=int
        type effects=[b]
        our x.pick i=x.v + b::get()
struct keyed 'c 'k {key:'k,inner:'c}
impl Pick (keyed 'p 'q) int where 'p: Pick('q,value='v,effects='e):
    type value='v
    type effects='e
    our x.pick i=x.inner.pick x.key
our at x k=(keyed {key:k,inner:x}).pick 1
our read n=at (cell {v:n}) 3
our other n=at (cell {v:n}) true
my compose f g x = f (g x)
my permitted f (g: _ -> [a] _) x = f (g x)
my drop (x: [_] _) = 1
my own (x: [_] _) = a::get()
my inner (x: [a] _) = catch x: a::get(), k -> 11
my outer (x: [_] _) = catch x:
    a::get(), k -> 13
    b::get(), k -> 17
our ignored n=compose drop read n
our produced n=compose own read n
our protected n=compose inner read n
our caught n=permitted inner read n
our otherRow n=permitted inner other n
outer (ignored 7)
outer (produced 7)
outer (protected 7)
outer (caught 7)
outer (otherRow 7)`;
checkCurrent(keyedSource, ["1", "13", "13", "11", "17"], [
  ["at", "'a -> 'b -> ['e] 'c where Pick(keyed('a, 'b), int, value = 'c, effects = 'e)"],
  ["read", "int -> [a] int"],
  ["other", "int -> [b] int"],
  ["ignored", "int -> int"],
  ["produced", "int -> [a] int"],
  ["protected", "int -> [a] int"],
  ["caught", "int -> int"],
  ["otherRow", "int -> [b] int"],
]);
assert.equal(JSON.parse(playground.run(
  keyedSource.replace("x.inner.pick x.key", "x.inner.pick(i)"))).error?.message,
  "InconsistentTypes");
// Both the normal return and each reinstallation return a receiver.
// Initially the inner value and key share the same source register.
const recursiveReceiver = keyedSource.split("our at x k=")[0] + `my h (a:[b] _) = catch a:
    b::get(), k -> {my p=h (k 3); keyed {key:p.key+1, inner:p.inner}}
    x -> keyed {key:x,inner:cell {v:x}}
our read ()=(h (b::get()+b::get())).pick 1
catch read (): a::get(), k -> k 4 + k 5`;
checkCurrent(recursiveReceiver, ["37"], [["read", "() -> [a] int"]]);
// A mixed numeric join keeps its static key at the dictionary boundary.
const numericKey = `act a:
    our get: () -> int
act b:
    our get: () -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct cell {v:int} with:
    impl Pick int:
        type value=int
        type effects=[a]
        our x.pick i=x.v + a::get() + i
    impl Pick float:
        type value=float
        type effects=[b]
        our x.pick i=x.v + b::get() + i
struct keyed 'c 'k {key:'k,inner:'c}
impl Pick (keyed 'p 'q) int where 'p: Pick('q,value='v,effects='e):
    type value='v
    type effects='e
    our x.pick i=x.inner.pick x.key
our read b=(keyed {key:(if b: 3 else: 4.0),inner:cell {v:7}}).pick 1
(catch read true: b::get(), k -> k 4 + k 5)
(catch read false: b::get(), k -> k 4 + k 5)`;
checkCurrent(numericKey, ["29.0", "31.0"], [["read", "bool -> [b] float"]]);
const returnedKey = numericKey.split("our read b=")[0] + `my value flag=catch (if flag: b::get() else: 6):
    b::get(), k -> keyed {key:3,inner:cell {v:7}}
    x -> keyed {key:1.5,inner:cell {v:2}}
our read flag=(value flag).pick 1
(catch read true: b::get(), k -> k 4 + k 5)
(catch read false: b::get(), k -> k 4 + k 5)`;
checkCurrent(returnedKey, ["29.0", "16.0"], [["read", "bool -> [b] float"]]);
// §6.1 explicitly records a dictionary's result row in 0.2.0-preview.
const associatedSource = `act ask:
    our get: () -> bool
role Pick 'container 'key:
    type value
    type effects
    our container.pick: 'key -> [effects] value
struct duo 'a {left:'a, right:'a} with:
    impl Pick bool:
        type value = 'a
        type effects = '[ask]
        our p.pick i = if ask::get(): p.left else: p.right
    impl Pick int:
        type value = 'a
        type effects = []
        our p.pick i = p.right
our at x k = x.pick k
my pair () = duo {left:4, right:5}
our pure () = at (pair()) 1
our work () = at (pair()) false
our run (a:[ask] int) = catch a: ask::get(), k -> k true + k false
(pure(), run (work()))`;
const associatedTypes = [
    ["at", "'a -> 'b -> ['e] 'c where 'a: Pick('b, value = 'c, effects = 'e)"],
    ["pure", "() -> int"],
    ["work", "() -> [ask] int"],
    ["run", "int ['r[ask]] -> ['r] int"],
];
checkCurrent(associatedSource, ["(5, 9)"], associatedTypes);
checkCurrent(associatedSource.replace("'[ask]", "[ask]").replace("= []", "= '[]"), ["(5, 9)"], associatedTypes);
const denied = associatedSource.replace("'key ->", "'key [effects] ->");
assert.equal(JSON.parse(playground.run(denied)).error?.message, "InvalidHandler");
console.log("0.2.0-preview: both associated row spellings agree and capture permissions stay independent");
// The light Y2 build traps on h (k 1 + 2). Exercise delayed work
// separately and distinguish the two orders of the mixed shots.
checkCurrent(resumedSum.replace("h (k 1) + h (k 3)", "h (k 1 + 2)").replace("x * 2 + 1", "x * 10"),
    ["60"], numericHandler);
checkCurrent(resumedSum.replace("h (k 1) + h (k 3)", "h (k 1 + 2) + h (k 3 * 4)").replace("x * 2 + 1", "{say x;x}"),
    ["144"], [["h", "('a & float) [ask, 'r] -> ['r, out] ('a | int) where ('a | int): Display"]],
    "6\n24\n18\n96\n");
// The light Y2 build traps on an empty choice in a case guard.
checkCurrent("our f x=case x: b if any [] -> 1, _ -> 2\nf true", ["2"], [["f", "any -> int"]]);
checkCurrent("our f x=catch x:\n    _ if all [] -> 1\n    _ -> 2\nf true", ["1"], [["f", "any -> int"]]);
// The legacy light Wasm traps on this guard. Keep the 0.2.0-preview result
// checked here without relying on a specific error in the old build.
checkCurrent(`act channel 'a:
    our ask: () -> 'a
my outer(a:[channel _] _) = catch a: channel::ask(),k -> outer(k 7)
act choice:
    our pick: () -> bool
my handle(a:[choice] _)=catch a:
    choice::pick(),k if k false == 0 -> 8
our work ()=handle({my b=choice::pick();my n:int=channel::ask();n})
my more(x:[choice] _)=catch x: choice::pick(),k -> more(k true)
outer(more(work()))`, ["7"], [["work", "() -> [channel('a & int), choice] int"]]);
// §5.3. The first ask is caught by the inner handler. Its bare
// resumption sends the next ask to the outer one. Y2 bypasses inner.
const nestedShots = shotsSource.replace("my outer", "my inner(a:[channel _] _) = catch a: channel::ask(),k -> k 1\nmy outer")
    .replace("outer(work())", "our run ()=outer(inner(work()))\nrun ()");
const legacyShots = old.run(nestedShots, "en");
assert.equal(legacyShots.ok, true);
assert.deepEqual(legacyShots.results.map(r => r.value), ["14"]);
assert.deepEqual(legacyShots.types.map(({name, ty}) => [name, ty]), [...shotsTypes(false), ["run", "() -> int"]]);
checkCurrent(nestedShots, ["8"], [...shotsTypes(true), ["run", "() -> int"]]);
const echoExample = readFileSync(resolve(root, "examples/playground/local-echo.yu"), "utf8")
    .replace(/^my (branch|work)/gm, "our $1");
const oldEcho = old.run(echoExample, "en");
assert.equal(oldEcho.ok, true);
assert.equal(oldEcho.stdout, "Out 1: ok\nOut 2: ok\nOut 3: ok\nOut 4: ok\nOut 5: [42, 42, 42, 42]\n");
checkCurrent(echoExample, ["()"], [["branch", "'a [relay, 'r] -> ['r] 'a where 'a: Add"],
    ["work", "int -> [out, relay] list int"]], "ok\nok\nok\nok\n[42, 42, 42, 42]\n");
// §5.1. Even an unused handler must answer at the caller's type.
const wrongEcho = `act relay:
    our echo: 'x -> 'x
our h(a:[relay] _) = catch a: relay::echo x,k -> h(k 1)`;
assert.equal(old.run(wrongEcho, "en").ok, true);
assert.equal(JSON.parse(playground.run(wrongEcho)).error?.message, "InconsistentTypes");
// §7.3. The residual and the ordinary path co-occur. The chosen
// function controls evaluation even when the selector is written last.
const selectedEcho = `act a:
    our echo: 'x -> 'x
my ha (z:[a] _) = catch z: a::echo x,k -> ha(k x)
my id x=x
our h {on=true} = if on: ha else: id
our run c v = h(a::echo v,on=c)
my outside(a:[a] _) = catch a: a::echo x,k -> 10
(outside (run true 7),outside (run false 7),outside (run true "ok"),outside (run false "ok"))`;
for (const call of ["a::echo v,on=c", "on=c,a::echo v"]) {
    checkCurrent(selectedEcho.replace("a::echo v,on=c", call), ['(7, 10, "ok", 10)'],
        [["h", "{on?: bool} -> 'a ['e[a, 'e]] -> ['e] 'a"], ["run", "bool -> 'a -> [a] 'a"]]);
}
// §5.3. Two polymorphic response types. The lightweight Y2 build
// dispatches the single request to outer and traps with two requests
// in an arm. Exercise those arms only on the current Wasm and CLI.
const askChoice = `act channel 'a:
    our ask: () -> 'a
my inner n (a:[channel _] _) = catch a: channel::ask(),k -> k n
my outer x (a:[channel _] _) = catch a: channel::ask(),k -> outer x (k x)
our work b=if b: channel::ask()
else: channel::ask()
our run n x b=outer x (inner n (work b))
(run 1 7 true,run 1 7 false)`;
const oldChoice = old.run(askChoice, "en");
assert.equal(oldChoice.ok, true);
assert.deepEqual(oldChoice.results.map(r => r.value), ["(7, 7)"]);
assert.deepEqual(oldChoice.types.map(({name, ty}) => [name, ty]),
    [["work", "bool -> [channel 'a] 'a"], ["run", "any -> 'a -> bool -> 'a"]]);
checkCurrent(askChoice, ["(1, 1)"], [["work", "bool -> [channel 'a] 'a"], ["run", "'a -> any -> bool -> 'a"]]);
const twiceAsk = "\n    channel::ask()\n    channel::ask()";
for (const [arm, roots, answer] of [["if b", "(7, 1)", "'b"], ["else", "(1, 7)", "'a"]]) {
    const src = askChoice.replace(arm + ": channel::ask()", arm + ":" + twiceAsk);
    checkCurrent(src, [roots], [["work", "bool -> [channel('a | 'b)] " + answer], ["run", "'a -> 'b -> bool -> ('a | 'b)"]]);
}
// §5.3. The first iteration must go to inner. Only outer is
// reinstalled. The lightweight Y2 build prints the second reply first.
const repeatedAsk = `act channel 'a:
    our ask: () -> 'a
my inner(a:[channel _] _) = catch a: channel::ask(),k -> k 1
my outer(a:[channel _] _) = catch a: channel::ask(),k -> outer(k 7)
our work b =
    for x in b: say (channel::ask())
    ()
outer(inner(work [1,2,3]))`;
const oldAsk = old.run(repeatedAsk, "en");
assert.equal(oldAsk.ok, true);
assert.equal(oldAsk.stdout, "Out 1: 7\nOut 2: 1\nOut 3: 7\n");
assert.deepEqual(oldAsk.types.map(({name, ty}) => [name, ty]),
    [["work", "'a -> [channel 'b, out] () where 'b: Display, 'a: Fold(item = 'c)"]]);
checkCurrent(repeatedAsk, ["()"],
    [["work", "'a -> [channel 'b, out] () where 'a: Fold(item = 'c), 'b: Display"]], "1\n7\n7\n");
// The lightweight Y2 build sends both requests to the outer handler.
// §5.3 gives the first one to branch and only the resumed ones to outer.
const listBranch = readFileSync(resolve(root, "examples/playground/list-ports.yu"), "utf8").replaceAll("my ", "our ");
const oldBranch = old.run(listBranch, "en");
assert.equal(oldBranch.ok, true);
assert.equal(oldBranch.stdout, "Out 1: [7, 9, 9]\n");
checkCurrent(listBranch, ["()"], [["branch", "list int ['r[batch]] -> ['r] list int"],
    ["outer", exchangeTypes[0][1]], exchangeTypes[1]], "[7, 1, 9, 7, 2, 9]\n");
// §3.2. The lightweight Y2 build loses the receiver row on a direct
// index. Use its let-bound form for the value comparison. Running the
// direct form with the outer resumption can trap that Wasm instance.
const indexedSearch = `act nd:
    our branch: () -> bool
    our reject: () -> never
our collect(x: [nd] _) = catch x:
    nd::branch(), k -> collect(k true) + collect(k false)
    nd::reject(), _ -> []
    v -> [v]
our first (x:[nd] _)=(collect x)[0]
act later:
    our observe: () -> int
our read ()=first (if nd::branch(): 42 else: later::observe())`;
const indexedTypes = [["collect", "'a [nd, 'r] -> ['r] list 'a"],
    ["first", "'a [nd, 'r] -> ['r] 'a"], ["read", "() -> [later] int"]];
const beforeIndex = old.run(indexedSearch, "en");
assert.equal(beforeIndex.ok, true);
assert.equal(beforeIndex.types.find(t => t.name === "read").ty, "() -> int");
checkCurrent(indexedSearch, [], indexedTypes);
for (const [arm, expected] of [["99", "99"], ["outer(k 99)", "42"], ["outer(k 99)+outer(k 100)", "84"]]) {
    const direct = indexedSearch + `\nmy outer(x:[later] _)=catch x: later::observe(),k -> ${arm}\nouter (read())`;
    const bound = direct.replace("(collect x)[0]", "{my ys=collect x; ys[0]}");
    const baseline = old.run(bound, "en");
    assert.equal(baseline.ok, true);
    assert.equal(baseline.types.find(t => t.name === "read").ty, "() -> [later] int");
    assert.deepEqual(baseline.results.map(r => r.value), [expected]);
    checkCurrent(bound, [expected], indexedTypes);
    checkCurrent(direct, [expected], indexedTypes);
}
// §§5.5 and 7.3. Both versions join the residuals. Only the selected
// handler's grant matters at runtime, even when the arms are swapped.
const choices = `act a:
    our get: () -> int
act b:
    our get: () -> int
my ha(x:[a] _) = catch x: a::get(), k -> ha(k 4)
my hb(x:[b] _) = catch x: b::get(), k -> hb(k 5)
`;
const constant = choices + "our use_it ()=(if true: ha else: hb) (if true: a::get() else: b::get())";
const constantType = [["use_it", "() -> [a, b] int"]];
const constantOld = old.run(constant, "en");
assert.equal(constantOld.ok, true);
assert.deepEqual(constantOld.types.map(({name, ty}) => [name, ty]), constantType);
checkCurrent(constant, [], constantType);
for (const [choice, oldValue, value] of [
    ["if c: ha else: hb", "(4, 20, 10, 20)", "(4, 20, 10, 5)"],
    ["if c: hb else: ha", "(10, 20, 4, 20)", "(10, 5, 4, 20)"],
]) {
    const source = choices + `our h c = ${choice}
our use_it c d = h c (if d: a::get() else: b::get())
my catch_a(x:[a] _)=catch x: a::get(), k -> k 10
my catch_b(x:[b] _)=catch x: b::get(), k -> k 20
my run c d=catch_b (catch_a (use_it c d))
(run true true,run true false,run false true,run false false)`;
    const use = ["use_it", "bool -> bool -> [a, b] int"];
    const baseline = old.run(source, "en");
    assert.equal(baseline.ok, true, source);
    assert.deepEqual(baseline.types.map(({name, ty}) => [name, ty]), [["h", "bool -> 'a ['b] -> ['b] 'a"], use]);
    assert.deepEqual(baseline.results.map(r => r.value), [oldValue]);
    checkCurrent(source, [value], [["h", "bool -> 'a [_[a, 'e][b, 'e]] -> ['e] 'a"], use]);
}
// A strict alternative keeps the entire row. Only the chosen target
// evaluates the computation, in a single C call or by juxtaposition.
for (const call of ["h(c, a::get())", "h c (a::get())"]) {
    const source = choices + `my id x=x
our h c=if c: ha else: id
our g c=${call}
my outside(x:[a] _)=catch x: a::get(),k -> k 10
(outside (g true),outside(g false))`;
    const use = ["g", "bool -> [a] int"];
    const baseline = old.run(source, "en");
    assert.equal(baseline.ok, true, source);
    assert.deepEqual(baseline.types.map(({name, ty}) => [name, ty]), [["h", "bool -> 'a -> 'a"], use]);
    assert.deepEqual(baseline.results.map(r => r.value), ["(10, 10)"]);
    checkCurrent(source, ["(4, 10)"], [["h", "bool -> 'a ['e[a, 'e]] -> ['e] 'a"], use]);
}
// Use the explicit record accepted by both front ends. Both paths
// contribute to the displayed row even for a literal selector.
for (const [choice, results] of [
    ["if on: ha else: id", ["4", "10"]],
    ["if on: id else: ha", ["10", "4"]],
]) {
    for (const [i, on] of [true, false].entries()) {
        const source = choices + `my id x=x
our h {on=true}=${choice}
our g ()=h({on:${on},}, a::get())
my outside(x:[a] _)=catch x: a::get(),k -> k 10
outside (g ())`;
        const use = ["g", "() -> [a] int"];
        const baseline = old.run(source, "en");
        assert.equal(baseline.ok, true, source);
        assert.deepEqual(baseline.types.map(({name, ty}) => [name, ty]), [
            ["h", "{on?: bool} -> 'a -> 'a"], use,
        ]);
        assert.deepEqual(baseline.results.map(r => r.value), ["10"]);
        checkCurrent(source, [results[i]], [["h", "{on?: bool} -> 'a ['e[a, 'e]] -> ['e] 'a"], use]);
    }
}
const stages = `my h x={say 1; \\y -> y}
h(1,({say 2;3}))`;
const stageOrder = old.run(stages, "en");
assert.equal(stageOrder.ok, true);
assert.equal(stageOrder.stdout, "Out 1: 1\nOut 2: 2\n");
assert.deepEqual(stageOrder.results.map(r => r.value), ["3"]);
checkCurrent(stages, ["3"], [], "1\n2\n");
// §5.4. The older implementation lets a stored handler capture
// both callbacks. Only the explicitly granted one is visible in 0.2.0-preview.
const hygiene = askState + `my h(n:int,x:[ask] _) = catch x: ask::get(), k -> h(n,k n)
our saved = h 1
our pass (f:_ -> [ask] _) = saved (f ())
our guard f = saved (f ())
our get ()=ask::get()
our a ()=pass get
our b ()=guard get
(a (),catch b (): ask::get(), k -> 42)`;
assert.deepEqual(old.run(hygiene, "en").results.map(r => r.value), ["(1, 1)"]);
// The reinstated handler can catch the reply only with a grant.
// A grant at h cannot undo a denial at relay.
for (const [source, mask] of [[callbackReply(""), ""], [callbackReply(": () -> [ask] int", true), "[ask]"]]) {
    const baseline = old.run(source, "en");
    assert.equal(baseline.ok, true, source);
    assert.deepEqual(baseline.results.map(r => r.value), ["7"]);
    checkCurrent(source, ["42"], [["h", callbackType(mask)], ["g", "() -> [ask] int"]]);
}
// A swap crosses both contracts. The original implementation loses
// the denial, and even reports the closed call as pure.
for (const [params, types] of [[firstGranted, exchanged("[ask]", "")], [secondGranted, exchanged("", "[ask]")]]) {
    const source = exchange(params, "ask::get()*10000+ask::get()*100+ask::get()");
    const baseline = old.run(source, "en");
    assert.equal(baseline.ok, true, source);
    assert.deepEqual(baseline.results.map(r => r.value), ["80908"]);
    assert.equal(baseline.types.find(t => t.name === "run").ty, "() -> int");
    checkCurrent(source, ["42"], types);
    const resumed = source.replace("catch run(): ask::more(),j -> 42",
        "my outer (x:[ask] _)=catch x: ask::more(),j -> outer (j 42)\nouter (run ())");
    checkCurrent(resumed, [params === firstGranted ? "84443" : "434443"], types);
}
// A new lambda is also an argument at the reinstallation boundary.
const fresh = askState + `    our more: () -> int
my one ()=1
our h(f,n:int,x:[ask] _)=catch x:
    ask::get(), k -> h((\\_ -> f () + ask::more()),n+1,k (f ()))
    ask::more(), m -> h(f,n,m 2)
our run n=h(one,n,ask::get()*100+ask::get())
catch run 4: ask::more(), k -> 70`;
const oldFresh = old.run(fresh, "en");
assert.equal(oldFresh.ok, true, fresh);
assert.deepEqual(oldFresh.results.map(r => r.value), ["103"]);
assert.equal(oldFresh.types.find(t => t.name === "run").ty, "int -> int");
const freshTypes = [["h", "(() -> ['e] int) -> int -> 'a [ask, 'r] -> ['e, 'r, ask] 'a"],
    ["run", "int -> [ask] int"]];
checkCurrent(fresh, ["70"], freshTypes);
checkCurrent(fresh.replace("catch run 4: ask::more(), k -> 70",
    "my out (x:[ask] _)=catch x: ask::more(), k -> out(k 7)\nout (run 4)"), ["108"], freshTypes);
checkCurrent(fresh.replace("h(f,n:int", "h(f: () -> [ask] int,n:int"), ["103"],
    [["h", "(() -> ['e[ask]] int) -> int -> 'a [ask, 'r] -> ['e, 'r] 'a"], ["run", "int -> int"]]);
const protectedCall = JSON.parse(playground.run(hygiene));
assert.equal(protectedCall.error, null);
assert.deepEqual(protectedCall.roots, ["(1, 42)"]);
assert.deepEqual(protectedCall.types.slice(-2), [["a", "() -> int"], ["b", "() -> [ask] int"]]);
assert.equal(execFileSync(cli, ["run", "--print-roots", "-"],
    {encoding: "utf8", input: hygiene, timeout: 5000}), "run roots [(1, 42)]\n");
// §3.6 explicitly changed the no-else result on 2026-11-04.
for (const flag of [true, false]) {
    const source = "our test b = if b: 7\ntest " + flag;
    const baseline = old.run(source, "en");
    assert.equal(baseline.ok, true);
    assert.deepEqual(baseline.results.map(r => r.value), ["()"]);
    const result = JSON.parse(playground.run(source));
    const value = flag ? "opt::just 7" : "opt::nil";
    assert.deepEqual(result.roots, [value]);
    assert.deepEqual(result.types, [["test", "bool -> opt int"]]);
    assert.equal(execFileSync(cli, ["run", "--print-roots", "-"],
        {encoding: "utf8", input: source, timeout: 5000}), "run roots [" + value + "]\n");
}
playground.free();
console.log("Iteration, enums, conditions, folds, arithmetic and handlers:", probes.length, "matching values and checked schemes, 2 intentional §3.6 changes and 6 §5.4 hygiene differences");
console.log("Handler choice: matching [a, b] rows, both arm orders checked for the §5.5 runtime difference");
console.log("Mixed choice: matching [a] rows and positional order, §5.5 runtime difference in both call styles");
console.log("Collector index: 3 Y2 let-bound results match both 0.2.0-preview forms, checked §3.2 receiver row difference");
console.log("List operations: two reinstalls agree, checked §5.3 nested handler difference");

// These standalone scripts need no file imports. Require a checked
// outcome for every original, including the open-ended search.
const roots = new Map([
    ["01", "25"], ["02", "(11, 21)"], ["03", "5"], ["04", "5"],
    ["05", "[5, 6, 7, 6, 7, 8, 7, 8, 9]"],
    ["06", "opt::just (3, 4, 5)"],
    ["07", "1"], ["08", "42"], ["09", "6, 2, 12, 12"],
    ["10", '(9, "3\\n6\\n")'],
    ["11", "(10, false)"], ["12", ""], ["13", "(), ()"],
]);
const scripts = git("ls-tree", "--name-only", tag + ":examples").split("\n")
    .filter(name => /^\d\d_.*\.yu$/.test(name));
assert.equal(scripts.length, 13);
assert.deepEqual(scripts.map(name => name.slice(0, 2)), [...roots.keys()]);
for (const file of scripts) {
    const number = file.slice(0, 2);
    const source = original("examples/" + file);
    if (number === "06" || number === "10") {
        assert.equal(source, readFileSync(resolve(root, "examples", file), "utf8"));
        const baseline = old.run(source, "en");
        assert.equal(baseline.ok, true, file);
        assert.equal(baseline.stdout, "", file);
        const prefix = number === "06" ? "opt::" : "";
        assert.deepEqual(baseline.results.map(r => prefix + r.value), [roots.get(number)], file);
    }
    const result = spawnSync(cli, ["run", "--print-roots", "-"], {
        encoding: "utf8", input: source, timeout: 5000,
    });
    if (result.error) throw result.error;
    assert.equal(result.signal, null, file);
    assert.equal(result.status, 0, file + " " + result.stderr);
    const stdout = number === "13" ? "Hello, World\n3\n" : "";
    assert.equal(result.stdout, stdout + "run roots [" + roots.get(number) + "]\n", file);
}
console.log("CLI: checked outputs of all", scripts.length, "numbered scripts");
