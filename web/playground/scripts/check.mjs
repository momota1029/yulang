// Run the release binary in a real WebAssembly engine without a web server.
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { initSync, Playground } from "../src/wasm/yu_playground.js";

function read(path) {
    return readFileSync(new URL(path, import.meta.url));
}
initSync({ module: read("../src/wasm/yu_playground_bg.wasm") });
const playground = new Playground();
const run = (source) => JSON.parse(playground.run(source));

const examples = readdirSync(new URL("../examples/", import.meta.url)).filter(name => name.endsWith(".yu"));
for (const name of examples) {
    const result = run(read(`../examples/${name}`).toString("utf8"));
    assert.equal(result.error, null, name);
    for (const [binding, type] of result.types) {
        assert.ok(type && !type.includes("…"), `${name} (${binding})`);
    }
}
console.log(`Ran ${examples.length} playground examples in Wasm.`);

const finiteSource = "our dormant() = 1e308\n7";
const floatStart = finiteSource.indexOf("1e308");
assert.deepEqual(run(finiteSource).roots, ["7"]);
const overflowEdit = JSON.parse(playground.run_edit(floatStart, floatStart + 5, "1e309"));
const overflowFresh = run(finiteSource.replace("1e308", "1e309"));
for (const {error} of [overflowEdit, overflowFresh]) {
    assert.equal(error.message, "FloatRange");
    assert.equal(error.start, floatStart);
    assert.equal(error.end, floatStart + 5);
}
assert.deepEqual(run(finiteSource).roots, ["7"]);

const scalarSource = String.raw`// 編集 🦋
our dormant() = "\u{D7FF}"
7`;
const scalarValid = run(scalarSource);
assert.equal(scalarValid.error, null);
const scalarLiteral = String.raw`"\u{D7FF}"`;
const scalarAt = Buffer.byteLength(scalarSource.slice(0, scalarSource.indexOf(scalarLiteral)));
const scalarInvalid = String.raw`"\u{110000}"`;
const scalarEdited = JSON.parse(playground.run_edit(scalarAt, scalarAt + scalarLiteral.length, scalarInvalid));
const scalarFresh = JSON.parse(new Playground().run(scalarSource.replace(scalarLiteral, scalarInvalid)));
assert.deepEqual(scalarEdited.error, scalarFresh.error);
assert.equal(scalarEdited.error.message, "Unsupported(StringLiteral)");
assert.equal(scalarEdited.error.start, scalarAt);
assert.equal(scalarEdited.error.end, scalarAt + scalarInvalid.length);
const scalarRestored = JSON.parse(playground.run_edit(scalarAt, scalarAt + scalarLiteral.length, scalarLiteral));
assert.equal(scalarRestored.error, null);
assert.deepEqual(scalarRestored.types, scalarValid.types);
assert.deepEqual(scalarRestored.roots, scalarValid.roots);

const blocks = read("../../../examples/yumark_blocks.yu").toString("utf8");
const rendered = run(blocks);
assert.equal(rendered.error, null);
assert.deepEqual(rendered.types.slice(-2), [["layout", "() -> flow_box"], ["web", "() -> str"]]);
assert.equal(rendered.stdout, "<p>行間と余白</p><p>0 &lt; x &amp;&amp; x &lt; 1</p>\n[行間と余白, 0 < x && x < 1]\n");
const prose = "行間と余白\n\n0 < x && x < 1";
const offset = Buffer.byteLength(blocks.slice(0, blocks.indexOf(prose)));
let previous = prose;
for (const [next, expected] of [
    ["一\n\n二\n\n三", "<p>一</p><p>二</p><p>三</p>\n[一, 二, 三]\n"],
    ["一", "<p>一</p>\n[一]\n"],
    ["", "\n[]\n"],
    [prose, rendered.stdout],
]) {
    const changed = JSON.parse(playground.run_edit(offset, offset + Buffer.byteLength(previous), next));
    const fresh = JSON.parse(playground.rerun(blocks.replace(prose, next)));
    for (const result of [changed, fresh]) {
        assert.equal(result.error, null);
        assert.equal(result.stdout, expected);
    }
    assert.deepEqual(changed.types, fresh.types);
    previous = next;
}

// An edit may reuse the document's type, but must still evaluate each
// standalone embedding once per rendering, in source order.
const traced = blocks.replace("our doc =", 'my mark (s:str) = {say s; s}\nour doc =')
    .replace(prose, '\\mark("A");\n\n\\mark("B");');
const trace = run(traced);
assert.equal(trace.error, null);
assert.deepEqual(trace.types.slice(-2), [["layout", "() -> [out] flow_box"], ["web", "() -> [out] str"]]);
assert.equal(trace.stdout, "A\nB\n<p>A</p><p>B</p>\nA\nB\n[A, B]\n");

assert.deepEqual(run("6 * 7").roots, ["42"]);
assert.equal(run('say "前"').stdout, "前\n");
const edit = (start, end, text) => JSON.parse(playground.run_edit(start, end, text));
assert.equal(edit(6, 7, "a").error.message, "InvalidRange");
assert.equal(edit(5, 8, "真ん中").stdout, "真ん中\n");
assert.ok(edit(5, 14, "%{unknown}").error);
assert.equal(edit(5, 14, "後").stdout, "後\n");
assert.equal(run('say "後"').replayed, true);
// Type-check unused ordering expressions after edit as well as from scratch.
const orderOriginal = 'pub dormant() = 1 < 2\n7';
const orderBefore = run(orderOriginal);
assert.equal(orderBefore.error, null);
assert.deepEqual(orderBefore.roots, ["7"]);
const operandAt = orderOriginal.indexOf("2");
const booleanOrder = edit(operandAt, operandAt + 1, "true");
const orderFresh = JSON.parse(new Playground().run(orderOriginal.replace("2", "true")));
assert.equal(booleanOrder.error.message, "InconsistentTypes");
assert.deepEqual(booleanOrder.error, orderFresh.error);
assert.equal(booleanOrder.error.start, operandAt);
assert.equal(booleanOrder.error.end, operandAt + "true".length);
const orderRecovered = edit(operandAt, operandAt + 1, "3");
assert.equal(orderRecovered.error, null);
assert.deepEqual(orderRecovered.roots, orderBefore.roots);
assert.deepEqual(orderRecovered.types, orderBefore.types);
// An unused declaration resolves a member before and after source edits.
const memberSource = 'pub f(n: int) = n.show\n7';
const memberBefore = run(memberSource);
assert.equal(memberBefore.error, null);
const memberAt = memberSource.indexOf(".show");
const badMember = edit(memberAt, memberAt + ".show".length, ".get()");
assert.deepEqual(badMember.error,
    JSON.parse(new Playground().run(memberSource.replace(".show", ".get()"))).error);
assert.equal(badMember.error.message, 'Unknown("get")');
assert.deepEqual([badMember.error.start, badMember.error.end], [memberAt, memberAt + ".get".length]);
// The rejected edit left the original source in the last successful session.
const restoredMember = edit(memberAt, memberAt + ".show".length, ".show");
assert.equal(restoredMember.error, null);
assert.deepEqual(restoredMember.types, memberBefore.types);
assert.deepEqual(restoredMember.roots, memberBefore.roots);
// A direct named-record display, formed or annotated, is checked without calling the function.
for (const [recordDisplaySource, member] of [
    ['struct item {n:int}\npub f() = (item {n:1,}).n\n7', '.show'],
    ['struct item {n:int}\npub f(x:item) = x.n\n7', '.show'],
    ['struct item {n:int}\npub f(x:item) = x.n\n7', '.say'],
    ['struct item {n:int}\npub f(x:item) = (x).n\n7', '.show'],
    ['struct item {n:int}\npub f(x:item) = ((x)).n\n7', '.say'],
]) {
    const recordDisplayBefore = run(recordDisplaySource);
    assert.equal(recordDisplayBefore.error, null);
    const recordDisplayAt = recordDisplaySource.lastIndexOf(".n");
    const recordDisplayEdit = edit(recordDisplayAt, recordDisplayAt + ".n".length, member);
    const recordDisplayCold = JSON.parse(new Playground().run(recordDisplaySource.replace(".n", member)));
    assert.deepEqual(recordDisplayEdit.error, recordDisplayCold.error);
    assert.equal(recordDisplayEdit.error.message, "Unsupported(FieldTail)");
    assert.match(recordDisplayEdit.error.hint, /impl Display item/);
    assert.deepEqual([recordDisplayEdit.error.start, recordDisplayEdit.error.end],
        [recordDisplayAt, recordDisplayAt + member.length]);
    const recordDisplayRestored = edit(recordDisplayAt, recordDisplayAt + ".n".length, ".n");
    assert.equal(recordDisplayRestored.error, null);
    assert.deepEqual(recordDisplayRestored.types, recordDisplayBefore.types);
    assert.deepEqual(recordDisplayRestored.roots, recordDisplayBefore.roots);
}
const open = "our apply f x = f x\nour twice f x = f (f x)\nour compose f g x = f (g x)";
const schemes = [
    ["apply", "('a -> ['e] 'b) -> 'a -> ['e] 'b"],
    ["twice", "(('a | 'b) ['e] -> ['e] 'b) -> 'a -> ['e] 'b"],
    ["compose", "('a ['e] -> ['d] 'b) -> ('c -> ['e] 'a) -> 'c -> ['d, 'e?] 'b"],
];
assert.deepEqual(run(open).types, schemes);
assert.deepEqual(JSON.parse(playground.rerun(open)).types, schemes);
assert.deepEqual(run(open + "\nmy id x=x\napply id true\ntwice id 3").types, schemes);
const staged = run(`act ask:
    our get: () -> int
our compose(f, g: _ -> [_] _, x: [_] _) = f g(x)
our named f (g: _ -> [ask] _) x = f (g x)
my inner(x: [ask] _) = catch x: ask::get(), k -> 10
my id x = x
compose(id, inner, ask::get())
compose(inner, id, ask::get())`);
assert.equal(staged.error, null);
assert.deepEqual(staged.types, [
    ["compose", "('a ['e] -> ['d] 'b) -> ('c ['r] -> ['e[_]] 'a) -> 'c ['r[_]] -> ['d] 'b"],
    ["named", "('a ['e] -> ['d] 'b) -> ('c -> ['e[ask]] 'a) -> 'c -> ['d, 'e?] 'b"],
]);
assert.deepEqual(staged.roots, ["10", "10"]);
const collector = `our gather (x:[nondet] _) = x.list
our closed () = gather (if nondet::branch(): 1 else: 2)
our open () = [1] + [true]
closed()
open()`;
const collected = run(collector);
assert.equal(collected.error, null);
assert.deepEqual(collected.types, [
    ["gather", "'a [nondet, 'r] -> ['r] list 'a"],
    ["closed", "() -> list int"],
    ["open", "() -> list (int | bool)"],
]);
assert.deepEqual(collected.roots, ["[1, 2]", "[1, true]"]);
assert.deepEqual(JSON.parse(playground.rerun(collector)).types, collected.types);
const annotated = `our first (x:[nondet] int): opt float = x.once
our success () = first (if nondet::branch(): 3 else: 4)
our empty () = first (nondet::reject())
success()
empty()`;
for (const result of [run(annotated), JSON.parse(playground.rerun(annotated))]) {
    assert.equal(result.error, null);
    assert.deepEqual(result.types, [
        ["first", "int [nondet, 'r] -> ['r] opt float"],
        ["success", "() -> opt float"],
        ["empty", "() -> opt float"],
    ]);
    assert.deepEqual(result.roots, ["opt::just 3.0", "opt::nil"]);
}
assert.ok(run("my a:list int = [1]\nmy b:list rat = [1/2]\na + b").error);
const products = run(`act ask:
    our get: () -> int
act log:
    our emit: () -> int
my fetch x = ask::get()
my send x = log::emit()
my outside(a: [ask] _) = catch a: ask::get(), k -> 2
our call r x = r.run x
our pair ((f,g)) x = f (g x)
our selected x = call {run: fetch, other: send} x
outside (selected 0)`);
assert.equal(products.error, null);
assert.deepEqual(products.types, [
    ["call", "{run: 'a -> ['e] 'b} -> 'a -> ['e] 'b"],
    ["pair", "('a ['e] -> ['d] 'b, 'c -> ['e] 'a) -> 'c -> ['d, 'e?] 'b"],
    ["selected", "any -> [ask] int"],
]);
assert.deepEqual(products.roots, ["2"]);

const bindingBefore = "// 編集 🦋\nour go p = {my (x,y) = p; x+y}\n7";
const bindingEdit = bindingBefore.indexOf(",y") + 1;
const bindingByte = Buffer.byteLength(bindingBefore.slice(0, bindingEdit));
const duplicateBinding = bindingBefore.slice(0, bindingEdit) + "x" + bindingBefore.slice(bindingEdit + 1);
const bindingSession = new Playground();
assert.deepEqual(JSON.parse(bindingSession.run(bindingBefore)).roots, ["7"]);
const bindingRejected = JSON.parse(bindingSession.run_edit(bindingByte, bindingByte + 1, "x")).error;
assert.deepEqual(bindingRejected, JSON.parse(new Playground().run(duplicateBinding)).error);
assert.equal(bindingRejected.message, 'Duplicate("x")');
assert.equal(bindingRejected.start, bindingByte);
assert.equal(bindingRejected.end, bindingByte + 1);
assert.deepEqual(JSON.parse(bindingSession.run_edit(bindingByte, bindingByte + 1, "y")).roots, ["7"]);

const scalarStages = run(`pub f (x:int) (x:bool) = x
pub partial = f 3
pub plain x x = x
f ({say "first"; 1}) ({say "second"; true})
partial false
plain false 9`);
assert.equal(scalarStages.error, null);
assert.deepEqual(scalarStages.types, [
    ["f", "int -> bool -> bool"],
    ["partial", "bool -> bool"],
    ["plain", "any -> 'a -> 'a"],
]);
assert.deepEqual(scalarStages.roots, ["true", "false", "9"]);
assert.equal(scalarStages.stdout, "first\nsecond\n");
assert.equal(run("pub f ((x,x)) = x\nf (1,true)").error.message, 'Duplicate("x")');

const annotatedScalarStages = `our keep (y:bool): bool = y
pub pick (x:int) (x:bool): bool = if x: keep x else: false
pick ({say "first"; 1}) ({say "second"; true})`;
const annotatedScalar = run(annotatedScalarStages);
assert.equal(annotatedScalar.error, null);
assert.deepEqual(annotatedScalar.types, [["keep", "bool -> bool"], ["pick", "int -> bool -> bool"]]);
assert.deepEqual(annotatedScalar.roots, ["true"]);
assert.equal(annotatedScalar.stdout, "first\nsecond\n");
const dormantScalarStages = "pub f (x:int) (x:bool): bool = x\n0";
assert.equal(run(dormantScalarStages).error, null);
const scalarResultStart = dormantScalarStages.indexOf(": bool") + 2;
const scalarWrongResult = dormantScalarStages.replace(": bool", ": int");
const editedScalarResult = JSON.parse(
    playground.run_edit(scalarResultStart, scalarResultStart + 4, "int"),
);
assert.equal(run(scalarWrongResult).error.message, "InconsistentTypes");
assert.deepEqual(editedScalarResult.error, run(scalarWrongResult).error);
assert.equal(
    run("pub f(x:int, x:bool): bool = x\nf(1,true)").error.message,
    'Duplicate("x")',
);

// A failed edit does not replace the last successfully compiled source.
const separateArgumentSource = "pub f(x:int)(x:bool)=x\n0";
const separateArgumentStages = run(separateArgumentSource);
assert.equal(separateArgumentStages.error, null);
assert.deepEqual(separateArgumentStages.types, [["f", "int -> bool -> bool"]]);
const groupJoin = separateArgumentSource.indexOf(")(");
const groupedByEdit = JSON.parse(playground.run_edit(groupJoin, groupJoin + 2, ","));
const groupedFresh = JSON.parse(new Playground().run("pub f(x:int,x:bool)=x\n0"));
assert.equal(groupedFresh.error.message, 'Duplicate("x")');
assert.equal(groupedFresh.error.start, groupJoin + 1);
assert.equal(groupedFresh.error.end, groupJoin + 2);
assert.deepEqual(groupedByEdit.error, groupedFresh.error);
const separateByEdit = JSON.parse(playground.run_edit(groupJoin, groupJoin + 2, ") ("));
assert.equal(separateByEdit.error, null);
assert.deepEqual(separateByEdit.types, separateArgumentStages.types);
assert.deepEqual(separateByEdit.roots, separateArgumentStages.roots);

const linkedScalarStages = run(`mod child:
    pub f (x:int) (x:bool): bool = x
child::f ({say "first"; 1}) ({say "second"; true})`);
assert.equal(linkedScalarStages.error, null);
assert.deepEqual(linkedScalarStages.types, [["child::f", "int -> bool -> bool"]]);
assert.deepEqual(linkedScalarStages.roots, ["true"]);
assert.equal(linkedScalarStages.stdout, "first\nsecond\n");
assert.equal(
    run("mod child:\n    pub f (x:int) (x:bool): int = x\n0").error.message,
    "InconsistentTypes",
);

const shadowingLambda = run(String.raw`pub f = \x x -> x
pub typed = \(x:int) (x:bool) -> x
f ({say "first"; 1}) ({say "second"; true})
typed 2 false`);
assert.equal(shadowingLambda.error, null);
assert.deepEqual(shadowingLambda.types, [
    ["f", "any -> 'a -> 'a"],
    ["typed", "int -> bool -> bool"],
]);
assert.deepEqual(shadowingLambda.roots, ["true", "false"]);
assert.equal(shadowingLambda.stdout, "first\nsecond\n");

for (const signature of [
    "pub f(x: missing)=x",
    "pub f(x): missing=x",
    "pub f(x: list (missing))=x",
    "pub f(x): array missing=x",
    String.raw`pub f=\(x: missing) -> x`,
]) {
    for (const source of [signature, "mod nested:\n    " + signature]) {
        const program = "my missing=10\n" + source + "\n42";
        const {error, stdout} = run(program);
        const start = program.lastIndexOf("missing");
        assert.equal(error.message, 'Unknown("missing")');
        assert.equal(error.start, start);
        assert.equal(error.end, start + "missing".length);
        assert.equal(stdout, "");
    }
}

// A written name remains checked even if its containing callback type
// is not elaborated because the declaration is never used.
for (const arrow of [
    "(missing, int) -> int",
    "(int -> missing) -> int",
    "int -> (int, missing)",
    "int -> { x: missing }",
    "int -> list (missing,int)",
    "list missing -> int",
    "int -> [_] (missing,int)",
]) {
    const program = `my missing=10\npub f(g: ${arrow}): int = 1\nsay 3`;
    const {error, stdout} = run(program);
    const start = program.lastIndexOf("missing");
    assert.equal(error?.message, 'Unknown("missing")', program);
    assert.equal(error.start, start, program);
    assert.equal(error.end, start + "missing".length, program);
    assert.equal(stdout, "", program);
}
for (const arrow of [
    "(int, 'a) -> 'a",
    "int -> ['e] (int, 'a)",
    "int -> { missing: int }",
    "list (int,int) -> int",
]) {
    const program = `pub f(g: ${arrow}): int = 1\nsay 3`;
    const result = run(program);
    assert.equal(result.error, null, program);
    assert.equal(result.stdout, "3\n", program);
}

const dormantChoice = `pub pick x = case x:
    (y, 0) | (1, z) -> 1
    _ -> 9`;
const choiceAt = dormantChoice.indexOf("(y, 0)");
const choiceEnd = dormantChoice.indexOf(" -> 1");
for (const tail of ["0", "pick((7,0))"]) {
    const { error } = run(dormantChoice + "\n" + tail);
    assert.equal(error.message, "AlternativeBindings");
    assert.equal(error.start, choiceAt);
    assert.equal(error.end, choiceEnd);
}
const checkedChoiceGuard = run(`pub pick x = case x:
    (y, _) | (_, y) if {say y; y > 0} -> y
    _ -> 9
pick((-1,2))
pick((3,0))`);
assert.equal(checkedChoiceGuard.error, null);
assert.deepEqual(checkedChoiceGuard.roots, ["9", "3"]);
assert.equal(checkedChoiceGuard.stdout, "-1\n3\n");

const dormantNestedChoice = `pub f x = case x:
    ((y | z), _) -> 1
    _ -> 9`;
const innerChoiceAt = dormantNestedChoice.indexOf("y | z");
for (const tail of ["0", "f((7,0))"]) {
    const { error } = run(dormantNestedChoice + "\n" + tail);
    assert.equal(error.message, "AlternativeBindings");
    assert.equal(error.start, innerChoiceAt);
    assert.equal(error.end, innerChoiceAt + "y | z".length);
}
const directlyBoundChoice = String.raw`pub f = \x -> case x:
    y | z -> 1
    _ -> 9
0`;
const directlyBoundIssue = run(directlyBoundChoice).error;
assert.equal(directlyBoundIssue.message, "AlternativeBindings");
assert.equal(directlyBoundIssue.start, directlyBoundChoice.indexOf("y | z"));
assert.equal(directlyBoundIssue.end, directlyBoundIssue.start + "y | z".length);
assert.deepEqual(run(directlyBoundChoice.replace("y | z", "y | y").replace("\n0", "\nf 7")).roots, ["1"]);

const nestedChoiceGuard = run(`pub f x = case x:
    (((y, 0) | (0, y)), n) if {say y; y > 0} -> y + n
    _ -> 9
f(((0,5),2))
f(((-1,0),2))`);
assert.equal(nestedChoiceGuard.error, null);
assert.deepEqual(nestedChoiceGuard.roots, ["7", "9"]);
assert.equal(nestedChoiceGuard.stdout, "5\n-1\n");

for (const arm of ["x as x", "(x) as x", "_ as x as x"]) {
    const source = "pub f n = case n: " + arm + " -> 1";
    const start = source.indexOf(": ") + 2 + arm.search(/[x_]/);
    for (const tail of ["0", "f 7"]) {
        const { error } = run(source + "\n" + tail);
        assert.equal(error.message, 'Duplicate("x")');
        assert.equal(error.start, start);
        assert.equal(error.end, start + 1);
    }
}
const aliasGuard = run("pub f n = case n:\n    (x | x) as y if {say y; y > 0} -> x\n    _ -> 9\nf 7\nf (-1)");
assert.equal(aliasGuard.error, null);
assert.deepEqual(aliasGuard.roots, ["7", "9"]);
assert.equal(aliasGuard.stdout, "7\n-1\n");

const dormantListChoice = `pub f x = case x:
    [..tail, (y | z)] -> 1
    _ -> 9`;
const listChoiceAt = dormantListChoice.indexOf("y | z");
for (const tail of ["0", "f([6,7])"]) {
    const { error } = run(dormantListChoice + "\n" + tail);
    assert.equal(error.message, "AlternativeBindings");
    assert.equal(error.start, listChoiceAt);
    assert.equal(error.end, listChoiceAt + "y | z".length);
}
const listChoiceGuard = run(`pub f x = case x:
    [(y | y)] if {say y; y > 0} -> y
    [y,..] -> 4
    _ -> 9
f([5])
f([-1])
f([1,2])`);
assert.equal(listChoiceGuard.error, null);
assert.deepEqual(listChoiceGuard.roots, ["5", "4", "4"]);
assert.equal(listChoiceGuard.stdout, "5\n-1\n");

const wholeList = run(`pub pick(n: list int) = case n:
    [] as full -> full
    [head,..tail] as full if {say head; head>0} -> [head,full[1],tail[0]]
    other -> other
pick []
pick [7,8]
pick [-1,2]`);
assert.equal(wholeList.error, null);
assert.deepEqual(wholeList.roots, ["[]", "[7, 8, 8]", "[-1, 2]"]);
assert.equal(wholeList.stdout, "7\n-1\n");
const badWholeList = "pub f n = case n: [x,_] as x -> x, _ -> 0\n42";
const wholeListIssue = run(badWholeList).error;
assert.equal(wholeListIssue.message, 'Duplicate("x")');
assert.equal(badWholeList.slice(wholeListIssue.start, wholeListIssue.end).trim(), "as x");

const listAlternatives = run(
    "pub pick(n: list int) = case n:\n" +
    "    [x,_] | [_,x] if {say x; x==2} -> x\n" +
    "    _ -> 0\n" +
    "pub same n = case n: ([] | [_,..]) as whole -> whole\n" +
    "pub items(n: list int) = case n: [0,x] | [x,0] -> x, _ -> 9\n" +
    "pick [1,2]\npick [2,1]\npick []\nsame []\nsame [3,4]\nitems [1,0]\nitems [0,8]\nitems [1,2]",
);
assert.equal(listAlternatives.error, null);
assert.deepEqual(listAlternatives.roots, ["0", "2", "0", "[]", "[3, 4]", "1", "8", "9"]);
assert.equal(listAlternatives.stdout, "1\n2\n");
const badListAlternatives = "pub f n=case n: [x] | [_,y] -> 1, _ -> 0\n42";
const listAlternativesIssue = run(badListAlternatives).error;
assert.equal(listAlternativesIssue.message, "AlternativeBindings");
assert.equal(badListAlternatives.slice(listAlternativesIssue.start, listAlternativesIssue.end), "[x] | [_,y]");

const recordAliasScope = run(`type leaf = int
type common = {value:leaf}
mod flags:
    type leaf = bool
    type cell = {value:leaf}
    pub keep(p:cell):cell=p
mod numbers:
    type leaf = bool
    type cell = {item:common}
    pub keep(p:cell):cell=p
(flags::keep {value:true,}).value
(numbers::keep {item:{value:42,},}).item.value`);
assert.equal(recordAliasScope.error, null);
assert.deepEqual(recordAliasScope.roots, ["true", "42"]);

for (const [pattern, span, message] of [
  ["{a=0,b} as a", "{a=0,b}", "Duplicate(\"a\")"],
  ["{a: (x | y), b=0}", "x | y", "AlternativeBindings"],
]) {
  const badCaseDefault = `pub f r = case r: ${pattern} -> 1, _ -> 9\n0`;
  const issue = run(badCaseDefault).error;
  assert.equal(issue.message, message);
  assert.equal(badCaseDefault.slice(issue.start, issue.end), span);
}
// Nominal payload lexical interfaces are independent of which arm executes.
const nominalPaths = "pub f (x:opt int) = case x: _ -> 0, opt::just (a | a) -> 1";
assert.equal(run(nominalPaths).error, null);
const nominalAt = nominalPaths.indexOf("a | a") + 4;
const nominalBad = edit(nominalAt, nominalAt + 1, "b");
assert.equal(nominalBad.error.message, "AlternativeBindings");
assert.equal(nominalBad.stdout, "");
assert.equal(nominalPaths.slice(nominalBad.error.start, nominalBad.error.end), "a | a");
const nominalCold = new Playground();
try {
    assert.deepEqual(nominalBad.error, JSON.parse(nominalCold.run(nominalPaths.replace("a | a", "a | b"))).error);
} finally {
    nominalCold.free();
}
// The invalid edit retains the successful alternative. Change both names.
assert.equal(edit(nominalAt - 4, nominalAt + 1, "c | c").error, null);
assert.equal(edit(nominalAt - 4, nominalAt + 1, "a | a").error, null);
assert.equal(run("case (just 2): _ -> 0, opt::just (a as a) -> 1").error.message, 'Duplicate("a")');
const caseDefault = run(`pub f r = case r:
    {a: x, b: y = {say x; x+1}} -> y
    _ -> -1
f({a:2,})
f({a:4,b:9})
f({b:10,})`);
assert.equal(caseDefault.error, null);
assert.deepEqual(caseDefault.roots, ["3", "9", "-1"]);
assert.equal(caseDefault.stdout, "2\n");

const nestedConstructorPacket = run(`enum box:
    empty
    full int
enum pair:
    duo box int
enum parcel:
    pack pair int
my choose b = if b: box::full 7 else: box::empty
my full = pair::duo(choose true, 3)
my empty = pair::duo(choose false, 3)
full
empty
parcel::pack(full, 9)
parcel::pack(empty, 9)
say (full, empty)
say full.debug`);
assert.equal(nestedConstructorPacket.error, null);
assert.deepEqual(nestedConstructorPacket.roots, [
  "pair::duo(box::full 7, 3)",
  "pair::duo box::empty 3",
  "parcel::pack pair::duo(box::full 7, 3) 9",
  "parcel::pack(pair::duo box::empty 3, 9)",
  "()",
  "()",
]);
assert.equal(nestedConstructorPacket.stdout, "(duo(full 7, 3), duo empty 3)\npair::duo(box::full 7, 3)\n");

const denseConstructorArgs = run(`enum packet:
    vector (vec int, int)
    matrix (mat int, int)
my v=vec [1,2]
my m=mat [[3,4]]
v
m
opt::just(v)
opt::just(m)
result::ok(opt::just(v))
packet::vector(v,9)
packet::matrix(m,8)
say (opt::just(v), opt::just(m))
say (packet::vector(v,9)).debug
say (result::ok(opt::just(v))).debug`);
assert.equal(denseConstructorArgs.error, null);
assert.deepEqual(denseConstructorArgs.roots, [
  "vec [1, 2]",
  "mat [[3, 4]]",
  "opt::just(vec [1, 2])",
  "opt::just(mat [[3, 4]])",
  "result::ok opt::just(vec [1, 2])",
  "packet::vector(vec [1, 2], 9)",
  "packet::matrix(mat [[3, 4]], 8)",
  "()",
  "()",
  "()",
]);
assert.equal(denseConstructorArgs.stdout, "(just(vec [1, 2]), just(mat [[3, 4]]))\npacket::vector(vec [1, 2], 9)\nresult::ok opt::just(vec [1, 2])\n");

for (const badAlias of [
  "our f (x as x) = x\n0",
  "our f ((x,_) as x) = x\n0",
  "our go p = {my (x,(_ as x)) = p; x}\n0",
]) {
  const issue = run(badAlias).error;
  assert.equal(issue.message, 'Duplicate("x")');
  assert.equal(badAlias.slice(issue.start, issue.end).trim(), "as x");
}

const recordConstructorSpacing = run(`struct point (int,int)
struct quoted {value:str,ignored:int} derives Debug via value
struct delegated {value:opt int,ignored:int} derives Debug via value
my wrap b = delegated {value:(if b: opt::just 7 else: opt::nil),ignored:0}
ok (point(3,4))
ok (quoted {value:"two words",ignored:0})
ok (wrap true)
ok (wrap false)
say (ok (point(3,4)))`);
assert.equal(recordConstructorSpacing.error, null);
assert.deepEqual(recordConstructorSpacing.roots, [
  "result::ok point(3, 4)",
  'result::ok "two words"',
  "result::ok(opt::just 7)",
  "result::ok opt::nil",
  "()",
]);
assert.equal(recordConstructorSpacing.stdout, "ok point(3, 4)\n");


const booleanListCoverage = run(`pub pick(xs:list bool) = case xs:
    [] -> 0
    [true,..] -> 1
    [false,..] -> 2
pick([])
pick([true,false])
pick([false,true])`);
assert.equal(booleanListCoverage.error, null);
assert.deepEqual(booleanListCoverage.roots, ["0", "1", "2"]);
assert.equal(run("case [true,false]: [] -> 0, [true,..] -> 1, [..,false] -> 2").error.message, "NonExhaustiveCase");
assert.equal(run("case [true]: [] -> 0, [true,..] if true -> 1, [false,..] -> 2").error.message, "NonExhaustiveCase");
const unitProductCoverage = run(`pub choose(v:(unit,bool)) = case v:
    ((), true) -> 7
    ((), false) -> 8
choose(((), true))
choose(((), false))`);
assert.equal(unitProductCoverage.error, null);
assert.deepEqual(unitProductCoverage.roots, ["7", "8"]);
assert.equal(run("case ((), true): ((), true) -> 7").error.message, "NonExhaustiveCase");
assert.equal(run("case ((), true): ((), true) if true -> 7, ((), false) -> 8").error.message, "NonExhaustiveCase");
assert.equal(run("case (1, true): ((), true) -> 7, ((), false) -> 8").error.message, "InconsistentTypes");
const ordinaryUnitCase = run(`pub typed(x:unit) = case x: () -> 7
pub inferred x = case x: () -> 8
pub grouped(x:unit) = case x: (()) -> 9
pub fallback(x:unit) = case x: () if false -> 10, _ -> 11
typed(())
inferred(())
grouped(())
fallback(())`);
assert.equal(ordinaryUnitCase.error, null);
assert.deepEqual(ordinaryUnitCase.types, [
    ["typed", "() -> int"],
    ["inferred", "() -> int"],
    ["grouped", "() -> int"],
    ["fallback", "() -> int"],
]);
assert.deepEqual(ordinaryUnitCase.roots, ["7", "8", "9", "11"]);
assert.equal(run("pub bad(x:int) = case x: () -> 7\n0").error.message, "InconsistentTypes");
assert.equal(run("pub bad(x:int) = case x: _ -> 0, () -> 7\n0").error.message, "InconsistentTypes");
assert.equal(run("pub bad(x:unit) = case x: () if false -> 1, 2 -> 3, _ -> 4\n0").error.message, "InconsistentTypes");
assert.equal(run("pub bad(x:unit) = case x: () if true -> 7\n0").error.message, "NonExhaustiveCase");
const irrefutableAliases = run(`pub x as y = {say 1; 3}
pub ((first, _) as pair) = (x,y + 1)
(first,pair,x,y)
{my {a:(p as q), b = {say q; q + 1}} as whole = {a:2,}; (p,q,b,whole)}`);
assert.equal(irrefutableAliases.error, null);
assert.deepEqual(irrefutableAliases.roots, ["(3, (3, 4), 3, 3)", "(2, 2, 3, {a: 2})"]);
assert.equal(irrefutableAliases.stdout, "1\n2\n");
assert.equal(run("my ((x:int) as y) = true\n(x,y)").error.message, "InconsistentTypes");
assert.deepEqual(run("our obtain() = saved\npub early = obtain()\npub value as saved = 7\n(early,value,saved)").roots, ["(7, 7, 7)"]);

const defaults = run(`act ask:
    our get: () -> int
my outer(a: [ask] _) = catch a: ask::get(), k -> 99
my stop(a: [ask] _) = catch a: ask::get(), k -> 1
my accept {x=3} (a: [ask] _) = stop a
our pick {x=ask::get()} y = x
our relay r y = pick r y
our missing () = relay(2)
our explicit () = relay(2, x=true)
outer (missing())
explicit()
outer (accept(ask::get(), x=3))
outer (accept(ask::get()))`);
assert.equal(defaults.error, null);
assert.deepEqual(defaults.types, [
    ["pick", "{x?: 'a} -> [ask] any -> ('a | int)"],
    ["relay", "{x?: 'a} -> any -> [ask] ('a | int)"],
    ["missing", "() -> [ask] int"],
    ["explicit", "() -> [ask] int | bool"],
]);
assert.deepEqual(defaults.roots, ["99", "true", "1", "1"]);
for (const source of [
    "pub {x=2} = {x:1,}\nx",
    "pub read(p: {x:int}) = {my q = p; my {x=2} = q; x}",
    "my make n = {p:{x:n,},}\nmy {p:{x=2}} = make 9\nx",
]) {
    const { error } = run(source);
    assert.equal(error.message, "InconsistentTypes");
    assert.equal(source.slice(error.start, error.end).trim(), "x=2");
}
const declarationDefaults = run(`pub read(p: {x?:int}) = {my {x={say "default"; 2}} = p; x}
my formal {x=3} = x
my {p:{x=4}} : {p:{x?:int}} = {p:{x:9,},}
(read {}, read {x:1,}, formal {x:7,}, x)`);
assert.equal(declarationDefaults.error, null);
assert.deepEqual(declarationDefaults.roots, ["(2, 1, 7, 9)"]);
assert.equal(declarationDefaults.stdout, "default\n");

const omittedRecordOrder = run(String.raw`our f {x = {say "def"; 4}} z q = x + z + q
our typed(z: int) = z
say: f({say "first"; typed 1}, {say "second"; 2})
say: f({}, {say "first"; typed 1}, {say "second"; 2})
say: f({x: 8,}, {say "first"; typed 1}, {say "second"; 2})`);
assert.equal(omittedRecordOrder.error, null);
assert.equal(omittedRecordOrder.stdout, "def\nfirst\nsecond\n7\ndef\nfirst\nsecond\n7\nfirst\nsecond\n11\n");

const omittedRecordAbort = run(String.raw`act stop:
    our halt: () -> int
our f {x = {say "def"; stop::halt()}} z = x + z
our outer(a: [stop] _) = catch a: stop::halt(), k -> 99
say: outer (f({say "pos"; 1}))
say: outer (f({}, {say "pos"; 1}))`);
assert.equal(omittedRecordAbort.error, null);
assert.equal(omittedRecordAbort.stdout, "def\n99\ndef\n99\n");
const lambdaDefault = run(String.raw`pub read() = (\p -> {my {x=2} = p; x}) {x:1,}
pub omit() = (\p -> {my {x=2} = p; x}) {}
(read(), omit())`);
assert.equal(lambdaDefault.error, null);
assert.deepEqual(lambdaDefault.roots, ["(1, 2)"]);
assert.equal(
    run(String.raw`pub bad() = (\(p:{x:int}) -> {my {x=2} = p; x}) {x:1,}`).error.message,
    "InconsistentTypes",
);
assert.equal(
    run(String.raw`pub bad() = (\p -> {my {x:first} = p; my {x=2} = p; first+x}) {x:1,}`).error.message,
    "InconsistentTypes",
);
for (const source of [
    String.raw`pub bad() = (\p -> {my q:{x:int}=p; my {x=2}=p; x}) {x:1,}`,
    String.raw`my take {hint=0} (n:int) (r:{x:int}) = n+r.x
pub bad() = (\p -> {my seen=take(1,p,hint=7); my {x=2}=p; seen+x}) {x:1,}`,
]) {
    const { error } = run(source);
    assert.equal(error.message, "InconsistentTypes");
    assert.equal(source.slice(error.start, error.end).trim(), "x=2");
}
const outerProjection = run(String.raw`pub f() = (\() -> ((\p -> {my {x=2}=p;p}) {x:1,}).x)()
f()`);
assert.equal(outerProjection.error, null);
assert.deepEqual(outerProjection.roots, ["1"]);
const knownCallbackDomain = String.raw`my invoke(k,p)=k p
my need(q:{x:int})=q.x
pub bad() = (\p -> {my seen=invoke(need,p); my {x=2}=p; seen+x}) {x:1,}`;
const knownCallbackError = run(knownCallbackDomain).error;
assert.equal(knownCallbackError.message, "InconsistentTypes");
assert.equal(knownCallbackDomain.slice(knownCallbackError.start, knownCallbackError.end), "x=2");
const optionalReturnView = run(`my widen (p:{x:int}): {x?:int} = p
my choose (b:bool): {x?:int} = if b: ({x:1,}) else: ({x:3,})
my {x:a={say "absent";2}} = widen {x:1,}
my {x:b=2} = choose false
(a,b)`);
assert.equal(optionalReturnView.error, null);
assert.deepEqual(optionalReturnView.roots, ["(1, 3)"]);
assert.equal(optionalReturnView.stdout, "");
const nestedReturnView = run(`my view(b:bool): {child:{x?:int}} = if b: ({child:{x:1,},}) else: ({child:{x:3,},})
my {x:a=2} = (view(false)).child
my tuple(b:bool): ({x?:int},int) = ((if b: ({x:1,}) else: ({x:3,})),0)
my ({x:b=2},_) = tuple true
(a,b)`);
assert.equal(nestedReturnView.error, null);
assert.deepEqual(nestedReturnView.roots, ["(3, 1)"]);
const requiredReturn = `my keep (p:{x:int}): {x:int} = p
my {x=2} = keep {x:1,}
x`;
assert.equal(run(requiredReturn).error.message, "InconsistentTypes");
const spread = run(`our with_port r = {..r, port:8080}
our merged a b = {..a,x:({..b,x:0}).x}
our supplied () = (with_port {port:true,}).port
our missing () = (with_port {}).port
our extra () = (with_port {other:"ok",}).other
our first () = (merged {x:true,} {x:12,}).x
supplied()
missing()
extra()
first()`);
assert.equal(spread.error, null);
assert.deepEqual(spread.types, [
    ["with_port", "{port?: 'a, ..} -> {port: ('a | int), ..}"],
    ["merged", "{x?: 'a, ..} -> {x?: 'b, ..} -> {x: ('b | 'a | int), ..}"],
    ["supplied", "() -> bool"],
    ["missing", "() -> int"],
    ["extra", "() -> str"],
    ["first", "() -> bool"],
]);
assert.deepEqual(spread.roots, ["true", "8080", '"ok"', "true"]);
const nestedSpread = run(`my a = {x: 1,}
my b = {y: 3,}
my c = {child: {..b}, ..a}
(c.x, c.child.y)
[..[1], ..[2]]`);
assert.equal(nestedSpread.error, null);
assert.deepEqual(nestedSpread.roots, ["(1, 3)", "[1, 2]"]);
for (const record of ["{..a, ..b}", "{..a, x: 1, ..b}", "{..a, ..b, x: 1}"]) {
    const source = "our invalid a b = " + record;
    const {error} = run(source);
    assert.equal(error.message, "Syntax");
    assert.equal(error.start, source.indexOf("..b"));
    assert.equal(error.end, error.start + 2);
}
const linked = run(`act ask:
    our get: () -> int
act log:
    our emit: () -> int
mod combinator:
    pub apply f x = f x
mod read:
    pub step x = ask::get()
mod write:
    pub step x = log::emit()
use combinator::apply as invoke
our one x = invoke read::step x
our two x = combinator::apply write::step x
catch one 0: ask::get(), k -> 10
catch two 1: log::emit(), k -> 20`);
assert.equal(linked.error, null);
assert.deepEqual(linked.types, [
    ["combinator::apply", schemes[0][1]],
    ["read::step", "any -> [ask] int"],
    ["write::step", "any -> [log] int"],
    ["one", "any -> [ask] int"],
    ["two", "any -> [log] int"],
]);
assert.deepEqual(linked.roots, ["10", "20"]);
const qualifiedStruct = `struct box 'a { value:'a }
mod m:
    pub struct box 'a { value:'a }
pub read (x:m::box int) = x.value`;
const qualifiedGood = run(qualifiedStruct + "\nread (m::box {value:7})");
assert.equal(qualifiedGood.error, null);
assert.deepEqual(qualifiedGood.types, [["read", "m::box int -> int"]]);
assert.deepEqual(qualifiedGood.roots, ["7"]);
for (const expression of ["m::box {value:true}", "box {value:7}"]) {
    const source = qualifiedStruct + `\nread (${expression})`;
    const { error } = run(source);
    assert.equal(error.message, "InconsistentTypes");
    assert.ok(source.slice(error.start, error.end).includes(expression));
}

const widthSource = `mod geometry:
    pub struct point { x: int, y: int }
my stamp(i: int) = {say i; i}
my p = geometry::point { y: stamp 1, extra: stamp 2, x: stamp 3 }
(p.x, p.y)`;
const widthFresh = run(widthSource);
assert.equal(widthFresh.error, null);
assert.deepEqual(widthFresh.roots, ["(3, 1)"]);
assert.equal(widthFresh.stdout, "1\n2\n3\n");
const widthAt = widthSource.indexOf("extra: stamp 2");
const widthEnd = widthAt + "extra: stamp 2".length;
const widthChange = "extra: stamp 4";
const widthEdited = JSON.parse(playground.run_edit(widthAt, widthEnd, widthChange));
const widthCold = JSON.parse(new Playground().run(widthSource.replace("extra: stamp 2", widthChange)));
assert.equal(widthEdited.error, null);
assert.deepEqual(widthEdited.types, widthCold.types);
assert.deepEqual(widthEdited.roots, widthCold.roots);
assert.equal(widthEdited.stdout, "1\n4\n3\n");
assert.equal(widthEdited.stdout, widthCold.stdout);
for (const input of ["{ x: 1, extra: true, another: 0 }", "{ x: true, y: 2, extra: 0 }"]) {
    const bad = run(widthSource.replace("{ y: stamp 1, extra: stamp 2, x: stamp 3 }", input));
    assert.equal(bad.error.message, "InconsistentTypes");
}

const escapedPattern = run(String.raw`our escaped s = case s:
    "a\nb" -> true
    _ -> false
escaped "a\nb"
escaped "a\\nb"
escaped "a\nb!"
case "\t\"": rule { "\t\"" } -> true, _ -> false
case "x\\tail": rule { "x\\tail" } -> true, _ -> false`);
assert.equal(escapedPattern.error, null);
assert.deepEqual(escapedPattern.types, [["escaped", "str -> bool"]]);
assert.deepEqual(escapedPattern.roots, ["true", "false", "false", "true", "true"]);

const unicodeEscape = run(String.raw`pub face () = "\u{1F600}"
face() == "😀"
case "😀": "\u{1f600}" -> true, _ -> false
case "好": rule { "\u{597D}" } -> true, _ -> false
case "好!": rule { "\u{597D}" } -> true, _ -> false`);
assert.equal(unicodeEscape.error, null);
assert.deepEqual(unicodeEscape.types, [["face", "() -> str"]]);
assert.deepEqual(unicodeEscape.roots, ["true", "true", "true", "false"]);
const graphemeRule = run(String.raw`use std::text::parse::*
case "か\u{3099}": rule { "か" | "か\u{3099}" } -> true, _ -> false
case "e\u{301}": rule { word "\u{301}" } -> true, _ -> false
case "ab": rule { "a" | "ab" } -> true, _ -> false
case read_prefix "か\u{3099}!" (token "か\u{3099}"):
    result::ok found -> found.rest
    result::err _ -> "bad"`);
assert.equal(graphemeRule.error, null);
assert.deepEqual(graphemeRule.roots, ["true", "false", "false", '"!"']);

// Cross-check scalar cuts against the host segmenter on stable examples,
// rather than deriving the expected result from the Wasm implementation.
const graphemePanels = [
    "e\u0301", "か\u3099が", "👩‍🔬x", "👨‍👩‍👧‍👦", "🇦🇧🇨🇩🇪", "a\r\nx",
    "각나", "👍🏽👍🏻", "\u0600Ax", "a\ufe0f\u0308b", "1️⃣2️⃣", "क्ष",
    "\u0301a", "a\u0301\u0302\u0303b", "❤︎❤️", "x\r\ny\r\nz",
];
const graphemeSegmenter = new Intl.Segmenter("und", { granularity: "grapheme" });
const escapedScalars = text => '"' + [...text].map(c => `\\u{${c.codePointAt(0).toString(16)}}`).join("") + '"';
for (const text of graphemePanels) {
    const boundaries = new Set([...graphemeSegmenter.segment(text)].map(segment => segment.index));
    const cases = [];
    const expected = [];
    let cut = 0;
    for (const scalar of [...text].slice(0, -1)) {
        cut += scalar.length;
        const source = escapedScalars(text);
        const first = escapedScalars(text.slice(0, cut));
        const second = escapedScalars(text.slice(cut));
        cases.push(`case ${source}: rule { ${first} ${second} } -> 1, _ -> 0`);
        expected.push(boundaries.has(cut) ? "1" : "0");
    }
    const result = run(cases.join("\n"));
    assert.equal(result.error, null, text);
    assert.deepEqual(result.roots, expected, text);
}
// Subjectless case is unary syntax, including the unparenthesized pipe.
const caseFunctionSource = "// 編集 🦋\nour choose = case: 0 -> 7, _ -> 8\nchoose 0\n5 | case:\n    5 -> 41\n    _ -> 0";
const shortCaseHead = "case:";
const longCaseHead = "\\x -> case x:";
const caseHeadStart = Buffer.byteLength(caseFunctionSource.slice(0, caseFunctionSource.indexOf(shortCaseHead)));
const caseFunctionOriginal = run(caseFunctionSource);
const caseFunctionExplicit = caseFunctionSource.replace(shortCaseHead, longCaseHead);
const caseFunctionEdited = edit(caseHeadStart, caseHeadStart + Buffer.byteLength(shortCaseHead), longCaseHead);
const caseFunctionRestored = edit(caseHeadStart, caseHeadStart + Buffer.byteLength(longCaseHead), shortCaseHead);
for (const result of [
    caseFunctionOriginal,
    caseFunctionEdited,
    JSON.parse(new Playground().run(caseFunctionExplicit)),
    caseFunctionRestored,
]) {
    assert.equal(result.error, null);
    assert.deepEqual(result.types, [["choose", "int -> int"]]);
    assert.deepEqual(result.roots, ["7", "41"]);
    assert.equal(result.stdout, "");
}
const nonExhaustiveCaseFunction = "// 編集 🦋\nour choose = case : 0 -> 7\nchoose 0";
const caseFunctionError = run(nonExhaustiveCaseFunction).error;
assert.equal(caseFunctionError.message, "NonExhaustiveCase");
assert.equal(
    Buffer.from(nonExhaustiveCaseFunction).subarray(caseFunctionError.start, caseFunctionError.end).toString(),
    "0",
);

const groupedCase = run(`pub choose value = case value:
    ((n: int)) -> n
choose 41`);
assert.equal(groupedCase.error, null);
assert.deepEqual(groupedCase.types, [["choose", "int -> int"]]);
assert.deepEqual(groupedCase.roots, ["41"]);
const singletonCase = run(`pub pick pair = case pair:
    ((n,)) -> n
pick (41,)`);
assert.equal(singletonCase.error, null);
assert.deepEqual(singletonCase.types, [["pick", "('a,) -> 'a"]]);
assert.deepEqual(singletonCase.roots, ["41"]);
const annotatedPayload = `pub f () = case opt::nil:
    opt::nil -> 0
    opt::just (n: int) -> {say n; 1}
f()`;
const deadPayload = run(annotatedPayload);
assert.equal(deadPayload.error, null);
assert.deepEqual(deadPayload.types, [["f", "() -> [out] int"]]);
assert.deepEqual(deadPayload.roots, ["0"]);
assert.equal(deadPayload.stdout, "");
assert.equal(run(annotatedPayload.replace("{say n; 1}", "missing")).error.message, 'Unknown("missing")');

for (const bad of [
    String.raw`"\u{}"`,
    String.raw`"\u{D800}"`,
    String.raw`case "x": rule { "\u{110000}" } -> true, _ -> false`,
    String.raw`case "x": "\u{78}%{missing}" -> true, _ -> false`,
]) assert.ok(run(bad).error);

const linkedMethod = run(`my answer = 9
act ask:
    our get: () -> int
    our stop(x: [ask] _) = catch x:
        get(), k -> answer
        v -> v
my answer = false
mod m:
    my answer = true
    pub apply f x = f x
    pub fetch x = ask::get()
    pub read x = (apply fetch x).stop
our test x = (m::apply m::fetch x).stop
our direct x = ask::stop (m::fetch x)
test 1
m::read 1
direct 0`);
assert.equal(linkedMethod.error, null);
assert.deepEqual(linkedMethod.types, [
    ["m::apply", schemes[0][1]],
    ["m::fetch", "any -> [ask] int"],
    ["m::read", "any -> int"],
    ["test", "any -> int"],
    ["direct", "any -> int"],
]);
assert.deepEqual(linkedMethod.roots, ["9", "9", "9"]);
const recursive = run(`act ask:
    our get: () -> int
my inner(x: [ask] _) = catch x: ask::get(), k -> 10
my id x = x
my left(f, g: _ -> [_] _, x: [_] _, ready) =
    if ready: f g(x) else: right(f, g, x, true)
my right(f, g: _ -> [_] _, x: [_] _, ready) = left(f, g, x, ready)
right(id, inner, ask::get(), false)`);
assert.equal(recursive.error, null);
assert.deepEqual(recursive.roots, ["10"]);
const alternatives = run(`act a:
    our get: () -> int
act b:
    our get: () -> int
my ha(x:[a] _) = catch x: a::get(), k -> ha(k 4)
my hb(x:[b] _) = catch x: b::get(), k -> hb(k 5)
our h c = if c: ha else: hb
our use_it c d = h(c, if d: a::get() else: b::get())
my run c d = catch use_it c d:
    a::get(), k -> k 10
    b::get(), k -> k 20
(run true true,run true false,run false true,run false false)`);
assert.equal(alternatives.error, null);
assert.deepEqual(alternatives.types, [
    ["h", "bool -> 'a [_[a, 'e][b, 'e]] -> ['e] 'a"],
    ["use_it", "bool -> bool -> [a, b] int"],
]);
assert.deepEqual(alternatives.roots, ["(4, 20, 10, 5)"]);
const mixed = run(`act a:
    our get: () -> int
my ha(x:[a] _)=catch x: a::get(),k -> ha(k 4)
my id x=x
act sel:
    our pick: () -> bool
our h {on=true}=if on: ha else: id
our g ()=h(a::get(), on=sel::pick())
my outside(x:[a] _)=catch x: a::get(),k -> k 10
my both(x:[sel] _)=catch x: sel::pick(),k -> k true * 100 + k false
both (outside (g ()))`);
assert.equal(mixed.error, null);
assert.deepEqual(mixed.types, [
    ["h", "{on?: bool} -> 'a ['e[a, 'e]] -> ['e] 'a"],
    ["g", "() -> [a, sel] int"],
]);
assert.deepEqual(mixed.roots, ["410"]);
const reentered = run(`act a:
    our get: () -> int
my ha(x:[a] _) = catch x: a::get(), k -> ha(k 4)
my id x=x
my outside(x:[a] _) = catch x: a::get(), k -> outside(k 10)
act ask:
    our get: () -> int
    our stop: () -> int
my h (x:[ask] _) = catch x:
    ask::get(), k -> {my f=h(k 4); my n=f (a::get()); \\x -> n+x}
    ask::stop(), _ -> ha
our run c = h(({my n=ask::get(); my m=if c: ask::stop() else: 1; id}), 3)
(outside (run false), outside (run true))`);
assert.equal(reentered.error, null);
assert.deepEqual(reentered.types, [["run", "bool -> [a] int"]]);
assert.deepEqual(reentered.roots, ["(13, 7)"]);
const captured = run(`act log:
    our note: () -> int
act ask:
    our get: () -> int
my h (a:[ask] _) = catch a:
    ask::get(), k -> {my f=h(k 4); \\x -> f (x+2) + log::note()}
our run ()=h(({my n=ask::get()+ask::get(); \\x -> n+x}),3)
my outer (a:[log] _) = catch a: log::note(), k -> outer(k 10)+outer(k 20)
outer (run())`);
assert.equal(captured.error, null);
assert.deepEqual(captured.types, [["run", "() -> [log] int"]]);
assert.deepEqual(captured.roots, ["180"]);
const nested = "(".repeat(12) + "1" + ")".repeat(12);
assert.deepEqual(run(nested).roots, ["1"]);
const tooDeep = "(".repeat(2048) + "1" + ")".repeat(2048);
assert.equal(run(tooDeep).error.message, "Syntax");
assert.deepEqual(run("21 * 2").roots, ["42"]);
const typedCase = run(`pub choose n = case n:
    value: int -> value
    _ -> 0
choose 41`);
assert.equal(typedCase.error, null);
assert.deepEqual(typedCase.types, [["choose", "int -> int"]]);
assert.deepEqual(typedCase.roots, ["41"]);

const typedCaseEffects = run(`case {say 1; 41}:
    n: float if {say 2; n > 80.0} -> 87
    n -> n+1`);
assert.equal(typedCaseEffects.error, null);
assert.deepEqual(typedCaseEffects.roots, ["42"]);
assert.equal(typedCaseEffects.stdout, "1\n2\n");
assert.equal(run(`case 41:
    _ -> 0
    value: str -> 1`).error.message, "InconsistentTypes");

// Header lookup must be repeated after an edit, even for an unused function.
const signature = "// 編集 🦋\npub f (x: std::prelude::ref _ str) = x";
const originalSignature = run(signature);
assert.equal(originalSignature.error, null);
assert.deepEqual(originalSignature.types, [["f", "ref 'e str -> ref 'e str"]]);
const signatureStart = Buffer.byteLength(signature.slice(0, signature.indexOf("std::prelude")));
const signatureEdit = edit(signatureStart, signatureStart + "std::prelude".length, "absent");
const badSignature = signature.replace("std::prelude", "absent");
const freshSignature = JSON.parse(new Playground().run(badSignature));
assert.deepEqual(signatureEdit.error, freshSignature.error);
assert.equal(signatureEdit.error.message, 'Unknown("absent")');
assert.equal(Buffer.from(badSignature).subarray(signatureEdit.error.start, signatureEdit.error.end).toString(),
    "absent::ref _ str");
// A diagnostic does not replace the last valid editor snapshot.
assert.deepEqual(edit(signatureStart, signatureStart + "std::prelude".length, "std::prelude").types,
    originalSignature.types);

// A nested type name resolves at its declaration, including after a Wasm edit.
const nestedSignature = "// 編集 🦋\npub f (x: list (std::prelude::ref _ str)) = x";
const validNested = run(nestedSignature);
assert.equal(validNested.error, null);
assert.deepEqual(validNested.types, [["f", "list (ref 'e str) -> list (ref 'e str)"]]);
const nestedStart = Buffer.byteLength(nestedSignature.slice(0, nestedSignature.indexOf("std::prelude")));
const nestedEdit = edit(nestedStart, nestedStart + "std::prelude".length, "absent");
const nestedInvalid = nestedSignature.replace("std::prelude", "absent");
const freshNested = JSON.parse(new Playground().run(nestedInvalid));
assert.deepEqual(nestedEdit.error, freshNested.error);
assert.equal(nestedEdit.error.message, 'Unknown("absent")');
assert.equal(Buffer.from(nestedInvalid).subarray(nestedEdit.error.start, nestedEdit.error.end).toString(),
    "absent::ref _ str");
assert.deepEqual(edit(nestedStart, nestedStart + "std::prelude".length, "std::prelude").types,
    validNested.types);

// Import paths choose the same lexical module as qualified calls.
const localLibraryRoot = `mod std:
    pub mod data:
        pub mod list:
            pub first xs = 99
`;
const lexicalImports = run(localLibraryRoot + `use std::data::list::{first as get}
use std::data::list::*
mod front:
    pub use std::data::list::first as take
(std::data::list::first [7], get [7], first [7], front::take [7])`);
assert.equal(lexicalImports.error, null);
assert.deepEqual(lexicalImports.roots, ["(99, 99, 99, 99)"]);
const bundledImport = "use std::data::list::first as get\nget [7]";
assert.equal(run(localLibraryRoot.replace("pub first", "my first") + bundledImport).error.message,
    'Unknown("first")');
assert.equal(run(localLibraryRoot.replace("pub mod list", "my mod list") + bundledImport).error.message,
    'Unknown("list")');
assert.deepEqual(run(localLibraryRoot.replace("pub mod list", "mod list") + bundledImport).roots, ["99"]);
assert.deepEqual(run("mod unrelated:\n    pub marker = 1\n" + bundledImport).roots, ["opt::just 7"]);
assert.deepEqual(run(`mod std:
    pub mod control:
        pub mod flow:
            pub keep() = 77
use std::control::flow::*
keep()`).roots, ["77"]);
assert.deepEqual(run(`mod std:
    pub mod control:
        pub mod nondet:
            pub branch() = 37
use std::control::nondet::branch as choose
choose()`).roots, ["37"]);

// Selecting a local glob does not open the bundled parser.
const localParser = `mod std:
    pub mod text:
        pub mod parse:
            pub local() = 37
use std::text::parse::*
`;
assert.deepEqual(run(localParser + "local()").roots, ["37"]);
assert.equal(run(localParser + "word()").error.message, 'Unknown("word")');
assert.deepEqual(run("use std::text::parse::*\nour parse_word() = word()\n37").roots, ["37"]);

// An unrelated struct must not determine whether a module path is checked.
const localTypePath = "// 編集 🦋\nmod a:\n    pub value = 1\npub read (x: list (int)) = x";
const localTypeChecked = run(localTypePath);
assert.equal(localTypeChecked.error, null);
const localTypeStart = Buffer.byteLength(localTypePath.slice(0, localTypePath.lastIndexOf("int")));
const missingLocalType = localTypePath.replace("list (int)", "list (a::ghost)");
const localTypeEdit = edit(localTypeStart, localTypeStart + "int".length, "a::ghost");
assert.deepEqual(localTypeEdit.error, JSON.parse(new Playground().run(missingLocalType)).error);
assert.equal(localTypeEdit.error.message, 'Unknown("ghost")');
assert.ok(Buffer.from(missingLocalType).subarray(localTypeEdit.error.start, localTypeEdit.error.end)
    .toString().endsWith("ghost"));
assert.deepEqual(edit(localTypeStart, localTypeStart + "int".length, "int").types, localTypeChecked.types);

// The standard var module has a closed export surface; unused headers are checked too.
const exportedReference = "// 編集 🦋\npub f (x: list (std::control::var::ref _ str)) = x";
const referenceControl = run(exportedReference);
assert.equal(referenceControl.error, null);
assert.deepEqual(referenceControl.types, [["f", "list (ref 'e str) -> list (ref 'e str)"]]);
const refStart = Buffer.byteLength(exportedReference.slice(0, exportedReference.lastIndexOf("ref")));
const removedType = exportedReference.replace("var::ref", "var::ref_update");
const removedEdit = edit(refStart, refStart + "ref".length, "ref_update");
assert.deepEqual(removedEdit.error, JSON.parse(new Playground().run(removedType)).error);
assert.equal(removedEdit.error.message, 'Unknown("ref_update")');
assert.ok(Buffer.from(removedType).subarray(removedEdit.error.start, removedEdit.error.end)
    .toString().endsWith("ref_update"));
assert.deepEqual(edit(refStart, refStart + "ref".length, "ref").types, referenceControl.types);

// A dormant read still resolves its sigil against the checked lexical scope.
const inferredFloatReference = run(String.raw`pub example(flag: bool) = {
    my $r = {say "init"; 9007199254740993}
    my &alias = &r
    my before = $r.show
    if flag: &alias = {say "write"; 2.5}
    (before, $r)
}
example(false)
example(true)`);
assert.equal(inferredFloatReference.error, null);
assert.deepEqual(inferredFloatReference.roots, ['("9007199254740992.0", 9007199254740992.0)', '("9007199254740992.0", 2.5)']);
assert.equal(inferredFloatReference.stdout, "init\ninit\nwrite\n");

const dormantReference = "// 編集 🦋\nmy $x = 7\nour dormant() = &x\n7";
const dormantValid = run(dormantReference);
assert.equal(dormantValid.error, null);
const dormantStart = Buffer.byteLength(dormantReference.slice(0, dormantReference.lastIndexOf("&x")));
const dormantInvalid = dormantReference.replace("&x", "&ghost");
const dormantEdited = edit(dormantStart, dormantStart + "&x".length, "&ghost");
assert.deepEqual(dormantEdited.error, JSON.parse(new Playground().run(dormantInvalid)).error);
assert.equal(dormantEdited.error.message, 'Unknown("$ghost")');
assert.equal(Buffer.from(dormantInvalid).subarray(dormantEdited.error.start, dormantEdited.error.end)
    .toString(), "&ghost");
// A rejected edit does not replace the last successfully compiled source.
const dormantRestored = edit(dormantStart, dormantStart + "&x".length, "&x");
assert.equal(dormantRestored.error, null);
assert.deepEqual(dormantRestored.types, dormantValid.types);
assert.deepEqual(dormantRestored.roots, dormantValid.roots);

// An unused assignment checks its target, but does not evaluate its value.
const dormantAssignment = "// 編集 🦋\nour put() = {my $x = 7; &x = {say 8; 9}; $x}\n7";
const assignmentGood = run(dormantAssignment);
assert.equal(assignmentGood.error, null);
assert.deepEqual(assignmentGood.roots, ["7"]);
assert.equal(assignmentGood.stdout, "");
const targetStart = Buffer.byteLength(dormantAssignment.slice(0, dormantAssignment.indexOf("&x")));
const assignmentBad = dormantAssignment.replace("&x", "&missing");
const assignmentEdit = edit(targetStart, targetStart + "&x".length, "&missing");
const assignmentFresh = JSON.parse(new Playground().run(assignmentBad));
assert.deepEqual(assignmentEdit.error, assignmentFresh.error);
assert.equal(assignmentEdit.error.message, 'Unknown("$missing")');
assert.equal(assignmentEdit.error.start, targetStart);
assert.equal(assignmentEdit.error.end, targetStart + "&missing".length);
assert.equal(assignmentEdit.stdout, "");
const assignmentRestored = edit(targetStart, targetStart + "&x".length, "&x");
assert.equal(assignmentRestored.error, null);
assert.deepEqual(assignmentRestored.types, assignmentGood.types);
assert.deepEqual(assignmentRestored.roots, assignmentGood.roots);
const assignmentCalled = run(dormantAssignment.replace(/\n7$/, "\nput()"));
assert.deepEqual(assignmentCalled.roots, ["9"]);
assert.equal(assignmentCalled.stdout, "8\n");

// A direct computation input of a dormant lambda still has its written permission.
const lambdaHandlerSource = String.raw`// 編集 🦋
act ask:
    our get: () -> int
act report:
    our get: () -> int
my hidden = \(a: [ask] int) -> catch a: ask::get(), k -> k 7
7`;
const lambdaHandlerGood = run(lambdaHandlerSource);
assert.equal(lambdaHandlerGood.error, null);
assert.deepEqual(lambdaHandlerGood.roots, ["7"]);
const permissionStart = Buffer.byteLength(lambdaHandlerSource.slice(0, lambdaHandlerSource.indexOf("[ask]")));
const wrongPermission = lambdaHandlerSource.replace("[ask]", "[report]");
const lambdaHandlerEdited = edit(permissionStart, permissionStart + "[ask]".length, "[report]");
const lambdaHandlerFresh = JSON.parse(new Playground().run(wrongPermission));
assert.deepEqual(lambdaHandlerEdited.error, lambdaHandlerFresh.error);
assert.equal(lambdaHandlerEdited.error.message, "InvalidHandler");
assert.equal(
    Buffer.from(wrongPermission).subarray(lambdaHandlerEdited.error.start, lambdaHandlerEdited.error.end)
        .toString().trim(),
    "ask::get()",
);
const lambdaHandlerRestored = edit(permissionStart, permissionStart + "[ask]".length, "[ask]");
assert.equal(lambdaHandlerRestored.error, null);
assert.deepEqual(lambdaHandlerRestored.types, lambdaHandlerGood.types);
assert.deepEqual(lambdaHandlerRestored.roots, lambdaHandlerGood.roots);

// A named function's nested direct catch follows the same permission rule.
const namedHandlerSource = `// 編集 🦋
act ask:
    our get: () -> int
act report:
    our get: () -> int
our handle(a: [ask] int) = {my pad = 1; catch (a): ask::get(), k -> k 7}
ask::get() | handle`;
const namedHandlerGood = run(namedHandlerSource);
assert.equal(namedHandlerGood.error, null);
assert.deepEqual(namedHandlerGood.roots, ["7"]);
const namedHandlerPermission = Buffer.byteLength(namedHandlerSource.slice(0, namedHandlerSource.indexOf("[ask]")));
const namedHandlerDenied = namedHandlerSource.replace("[ask]", "[report]");
const namedHandlerEdit = edit(namedHandlerPermission, namedHandlerPermission + "[ask]".length, "[report]");
assert.deepEqual(namedHandlerEdit.error, JSON.parse(new Playground().run(namedHandlerDenied)).error);
assert.equal(namedHandlerEdit.error.message, "InvalidHandler");
assert.equal(
    Buffer.from(namedHandlerDenied).subarray(namedHandlerEdit.error.start, namedHandlerEdit.error.end)
        .toString().trim(),
    "ask::get()",
);
const namedHandlerRestored = edit(namedHandlerPermission, namedHandlerPermission + "[ask]".length, "[ask]");
assert.equal(namedHandlerRestored.error, null);
assert.deepEqual(namedHandlerRestored.types, namedHandlerGood.types);
assert.deepEqual(namedHandlerRestored.roots, namedHandlerGood.roots);

const lexicalReferenceAnnotation = read("../../../crates/yu-core/tests/fixtures/lexical-reference-annotation.yu").toString("utf8");
const lexicalReferenceResult = run(lexicalReferenceAnnotation);
assert.equal(lexicalReferenceResult.error, null);
assert.equal(lexicalReferenceResult.stdout, "local\nstart\n");
for (const scope of [
    "struct ref 'e 'a { own: 'a }",
    "mod foreign:\n    pub struct ref 'e 'a { own: 'a }\nuse foreign::ref",
]) {
    const source = scope + '\nmy $s = "x"\nmy actual: ref _ str = &s\nsay 3';
    const bad = run(source);
    assert.notEqual(bad.error, null, source);
    assert.equal(bad.stdout, "", source);
}

const referenceCenter = `type label = str
pub read (r: std::prelude::ref 'e (label)) = r.get()
{my $buffer = "start"; my r: std::prelude::ref _ ((label)) = &buffer; read r}`;
const canonicalReference = run(referenceCenter);
assert.equal(canonicalReference.error, null);
assert.deepEqual(canonicalReference.types, [["read", "ref 'e str -> ['e] str"]]);
assert.deepEqual(canonicalReference.roots, ['"start"']);
assert.equal(run(referenceCenter.replace('"start"', "7")).error.message, "InconsistentTypes");
assert.ok(run(referenceCenter.replaceAll("std::prelude::ref", "absent::ref")).error);

// An alias updates the same numeric center; converting a narrower right-hand
// side must not replay its effects or change the public result type.
const localNumericWrite = `pub sample() = {
    my $x:float = 1.5
    my &alias = &x
    say "before"
    &alias = {say "write"; 2}
    say "after"
    $x
}
sample()`;
for (const value of ["2.0", "2"]) {
    const result = run(localNumericWrite.replace("; 2}", `; ${value}}`));
    assert.equal(result.error, null);
    assert.deepEqual(result.types, [["sample", "() -> [out] float"]]);
    assert.deepEqual(result.roots, ["2.0"]);
    assert.equal(result.stdout, "before\nwrite\nafter\n");
}
const inferredNumericSource = localNumericWrite.replace("$x:float", "$x");
const inferredNumeric = run(inferredNumericSource);
assert.equal(inferredNumeric.error, null);
assert.deepEqual(inferredNumeric.types, [["sample", "() -> [out] float"]]);
assert.deepEqual(inferredNumeric.roots, ["2.0"]);
assert.equal(inferredNumeric.stdout, "before\nwrite\nafter\n");
const inferredNumericSnapshot = run(`{my $r = 1/2; my before = $r; &r = 2; (before, $r)}`);
assert.equal(inferredNumericSnapshot.error, null);
assert.deepEqual(inferredNumericSnapshot.roots, ["(1/2, 2/1)"]);
const nonNumeric = run(inferredNumericSource.replace("; 2}", "; false}"));
assert.equal(nonNumeric.error.message, "InconsistentTypes");
assert.equal(nonNumeric.stdout, "");
const wrongNumericWrite = run(localNumericWrite.replace("; 2}", "; false}"));
assert.equal(wrongNumericWrite.error.message, "InconsistentTypes");
assert.equal(wrongNumericWrite.stdout, "");

// The module prepass must not evaluate either reference sigil as a literal.
const referenceInitializers = `my $state = 1
my before = $state
my location = &state
&state = 42
(before, location.get())`;
const referenceRead = run(referenceInitializers);
assert.equal(referenceRead.error, null);
assert.deepEqual(referenceRead.roots, ["()", "(1, 42)"]);
const nextValue = referenceInitializers.indexOf("42");
const referenceEdit = JSON.parse(playground.run_edit(nextValue, nextValue + 2, "17"));
const referenceFresh = JSON.parse(new Playground().run(referenceInitializers.replace("42", "17")));
assert.equal(referenceEdit.error, null);
assert.deepEqual(referenceEdit.roots, ["()", "(1, 17)"]);
assert.deepEqual(referenceEdit.roots, referenceFresh.roots);
assert.deepEqual(referenceEdit.types, referenceFresh.types);
assert.equal(referenceEdit.stdout, referenceFresh.stdout);

const orderedRead = run("my before = $state\nmy $state = 1\nbefore");
const orderedStart = "my before = ".length;
assert.equal(orderedRead.error.message, 'BeforeInitialization("$state")');
assert.equal(orderedRead.error.start, orderedStart);
assert.equal(orderedRead.error.end, orderedStart + "$state".length);

const abortingReference = run(`pub go() = {
    my $r = {say "before"; builtin::abort "initializer stopped"}
    my &alias = &r
    &alias = {say "after"; 1}
    $alias
}
go()`);
assert.equal(abortingReference.error.message, "initializer stopped");
assert.equal(abortingReference.error.start, null);
assert.equal(abortingReference.stdout, "before\n");
const returningReference = run(`pub go() = sub:
    my $r = return 7
    say "after"
    $r
go()`);
assert.equal(returningReference.error, null);
assert.deepEqual(returningReference.roots, ["7"]);
assert.equal(returningReference.stdout, "");

// Each reinstallation captures a new handler payload. Writing it to a float
// location converts the value already evaluated by the right-hand side.
const capturedNumericWrite = String.raw`act feed:
    our push: int -> float
my one ()=1.0
our h(f,x:[feed] _)=catch x:
    feed::push n, k -> {my y=n+2; h((\_ -> {my $r:float=0.5; &r={say y; y}; $r}),k (f ()))}
our sample n=h(one,feed::push(n)*10000+feed::push(n+1)*100+feed::push(n+2))
sample 4`;
const capturedNumeric = run(capturedNumericWrite);
assert.equal(capturedNumeric.error, null);
assert.deepEqual(capturedNumeric.types.at(-1), ["sample", "int -> [out] float"]);
assert.deepEqual(capturedNumeric.roots, ["10607.0"]);
assert.equal(capturedNumeric.stdout, "6\n7\n");
const wrongCapture = run(capturedNumericWrite.replace("my y=n+2", "my y=n==2"));
assert.equal(wrongCapture.error.message, "InconsistentTypes");
assert.equal(wrongCapture.stdout, "");

// A written generic argument fixes the selected field in declaration-slot
// order. The alias sees the RHS's update without changing the old snapshot.
const concreteRecordWrite = `struct row 'a 'b {target:'b, untouched:'a, shared:'b}
pub revise (p:row int float) = {
    my $r = p
    my &alias = &r
    my before = $r
    &alias.target = {say "rhs"; &r.untouched = 10; 2}
    (before.target, before.untouched, $r.target, $r.untouched, $r.shared)
}
revise (row {target:1.5, untouched:9, shared:4.5})`;
for (const numericRhs of ["2.0", "2"]) {
    const revised = run(concreteRecordWrite.replace("; 2}", `; ${numericRhs}}`));
    assert.equal(revised.error, null);
    assert.deepEqual(revised.types,
        [["revise", "row(int, float) -> [out] (float, int, float, int, float)"]]);
    assert.deepEqual(revised.roots, ["(1.5, 9, 2.0, 10, 4.5)"]);
    assert.equal(revised.stdout, "rhs\n");
}
const wrongConcreteRecordWrite = `struct pt 'a {x:'a,y:int}
pub dormant(p:pt int) = {my $r=p; &r.x = false; $r}`;
const dormantRecordWrite = run(wrongConcreteRecordWrite);
assert.equal(dormantRecordWrite.error.message, "InconsistentTypes");
assert.equal(dormantRecordWrite.stdout, "");
const expectedRecordArg = wrongConcreteRecordWrite.indexOf("pt int") + "pt ".length;
const actualRecordOperand = wrongConcreteRecordWrite.indexOf("false");
assert.deepEqual(dormantRecordWrite.error.related.map(({role, ty, start, end}) =>
    [role, ty, start, end]), [
    ["expected", "int", expectedRecordArg, expectedRecordArg + "int".length],
    ["actual", "bool", actualRecordOperand, actualRecordOperand + "false".length],
]);

// A declared cast does not change the subtype check of a writable field.
for (const operand of ["false", "same false"]) {
    const withCast = `cast(x:bool): float = 7.0
my same x = x
${wrongConcreteRecordWrite.replace("pt int", "pt float").replace("false", operand)}`;
    assert.equal(run(withCast).error.message, "InconsistentTypes");
}

const structuralRecordWrite = `type measure = float
type reading = {x:measure,y:int}
pub revise(p:{a:reading}) = {
    my $r = p
    my &alias = &r
    my before = $r
    &alias.a.x = {say "rhs"; &r.a.y = 5; 2}
    (before.a.x,before.a.y,$r.a.x,$r.a.y)
}
revise({a:{x:1.5,y:0},})`;
const revisedStructuralRecord = run(structuralRecordWrite);
assert.equal(revisedStructuralRecord.error, null);
assert.deepEqual(revisedStructuralRecord.roots, ["(1.5, 0, 2.0, 5)"]);
assert.equal(revisedStructuralRecord.stdout, "rhs\n");
const topLevelStructuralWrite = `type reading={x:float,y:int}
my $p:{a:reading}={a:{x:1.5,y:1},}
my $q:{a:reading}={a:{x:3.5,y:2},}
my $choose=true
my &r = if $choose: &p else: &q
&r.a.x={say "rhs"; &p.a.y=5; 2}
($p.a.x,$p.a.y,$q.a.x,$q.a.y)`;
const selectedStructuralWrite = run(topLevelStructuralWrite);
assert.equal(selectedStructuralWrite.error, null);
assert.deepEqual(selectedStructuralWrite.roots, ["()", "(2.0, 5, 3.5, 2)"]);
assert.equal(selectedStructuralWrite.stdout, "rhs\n");
assert.equal(run(topLevelStructuralWrite.replace("; 2}", "; false}")).error.message, "InconsistentTypes");
const rootRatWrite = run("my $r:{x:rat,y:int}={x:1/2,y:0}\n&r.x=2\n($r.x,$r.y)");
assert.equal(rootRatWrite.error, null);
assert.deepEqual(rootRatWrite.roots, ["()", "(2/1, 0)"]);
const wrongStructuralWrite = `pub bad(p:{a:{x:float,y:int}})={my $r=p; &r.a.x=false; $r.a.x}
42`;
const dormantStructuralWrite = run(wrongStructuralWrite);
assert.equal(dormantStructuralWrite.error.message, "InconsistentTypes");
const structuralFieldAnnotation = wrongStructuralWrite.indexOf("float");
const structuralOperand = wrongStructuralWrite.indexOf("false");
assert.deepEqual(dormantStructuralWrite.error.related.map(({role, ty, start, end}) =>
    [role, ty, start, end]), [
    ["expected", "float", structuralFieldAnnotation, structuralFieldAnnotation + "float".length],
    ["actual", "bool", structuralOperand, structuralOperand + "false".length],
]);
for (const shape of ["{a?:{x:float,y:int}}", "{a:{x?:float,y:int}}"]) {
    const optionalWrite = `pub bad(p:${shape})={my $r=p; &r.a.x=2.0; $r}`;
    assert.equal(run(optionalWrite + "\n42").error.message, "InconsistentTypes");
    assert.equal(run(optionalWrite + "\nbad({a:{x:1.5,y:0},})").error.message, "InconsistentTypes");
}

const referenceConstructor = `pub make (): ref _ str = REFERENCE {run: \\f -> {f "made"; ()}}
make().get()`;
const unqualifiedConstructor = run(referenceConstructor.replace("REFERENCE", "ref"));
assert.equal(unqualifiedConstructor.error, null);
assert.deepEqual(unqualifiedConstructor.roots, ['"made"']);
for (const constructor of ["std::prelude::ref", "std::control::var::ref"]) {
    const source = referenceConstructor.replace("REFERENCE", constructor);
    const qualifiedConstructor = run(source);
    assert.equal(qualifiedConstructor.error, null);
    assert.deepEqual(qualifiedConstructor.types, unqualifiedConstructor.types);
    assert.deepEqual(qualifiedConstructor.roots, unqualifiedConstructor.roots);
    const invalid = source.replace('"made"', "7");
    const start = Buffer.byteLength(source.slice(0, source.indexOf('"made"')));
    const changed = edit(start, start + '"made"'.length, "7");
    assert.deepEqual(changed.error, JSON.parse(new Playground().run(invalid)).error);
    assert.equal(changed.error.message, "InconsistentTypes");
    // Rejected edits leave the last successful source intact.
    const restored = edit(start, start + '"made"'.length, '"made"');
    assert.equal(restored.error, null);
    assert.deepEqual(restored.types, unqualifiedConstructor.types);
    assert.deepEqual(restored.roots, unqualifiedConstructor.roots);
}
assert.ok(run(referenceConstructor.replace("REFERENCE", "absent::ref")).error);

const namedReferenceSource = 'use std::prelude::{ref as rtype}\n'
    + referenceConstructor.replace("ref _ str", "rtype _ str").replace("REFERENCE", "rtype");
const namedReferenceCold = run(namedReferenceSource);
assert.equal(namedReferenceCold.error, null);
assert.deepEqual(namedReferenceCold.types, unqualifiedConstructor.types);
assert.deepEqual(namedReferenceCold.roots, unqualifiedConstructor.roots);
const namedReferenceLiteral = '"made"';
const namedReferenceAt = Buffer.byteLength(
    namedReferenceSource.slice(0, namedReferenceSource.indexOf(namedReferenceLiteral)),
);
const namedReferenceEnd = namedReferenceAt + Buffer.byteLength(namedReferenceLiteral);
const namedReferenceRejected = edit(namedReferenceAt, namedReferenceEnd, "7");
const namedReferenceFresh = JSON.parse(
    new Playground().run(namedReferenceSource.replace(namedReferenceLiteral, "7")),
);
assert.equal(namedReferenceRejected.error.message, "InconsistentTypes");
assert.deepEqual(namedReferenceRejected.error, namedReferenceFresh.error);
// The rejected edit did not replace the original literal.
const namedReferenceRestored = edit(namedReferenceAt, namedReferenceEnd, namedReferenceLiteral);
assert.equal(namedReferenceRestored.error, null);
assert.deepEqual(namedReferenceRestored.types, namedReferenceCold.types);
assert.deepEqual(namedReferenceRestored.roots, namedReferenceCold.roots);

const referenceImplBody = `role Measure 'a:
    our a.score: int
impl bool: Measure:
    our b.score = {my $s = 7; my r: std::prelude::ref _ int = &s; r.get()}
true.score`;
const referenceImplGood = run(referenceImplBody);
assert.equal(referenceImplGood.error, null);
assert.deepEqual(referenceImplGood.roots, ["7"]);
const shadowedReferenceModule = "mod std:\n    pub mod prelude:\n        pub marker = 1\n";
const shadowedReferenceEdit = edit(0, 0, shadowedReferenceModule);
const shadowedReferenceSource = shadowedReferenceModule + referenceImplBody;
const shadowedReferenceFresh = JSON.parse(new Playground().run(shadowedReferenceSource));
assert.deepEqual(shadowedReferenceEdit.error, shadowedReferenceFresh.error);
assert.match(shadowedReferenceEdit.error.message, /Unknown\("ref"\)/);
assert.equal(shadowedReferenceSource.slice(
    shadowedReferenceEdit.error.start, shadowedReferenceEdit.error.end,
).replace(/^::/, ""), "ref");
const referenceImplRestored = edit(0, 0, "");
assert.equal(referenceImplRestored.error, null);
assert.deepEqual(referenceImplRestored.types, referenceImplGood.types);
assert.deepEqual(referenceImplRestored.roots, referenceImplGood.roots);
const localReferenceImpl = shadowedReferenceModule.replace("pub marker = 1", "pub struct ref { own: int }")
    + referenceImplBody.replace(
        "my $s = 7; my r: std::prelude::ref _ int = &s; r.get()",
        "my r: std::prelude::ref = std::prelude::ref {own: 7}; r.own",
    );
const localReference = run(localReferenceImpl);
assert.equal(localReference.error, null);
assert.deepEqual(localReference.roots, ["7"]);

const standardMemberBody = "pub f() = std::data::list::map [1,2] (\\x -> x + 1)";
for (const suffix of ["", "\n[7]", "\nf()"]) {
    const valid = standardMemberBody + suffix;
    const knownStandardMember = run(valid);
    assert.equal(knownStandardMember.error, null);
    const memberAt = valid.indexOf("::map") + 2;
    const unknownStandardMember = edit(memberAt, memberAt + 3, "not_exported");
    const invalid = valid.replace("::map", "::not_exported");
    const unknownStandardFresh = JSON.parse(new Playground().run(invalid));
    assert.deepEqual(unknownStandardMember.error, unknownStandardFresh.error);
    assert.match(unknownStandardMember.error.message, /Unknown\("not_exported"\)/);
    assert.equal(invalid.slice(unknownStandardMember.error.start,
        unknownStandardMember.error.end).replace(/^::/, ""), "not_exported");
    const restoredStandardMember = run(valid);
    assert.equal(restoredStandardMember.error, null);
    assert.deepEqual(restoredStandardMember.types, knownStandardMember.types);
    assert.deepEqual(restoredStandardMember.roots, knownStandardMember.roots);
}
const localStandardPath = run("mod std:\n    pub mod data:\n        pub mod list:\n            pub not_exported() = 7\npub f() = std::data::list::not_exported()\nf()");
assert.equal(localStandardPath.error, null);
assert.deepEqual(localStandardPath.roots, ["7"]);

const closedTupleReference = '{my $cell = (7,"s"); my r: std::prelude::ref _ (int,str) = &cell; my a = r; a.update(\\v -> (v.0+1,"t")); (r.get(),$cell)}';
const closedTupleResult = run(closedTupleReference);
assert.equal(closedTupleResult.error, null);
assert.deepEqual(closedTupleResult.roots, ['((8, "t"), (8, "t"))']);
const floatTupleStorage = '{my $c=(7.0,"s"); my r: ref _ (float,str) = &c; r.get()}';
assert.deepEqual(run(floatTupleStorage).roots, ['(7.0, "s")']);
assert.equal(run(floatTupleStorage.replace('7.0', '7')).error.message, "InconsistentTypes");
const customFloatTuple = '{my r: ref _ (float,str) = ref {run: \\f -> {f (7,"s"); ()}}; r.get()}';
assert.deepEqual(run(customFloatTuple).roots, ['(7.0, "s")']);
const closedSingletonReference = '{my $cell = ("s",); my r: ref _ (str,) = &cell; r.get()}';
assert.deepEqual(run(closedSingletonReference).roots, ['("s",)']);
for (const source of [
    closedTupleReference.replace('(7,"s")', '(7,"s",true)'),
    closedTupleReference.replace('(v.0+1,"t")', '(v.0+1,"t",true)'),
]) {
    assert.equal(run(source).error.message, "Arity");
}
assert.equal(run(closedTupleReference.replace('v.0+1', 'false')).error.message, "InconsistentTypes");

const referenceRowCaller = `pub keep(r: ref _ str): [out] REF = {say "seen"; r}
{my $b = "start"; keep(&b).get()}`;
for (const name of ["ref", "std::prelude::ref", "std::control::var::ref"]) {
    for (const ty of [`${name} _ str`, `(${name} _ str)`]) {
        const result = run(referenceRowCaller.replace("REF", ty));
        assert.equal(result.error, null);
        assert.deepEqual(result.types, [["keep", "ref 'e str -> [out] ref 'e str"]]);
        assert.deepEqual(result.roots, ['"start"']);
        assert.equal(result.stdout, "seen\n");
    }
}
const referenceRowCustom = `act ask:
    our get: () -> str
pub make(): [out] REF = {say "seen"; ref {run: \\f -> {f (ask::get()); ()}}}
pub observe() = make().get()
catch observe(): ask::get(), k -> k "start"`;
for (const ty of ["ref _ str", "(ref _ str)"]) {
    const result = run(referenceRowCustom.replace("REF", ty));
    assert.equal(result.error, null);
    assert.deepEqual(result.types, [
        ["make", "() -> [out] ref '[ask] str"], ["observe", "() -> [ask, out] str"],
    ]);
    assert.deepEqual(result.roots, ['"start"']);
    assert.equal(result.stdout, "seen\n");
    const caller = referenceRowCaller.replace("REF", ty);
    for (const [source, bad] of [
        [caller.replace("[out]", "[]"), "[]"],
        [caller.replace("r: ref _ str", "r: ref _ int").replace('"start"', "42"), '{say "seen"; r}'],
        [referenceRowCustom.replace("REF", ty).replace("f (ask::get())", "f 42"),
            '{say "seen"; ref {run: \\f -> {f 42; ()}}}'],
    ]) {
        const error = run(source).error;
        assert.equal(error.message, "InconsistentTypes");
        assert.equal(Buffer.from(source).subarray(error.start, error.end).toString().trim(), bad);
    }
}
for (const ty of ["absent::ref _ str", "(absent::ref _ str)"]) {
    const source = referenceRowCaller.replace("REF", ty);
    const error = run(source).error;
    assert.equal(error.message, 'Unknown("absent")');
    assert.ok(Buffer.from(source).subarray(error.start, error.end).toString().includes("absent::ref"));
}

const openLocalRef = `{my $buffer = ("start",); my r: REF _ _ = &buffer; r.get()}`;
for (const head of ["ref", "std::control::var::ref", "std::prelude::ref"]) {
    const tuple = run(openLocalRef.replace("REF", head));
    assert.equal(tuple.error, null);
    assert.deepEqual(tuple.roots, ['("start",)']);
    const custom = run(`act ask:
    our get: () -> str
pub observe() = {my r: ${head} _ _ = ref {run: \\f -> {f (ask::get()); ()}}; r.get()}
catch observe(): ask::get(), k -> k "start"`);
    assert.equal(custom.error, null);
    assert.deepEqual(custom.types, [["observe", "() -> [ask] str"]]);
    assert.deepEqual(custom.roots, ['"start"']);
    for (const source of [
        `{my r: ${head} _ _ = 0; r}`,
        `pub get(c: bool) = {my $cell = 7; my r: ${head} _ _ = if c: &cell else: 0; r.get()}
get(true)`,
    ]) {
        assert.equal(run(source).error?.message, "InconsistentTypes");
    }
}
assert.equal(run(openLocalRef.replace("REF", "absent::ref")).error?.message, 'Unknown("absent")');

const selectCustomReference = `pub observe(flag: bool) = {
    my $flag = flag
    my a: ref _ int = ref {run: \\f -> {say 1; f 7; say 90; ()}}
    my b: ref _ int = ref {run: \\f -> {say 2; f 8; say 91; ()}}
    my chosen = if $flag: ({say 11; a}) else: ({say 22; b})
    say 100
    &flag = if flag: false else: true
    chosen.get()
}
(observe true, observe false)`;
const selectedReference = run(selectCustomReference);
assert.equal(selectedReference.error, null);
assert.deepEqual(selectedReference.types, [["observe", "bool -> [out] int"]]);
assert.deepEqual(selectedReference.roots, ["(7, 8)"]);
assert.equal(selectedReference.stdout, "11\n100\n1\n22\n100\n2\n");

const selectMixedReference = String.raw`pub observe(flag: bool) = {
    my $cell = 7
    my b: ref _ int = ref {run: \f -> {say 20; f 8; say 21; ()}}
    my r = if flag: &cell else: b
    my before = r.get()
    r.update(\v -> v+1)
    (before,$cell)
}
(observe true, observe false)`;
const mixedReference = run(selectMixedReference);
assert.equal(mixedReference.error, null);
assert.deepEqual(mixedReference.roots, ["((7, 8), (8, 7))"]);
assert.equal(mixedReference.stdout, "20\n20\n21\n");

// The function in a fresh cell is a value, not a reusable let template.
const callbackCell = `my loud() = {say "loud"; 1}
my silent() = 2
pub select(c:bool) =
    my $r = loud
    if c: &r = silent
    $r()
pub deferred(): [] int = {my $r = loud; 7}
(select true, select false, deferred())`;
const cellEvaluation = run(callbackCell);
assert.equal(cellEvaluation.error, null);
assert.deepEqual(cellEvaluation.types, [
    ["select", "bool -> [out] int"],
    ["deferred", "() -> int"],
]);
assert.deepEqual(cellEvaluation.roots, ["(2, 1, 7)"]);
assert.equal(cellEvaluation.stdout, "loud\n");
assert.equal(run(callbackCell.replace("pub select(c:bool) =", "pub select(c:bool): [] int ="))
    .error.message, "InconsistentTypes");
assert.equal(run("my zero() = 0\npub bad(): bool = {my $r = zero; $r()}")
    .error.message, "InconsistentTypes");

const groupedAlias = `type length = ((meters))
type meters = (int)
type answer = (())
act ping:
    our ask: answer -> answer
pub twice (x: length): meters = x + x
pub send() = ping::ask()
twice 21
catch send():
    ping::ask(), k -> k ()
    x -> x`;
const aliasedGroups = run(groupedAlias);
assert.equal(aliasedGroups.error, null);
assert.deepEqual(aliasedGroups.types, [["twice", "int -> int"], ["send", "() -> [ping] ()"]]);
assert.deepEqual(aliasedGroups.roots, ["42", "()"]);
assert.ok(run(groupedAlias.replace("meters = (int)", "meters = (int,)")).error);

const transparentRecordAlias = `type field = payload
pub type payload = RHS
type measure = int
type outer = {child:field,tag:int}
pub keep (p:field): payload = p
pub announce (p:outer): [out] outer = {say "seen"; p}
pub reported = announce {child:{value:42,extra:100},tag:8,hidden:9}
my {child:{value:fixed=0},tag} = reported
my {value:missing=7} = keep({})
my local:payload = {value:9,}
my {value:bound=0} = local
my {value:cast=0} = ({value:11,} as payload)
(fixed,tag,missing,bound,cast)`;
for (const shape of ["{value?:measure}", "(({value?:measure}))"]) {
    const result = run(transparentRecordAlias.replace("RHS", shape));
    assert.equal(result.error, null);
    assert.deepEqual(result.types, [
        ["keep", "{value?: int} -> {value?: int}"],
        ["announce", "{child: {value?: int}, tag: int} -> [out] {child: {value?: int}, tag: int}"],
        ["reported", "{child: {value?: int}, tag: int}"],
    ]);
    assert.deepEqual(result.roots, ["(42, 8, 7, 9, 11)"]);
    assert.equal(result.stdout, "seen\n");
}
for (const [suffix, message, at] of [
    ["say payload", 'Unknown("payload")', "payload"],
    ["my p:payload = {value:true,}\n0", "InconsistentTypes", "{value:true,}"],
    ['pub wrong(): [] payload = {say "seen"; {value:7,}}\n0', "InconsistentTypes", "[]"],
]) {
    const source = "type payload = {value?:int}\n" + suffix;
    const error = run(source).error;
    assert.equal(error.message, message);
    assert.equal(Buffer.from(source).subarray(error.start, error.end).toString().trim(), at);
}
assert.ok(run("type first = {item:second}\ntype second = first\n0").error);
const malformedAlias = "type outer = {field:inner}\ntype inner = {value:int,value:int}\n0";
const malformedAliasError = run(malformedAlias).error;
assert.equal(malformedAliasError.message, 'Duplicate("value")');
assert.equal(malformedAliasError.start, malformedAlias.lastIndexOf("value:int"));
assert.equal(malformedAliasError.end, malformedAliasError.start + "value:int".length);

const directRecordWithList = `type item = int
pub carry(p:{values:list (item)}): [out] {values:list (item)} = {say "seen"; p}
(carry {values:[42],}).values[0]`;
const aliasedRecordWithList = directRecordWithList
    .replace("type item = int", "type item = int\ntype payload = (({values:list (item)}))")
    .replace("p:{values:list (item)}", "p:payload")
    .replace("[out] {values:list (item)}", "[out] payload");
for (const source of [directRecordWithList, aliasedRecordWithList]) {
    const result = run(source);
    assert.equal(result.error, null);
    assert.deepEqual(result.types, [
        ["carry", "{values: list int} -> [out] {values: list int}"],
    ]);
    assert.deepEqual(result.roots, ["42"]);
    assert.equal(result.stdout, "seen\n");
}
const nestedAliasDeclaration = run("type bad = {values:list (list int)}\n0");
assert.equal(nestedAliasDeclaration.error, null);
assert.deepEqual(nestedAliasDeclaration.roots, ["0"]);
assert.equal(nestedAliasDeclaration.stdout, "");
for (const original of [directRecordWithList, aliasedRecordWithList]) {
    const source = original
        .replaceAll("list (item)", "list (list (item))")
        .replace("values:[42]", "values:[[42]]")
        .replace(".values[0]", ".values[0][0]");
    const result = run(source);
    assert.equal(result.error, null);
    assert.deepEqual(result.types, [
        ["carry", "{values: list (list int)} -> [out] {values: list (list int)}"],
    ]);
    assert.deepEqual(result.roots, ["42"]);
    assert.equal(result.stdout, "seen\n");
}

const groupedColumns = `type item = int
DECLpub keep(p:SHAPE): [out] SHAPE = {say "seen"; p}
my source = {child:{n:7,hidden:8},empty:{hidden:9,},pair:(13,"ok"),unit:(),xs:[12]}
pub value = keep source
my {x:n=3} = value
(value.child.n, value.empty, value.pair, value.unit, value.xs[0], n)`;
const plainColumns = "{child:{n:int},empty:{},pair:(int,str),unit:(),xs:list (item),x?:item}";
const parenthesizedColumns = "{child:({n:(int)}),empty:({}),pair:((int,str)),unit:(()),xs:(list (item)),x?:((item))}";
const columnType = "{child: {n: int}, empty: {}, pair: (int, str), unit: (), x?: int, xs: list int}";
for (const shape of [plainColumns, parenthesizedColumns]) {
    for (const named of [false, true]) {
        const source = groupedColumns
            .replace("DECL", named ? `type payload = ${shape}\n` : "")
            .replaceAll("SHAPE", named ? "payload" : shape);
        const result = run(source);
        assert.equal(result.error, null);
        assert.deepEqual(result.types, [
            ["keep", `${columnType} -> [out] ${columnType}`],
            ["value", columnType],
        ]);
        assert.deepEqual(result.roots, ['(7, {}, (13, "ok"), (), 12, 3)']);
        assert.equal(result.stdout, "seen\n");
    }
}
for (const [source, message, at] of [
    ["my r:{x:((int))}={x:(42,),}\nr", "InconsistentTypes", "{x:(42,),}"],
    ["act carrier:\n    our take: (int, (int)) -> int\n0", "Unsupported(ParenthesizedTypeGroup)", "(int)"],
    ["act carrier:\n    our take: () -> (int, (int))\n0", "Unsupported(ParenthesizedTypeGroup)", "(int)"],
]) {
    const error = run(source).error;
    assert.equal(error.message, message);
    assert.equal(Buffer.from(source).subarray(error.start, error.end).toString(), at);
}

const groupedNestedAliasDeclaration = run("type invalid = {xs:(list (list int))}\n0");
assert.equal(groupedNestedAliasDeclaration.error, null);
assert.deepEqual(groupedNestedAliasDeclaration.roots, ["0"]);
assert.equal(groupedNestedAliasDeclaration.stdout, "");
const groupedNestedAlias = run("type payload = {xs:(list (list int))}\nmy p:payload={xs:[[42]],}\np.xs[0][0]");
assert.equal(groupedNestedAlias.error, null);
assert.deepEqual(groupedNestedAlias.roots, ["42"]);
assert.equal(groupedNestedAlias.stdout, "");

const singletonValueColumn = `type payload = {child:{one:((int,))},maybe?:(list int,)}
pub pass(p:payload): [out] payload = {say "passed"; p}
pub value = pass {child:{one:(42,),extra:99},extra:100}
my {maybe:fallback=([8],)} = value
(value.child, value.child.one.0, fallback)`;
const singleColumnType = "{child: {one: (int,)}, maybe?: (list int,)}";
const singleColumn = run(singletonValueColumn);
assert.equal(singleColumn.error, null);
assert.deepEqual(singleColumn.types, [
    ["pass", `${singleColumnType} -> [out] ${singleColumnType}`],
    ["value", singleColumnType],
]);
assert.deepEqual(singleColumn.roots, ["({one: (42,)}, 42, ([8],))"]);
assert.equal(singleColumn.stdout, "passed\n");
for (const [value, message] of [
    ["42", "InconsistentTypes"], ["()", "InconsistentTypes"], ["(42,43)", "Arity"],
]) {
    const usage = `pass {one:${value},}`;
    const error = run(`pub pass(p:{one:((int,))}):{one:(int,)}=p\n${usage}`).error;
    assert.equal(error.message, message);
}
for (const source of [
    "act carrier:\n    our take: (int, (int,)) -> int\n0",
    "act carrier:\n    our take: () -> (int, (int,))\n0",
]) {
    const error = run(source).error;
    assert.equal(error.message, "Unsupported(ParenthesizedTypeGroup)");
    assert.equal(Buffer.from(source).subarray(error.start, error.end).toString(), "(int,)");
}

const arrayFieldSource = `type item=int
type payload={data:(array (item))}
pub read(p:payload):payload=p
my xs:array int=[41,42]
read({data:xs,}).data[1]`;
const arrayField = run(arrayFieldSource);
assert.equal(arrayField.error, null);
assert.deepEqual(arrayField.types, [["read", "{data: array int} -> {data: array int}"]]);
assert.deepEqual(arrayField.roots, ["42"]);
const arrayFieldProducer = arrayFieldSource.indexOf("array int");
const badArrayField = arrayFieldSource.replace("array int", "list int");
const editedArrayField = JSON.parse(playground.run_edit(arrayFieldProducer, arrayFieldProducer + 5, "list"));
const freshArrayField = JSON.parse(new Playground().run(badArrayField));
assert.equal(freshArrayField.error.message, "InconsistentTypes");
assert.deepEqual(editedArrayField.error, freshArrayField.error);

const optionalArrayField = run(`pub pass(p:{data?:array int}):{data?:array int}=p
pub pick(p:{data?:array int}) =
    case p:
        {data} -> data[0]
        _ -> 0
(pick(pass({})),pick(pass({data:[41,42],})))`);
assert.equal(optionalArrayField.error, null);
assert.deepEqual(optionalArrayField.roots, ["(0, 41)"]);
assert.deepEqual(run("pub read(p:(array int,int))=(p.0[1],p.1)\nread(([41,42],5))").roots, ["(42, 5)"]);

const returnedListField = `pub hide(p:{data:array int}):{data:list int}=p
pub demand(p:{data:array int})=p.data[1]
my xs:array int=[41,42]
demand(hide({data:xs,}))`;
assert.equal(run(returnedListField).error.message, "InconsistentTypes");
for (const [wrapper, args] of [
    ["pub wrap(p)=hide(p)", "{data:[41,42],}"],
    ["pub wrap(b:bool,p,q)=if b: hide(p) else: hide(q)", "true,{data:[41,42],},{data:[5,6],}"],
]) {
    const source = `pub hide(p):{data:list int}=p
${wrapper}
pub demand(a:array int)=a[1]
demand(wrap(${args}).data)`;
    assert.equal(run(source).error.message, "InconsistentTypes");
}
const returnedListFieldRead = returnedListField.replace(
    "demand(hide({data:xs,}))",
    "pub read(p:{data:list int})=p.data[1]\n(read(hide({data:xs,})),demand({data:xs,}))",
);
assert.equal(run(returnedListFieldRead).error, null);
assert.deepEqual(run(returnedListFieldRead).roots, ["(42, 42)"]);

const mixedListField = `pub hide(p):{data:(list int)}=p
pub wrap(b:bool,p,q)=if b: hide(p) else: q
pub array_item(a:array int)=a[1]
my xs:array int=[41,42]
my ys:array int=[5,6]
`;
assert.equal(run(mixedListField + "array_item(wrap(true,{data:xs,},{data:ys,}).data)").error.message, "InconsistentTypes");
const mixedListReads = run(mixedListField + `my left=wrap(true,{data:xs,},{data:ys,})
my right=wrap(false,{data:xs,},{data:ys,})
(left.data[1],right.data[1],array_item(xs),array_item(ys))`);
assert.equal(mixedListReads.error, null);
assert.deepEqual(mixedListReads.roots, ["(42, 6, 42, 6)"]);

for (const head of ["list", "array"]) {
    const record = `{data?: ${head} int}`;
    const source = `pub pass(p:${record}):${record}=p
pub wrap(p:${record})=pass(p)
pub pick(p:${record}) =
    case p:
        {data} -> data[0]
        _ -> 0
(pick(wrap({})),pick(wrap({data:[41,42],})))`;
    const result = run(source);
    assert.equal(result.error, null);
    assert.deepEqual(result.types, [
        ["pass", `${record} -> ${record}`],
        ["wrap", `${record} -> ${record}`],
        ["pick", `${record} -> int`],
    ]);
    assert.deepEqual(result.roots, ["(0, 41)"]);
}

const crossedTupleCoverage = `pub classify(a:bool,b:bool) = case (a,b):
    (true,true)|(false,false) -> 1
    (true,false)|(false,true) -> 2
(classify(true,false),classify(false,false))`;
const crossedTuple = run(crossedTupleCoverage);
assert.equal(crossedTuple.error, null);
assert.deepEqual(crossedTuple.types, [["classify", "bool -> bool -> int"]]);
assert.deepEqual(crossedTuple.roots, ["(2, 1)"]);
const guardedTuple = crossedTupleCoverage.replace("(false,false) -> 1", "(false,false) if true -> 1");
assert.equal(run(guardedTuple).error?.message, "NonExhaustiveCase");

// A strict product neither adds a result alternative nor evaluates past return.
for (const product of [
    "(return 7, {say 88; 9})",
    "{first: return 7, second: {say 88; 9}}",
    "[return 7, {say 88; 9}]",
]) {
    const strictExit = run(`pub sample() = sub:
    say 1
    ${product}
sample()`);
    assert.equal(strictExit.error, null);
    assert.deepEqual(strictExit.types, [["sample", "() -> [out] int"]]);
    assert.deepEqual(strictExit.roots, ["7"]);
    assert.equal(strictExit.stdout, "1\n");
}
assert.equal(run(`pub sample() = sub:
    (return 7, true + 2)
sample()`).error?.message, "InconsistentTypes");

const forwardChoiceSource = `pub pick(flag:bool) = sub:
    my a = if flag:
        say 11
        1
    else:
        say 22
        5
    (return a, {say 99; 9})
(pick true, pick false)`;
const forwardChoice = run(forwardChoiceSource);
assert.equal(forwardChoice.error, null);
assert.deepEqual(forwardChoice.types, [["pick", "bool -> [out] int"]]);
assert.deepEqual(forwardChoice.roots, ["(1, 5)"]);
assert.equal(forwardChoice.stdout, "11\n22\n");
assert.equal(run(forwardChoiceSource.replace("{say 99; 9}", "true + 2")).error?.message, "InconsistentTypes");

const exhaustiveExit = run(`pub pick(flag:bool) = sub:
    say 8
    ((if flag: return 1 else: return 5), {say 99; 9})
(pick true, pick false)`);
assert.equal(exhaustiveExit.error, null);
assert.deepEqual(exhaustiveExit.types, [["pick", "bool -> [out] int"]]);
assert.deepEqual(exhaustiveExit.roots, ["(1, 5)"]);
assert.equal(exhaustiveExit.stdout, "8\n8\n");

const caseExit = run(`pub pick(n:int) = sub:
    say 8
    ((case n: 0 -> return 1, 1 -> return 2, _ -> return 5), {say 99; 9})
(pick 0, pick 1, pick 2)`);
assert.equal(caseExit.error, null);
assert.deepEqual(caseExit.types, [["pick", "int -> [out] int"]]);
assert.deepEqual(caseExit.roots, ["(1, 2, 5)"]);
assert.equal(caseExit.stdout, "8\n8\n8\n");

const tupleCaseExit = run(`pub pick(n:int) = sub:
    say 8
    ((case (n,0): (0,_) -> return 1, _ -> return 5), {say 99; 9})
(pick 0, pick 2)`);
assert.equal(tupleCaseExit.error, null);
assert.deepEqual(tupleCaseExit.types, [["pick", "int -> [out] int"]]);
assert.deepEqual(tupleCaseExit.roots, ["(1, 5)"]);
assert.equal(tupleCaseExit.stdout, "8\n8\n");

const recordCaseExit = run(`pub pick(n:int) = sub:
    say 8
    ((case {x: n, y: 0}: {x: 0, y: _} -> return 1, _ -> return 5), {say 99; 9})
(pick 0, pick 2)`);
assert.equal(recordCaseExit.error, null);
assert.deepEqual(recordCaseExit.types, [["pick", "int -> [out] int"]]);
assert.deepEqual(recordCaseExit.roots, ["(1, 5)"]);
assert.equal(recordCaseExit.stdout, "8\n8\n");

for (const literal of ["[]", "[1]", "[1, 2]", "[1.0, 2.0]"]) {
    const packExit = run(`sub:
    say 8
    (return ${literal}, {say 99; 9})`);
    assert.equal(packExit.error, null);
    assert.deepEqual(packExit.roots, [literal]);
    assert.equal(packExit.stdout, "8\n");
}
for (const [body, expected] of [
    ["(return ([[n]]), {say 99; 9})", "([[0]], [[2]])"],
    ["my rows = [[n]]\n    (return rows, {say 99; 9})", "([[0]], [[2]])"],
    ["(return ([[n], [7, 8]]), {say 99; 9})", "([[0], [7, 8]], [[2], [7, 8]])"],
    ["(return ([[7, 8], [n], [9]]), {say 99; 9})", "([[7, 8], [0], [9]], [[7, 8], [2], [9]])"],
    ["((if n == 0: return ([[n], [7]]) else: return ([[8]])), {say 99; 9})", "([[0], [7]], [[8]])"],
]) {
    const nested = run("pub pick(n:int) = sub:\n    " + body + "\n(pick 0, pick 2)");
    assert.equal(nested.error, null, body);
    assert.deepEqual(nested.types, [["pick", "int -> [out] array (array int)"]]);
    assert.deepEqual(nested.roots, [expected]);
    assert.equal(nested.stdout, "");
}
assert.equal(run("pub pick(n:int) = sub:\n    (return ([[n]]), true+2)\npick 2").error?.message, "InconsistentTypes");
const selectedArraySource = "pub pick(n:int) = sub:\n    (return (if n == 0: [1] else: [2, 3]), {say 99; 9})\n(pick 0, pick 2)";
const selectedArrayReturn = run(selectedArraySource);
assert.equal(selectedArrayReturn.error, null);
assert.deepEqual(selectedArrayReturn.types, [["pick", "int -> [out] array int"]]);
assert.deepEqual(selectedArrayReturn.roots, ["([1], [2, 3])"]);
assert.equal(selectedArrayReturn.stdout, "");
const arrayArmEffects = run(selectedArraySource.replace("n == 0: [1] else: [2, 3]", "n == 0: ({say 10; [1]}) else: ({say 20; [2, 3]})"));
assert.equal(arrayArmEffects.error, null);
assert.deepEqual(arrayArmEffects.roots, ["([1], [2, 3])"]);
assert.equal(arrayArmEffects.stdout, "10\n20\n");
assert.equal(run(selectedArraySource.replace("{say 99; 9}", "true+2")).error?.message, "InconsistentTypes");

const selectedRangeSpread = run(`my f x = {say x; x}
pub collect(flag:bool): array int = [f 0, ..(if flag: (f(1)..f(2)) else: (f(3)..f(4))), f 9]
(collect true, collect false)`);
assert.equal(selectedRangeSpread.error, null);
assert.deepEqual(selectedRangeSpread.types, [["collect", "bool -> [out] array int"]]);
assert.deepEqual(selectedRangeSpread.roots, ["([0, 1, 2, 9], [0, 3, 4, 9])"]);
assert.equal(selectedRangeSpread.stdout, "0\n1\n2\n9\n0\n3\n4\n9\n");

const packFallback = run(`pub pick(xs:list int) = sub:
    ((case xs: [] -> return [1], ys -> return ys), {say 99; 9})
(pick [], pick [4])`);
assert.equal(packFallback.error, null);
assert.deepEqual(packFallback.types, [["pick", "list int -> [out] list int"]]);
assert.deepEqual(packFallback.roots, ["([1], [4])"]);
assert.equal(packFallback.stdout, "");

const listReturn = run(`pub pick(xs:list int) = sub:
    say 8
    (return xs, {say 99; 9})
my flag = 2 < 1
my xs = if flag: [] else: [4]
(pick xs, pick [])`);
assert.equal(listReturn.error, null);
assert.deepEqual(listReturn.types, [["pick", "list int -> [out] list int"]]);
assert.deepEqual(listReturn.roots, ["([4], [])"]);
assert.equal(listReturn.stdout, "8\n8\n");

const listCaseExit = run(`pub pick(xs:list int) = sub:
    say 8
    ((case xs: [] -> return 1, _ -> return 5), {say 99; 9})
(pick [], pick [4])`);
assert.equal(listCaseExit.error, null);
assert.deepEqual(listCaseExit.types, [["pick", "list int -> [out] int"]]);
assert.deepEqual(listCaseExit.roots, ["(1, 5)"]);
assert.equal(listCaseExit.stdout, "8\n8\n");


const booleanCaseExit = run('pub pick(b:bool) = sub:\n    ((case b: true if ({say 8; false}) -> return 3, true -> return 1, false -> return 5), {say 99; 9})\n(pick true, pick false)');
assert.equal(booleanCaseExit.error, null);
assert.deepEqual(booleanCaseExit.types, [["pick", "bool -> [out] int"]]);
assert.deepEqual(booleanCaseExit.roots, ["(1, 5)"]);
assert.equal(booleanCaseExit.stdout, "8\n");

const sameCallback = run(String.raw`pub go(n:int, f) = if n == 0: f() else:
    go(n - 1, if ({say n; n == 1}): f else: f)
go(3, \() -> 7)`);
assert.equal(sameCallback.error, null);
assert.deepEqual(sameCallback.types, [["go", "int -> (() -> ['e] 'a) -> ['e, out] 'a"]]);
assert.deepEqual(sameCallback.roots, ["7"]);
assert.equal(sameCallback.stdout, "3\n2\n1\n");

const inlineRecursiveWrapper = run(String.raw`pub go(n: int, f: () -> int): int = if n == 0: f() else:
    my unused = { say: n; n }
    go(n - 1, \() -> f() * 10 + n)
go(3, \() -> 7)`);
assert.equal(inlineRecursiveWrapper.error, null);
assert.deepEqual(inlineRecursiveWrapper.roots, ["7321"]);
assert.equal(inlineRecursiveWrapper.stdout, "3\n2\n1\n");

const computedRecursiveCapture = run(String.raw`pub go(n: int, f: () -> int): int = if n == 0: f() else:
    my saved = { say: n; n + 1 }
    my wrap() = f() * 10 + saved
    go(n - 1, wrap)
(go(3, \() -> 7), go(2, \() -> 4))`);
assert.equal(computedRecursiveCapture.error, null);
assert.deepEqual(computedRecursiveCapture.types, [["go", "int -> (() -> ['e] int) -> ['e, out] int"]]);
assert.deepEqual(computedRecursiveCapture.roots, ["(7432, 432)"]);
assert.equal(computedRecursiveCapture.stdout, "3\n2\n1\n2\n1\n");

// A bare return sends the same unit to the same sub as return ().
const unitReturn = `pub first() = sub:
    RETURN
    say "wrong"
    ()
pub braced() = sub: {
    RETURN
    say "wrong"
    ()
}
pub deep(): int = sub:
    return
        42
(first(),braced(),deep())`;
for (const spelling of ["return", "return ()", "return()"]) {
    const result = run(unitReturn.replaceAll("RETURN", spelling));
    assert.equal(result.error, null);
    assert.deepEqual(result.types, [
        ["first", "() -> [out] ()"],
        ["braced", "() -> [out] ()"],
        ["deep", "() -> int"],
    ]);
    assert.deepEqual(result.roots, ["((), (), 42)"]);
    assert.equal(result.stdout, "");
}
const armExit = `pub pick(n:int) = sub:
    case n:
        0 if true -> EXIT
        1 -> (EXIT)
        _ -> ()
    say "fallthrough"
    ()
(pick(0),pick(1),pick(2))`;
for (const exit of ["return", "return ()"]) {
    const result = run(armExit.replaceAll("EXIT", exit));
    assert.equal(result.error, null);
    assert.deepEqual(result.types, [["pick", "int -> [out] ()"]]);
    assert.deepEqual(result.roots, ["((), (), ())"]);
    assert.equal(result.stdout, "fallthrough\n");
}
for (const exit of ["return", "return ()", "(return)"]) {
    for (const condition of ["true", "false"]) {
        const result = run(`sub: { if ${condition}: ${exit} else: (); say "after"; () }`);
        assert.equal(result.error, null);
        assert.deepEqual(result.roots, ["()"]);
        assert.equal(result.stdout, condition === "true" ? "" : "after\n");
    }
}
for (const prefix of ["", "type meter = int\n"]) {
    const [bareExit, ...explicitExits] = ["return", "return ()", "return()"]
        .map((source) => run(prefix + source).error);
    assert.ok(bareExit.message.startsWith("Unhandled("));
    assert.equal(bareExit.start, prefix.length);
    assert.equal(bareExit.end, prefix.length + 6);
    for (const explicitExit of explicitExits) {
        assert.equal(bareExit.message, explicitExit.message);
        assert.equal(bareExit.start, explicitExit.start);
        assert.equal(bareExit.end, explicitExit.end);
    }
}
for (const [source, root, stdout] of [
    ["my return = 42\ntype meter = int\nreturn", "42", ""],
    ["my return(x:int) = x+1\nmy local = return\nlocal(42)", "43", ""],
    ["mod utility:\n    pub return(x:int) = x+1\nutility::return(42)", "43", ""],
    ["my return(x:int) = x+1\nsub: return(42)", "42", ""],
    ["mod utility:\n    pub struct return {}\n    pub value() = return\nutility::value()", "return { }", ""],
    ["sub: return(42) + 1", "43", ""],
    ["sub: return(42,)", "(42,)", ""],
    ["sub: return(1,2)", "(1, 2)", ""],
    ['sub: return{say "yes"; 42}', "42", "yes\n"],
]) {
    const result = run(source);
    assert.equal(result.error, null);
    assert.deepEqual(result.roots, [root]);
    assert.equal(result.stdout, stdout);
}
assert.equal(run("sub: return: 42").error.message, 'Unknown("return")');
for (const source of [
    "pub f(return:int):int = return\nf 42",
    "my f x = {my return = x+1; return}\nf 41",
]) {
    const result = run(source);
    assert.equal(result.error, null);
    assert.deepEqual(result.roots, ["42"]);
}
for (const body of ["my f x = return", "my f x = g x\nmy g x = return"]) {
    const ready = run(body + "\nmy return = 40+2\nf 0");
    assert.equal(ready.error, null);
    assert.deepEqual(ready.roots, ["42"]);
    const unready = run(body + "\nf 0\nmy return = 40+2").error;
    assert.equal(unready.message, 'BeforeInitialization("return")');
    assert.equal(unready.start, body.indexOf("return"));
    assert.equal(unready.end, unready.start + 6);
}


const emptyRecordAnnotations = `pub width(p:SHAPE): SHAPE = p
pub nested(p:{child:SHAPE}): {child:SHAPE} = p
pub effectful(): [out] SHAPE = {say "seen"; {extra:7,}}
my local:SHAPE = {extra:9,}
(width {extra:42,}, nested {child:{extra:21,},}, local, ({extra:11,} as SHAPE), effectful())`;
for (const [prefix, shape] of [["", "{}"], ["type empty_view = (({}))\n", "empty_view"]]) {
    const result = run(prefix + emptyRecordAnnotations.replaceAll("SHAPE", shape));
    assert.equal(result.error, null);
    assert.deepEqual(result.types, [
        ["width", "{} -> {}"],
        ["nested", "{child: {}} -> {child: {}}"],
        ["effectful", "() -> [out] {}"],
    ]);
    assert.deepEqual(result.roots, ["({}, {child: {}}, {}, {}, {})"]);
    assert.equal(result.stdout, "seen\n");
    for (const [form, site] of [
        ["pub width(p:SHAPE):SHAPE=p\nwidth ()", "width ()"],
        ["pub unit_only(p: ()): () = p\nunit_only {}", "unit_only {}"],
        ["pub narrowed():SHAPE={extra:1,}\n(narrowed()).extra", "(narrowed()).extra"],
        ['pub bad(): [] SHAPE = {say "seen"; {extra:7,}}\n0', "[]"],
    ]) {
        const source = prefix + form.replaceAll("SHAPE", shape);
        const error = run(source).error;
        assert.equal(error.message, "InconsistentTypes");
        assert.equal(Buffer.from(source).subarray(error.start, error.end).toString().trim(), site);
    }
}
for (const [source, spelling, kind] of [
    ["act carrier:\n    our take: (int, {}) -> int\n0", "{}", "NamedRecordType"],
    ["act carrier:\n    our take: () -> (int, {})\n0", "{}", "NamedRecordType"],
    ["type empty_view = {}\nact carrier:\n    our take: (int, empty_view) -> int\n0", "empty_view", "TypeExpression"],
    ["type empty_view = {}\ntype wrapper = {child:empty_view}\nact carrier:\n    our take: () -> (int, wrapper)\n0", "wrapper", "TypeExpression"],
    ["type payload = {value:int}\nact carrier:\n    our take: (int, payload) -> int\n0", "payload", "TypeExpression"],
]) {
    const error = run(source).error;
    assert.equal(error.message, `Unsupported(${kind})`);
    assert.equal(error.start, source.lastIndexOf(spelling));
    assert.equal(error.end, error.start + spelling.length);
}

const groupedEnumPayload = `pub enum item 'a = vacant | wrap ('a)
pub struct holder {choice:item int}
pub make(n:int) = holder {choice:item::wrap n}
pub get(h:holder) = case h.choice:
    item::wrap n -> n
    item::vacant -> 0
pub text() = case item::wrap "kept":
    item::wrap s -> s
    item::vacant -> ""
(get (make 42), text())`;
const groupedEnum = run(groupedEnumPayload);
assert.equal(groupedEnum.error, null);
assert.deepEqual(groupedEnum.types, [
    ["make", "int -> holder"], ["get", "holder -> int"], ["text", "() -> str"],
]);
assert.deepEqual(groupedEnum.roots, ['(42, "kept")']);
const bareEnum = run(groupedEnumPayload.replace("wrap ('a)", "wrap 'a"));
assert.deepEqual(bareEnum.types, groupedEnum.types);
assert.deepEqual(bareEnum.roots, groupedEnum.roots);
const unknownEnumParameter = run("enum item 'a = wrap ('b)").error;
assert.equal(unknownEnumParameter.message, `Unknown("'b")`);
assert.equal(unknownEnumParameter.start, 21);
assert.equal(unknownEnumParameter.end, 23);
assert.ok(run("enum item 'a = wrap (('a,))").error);

const groupedList = "pub f (x: list ((int))): list (int) = x\nf [42]";
const groupedResult = run(groupedList);
assert.equal(groupedResult.error, null);
assert.deepEqual(groupedResult.types, [["f", "list int -> list int"]]);
assert.deepEqual(groupedResult.roots, ["[42]"]);
assert.equal(run(groupedList.replace("[42]", "[true]")).error.message, "InconsistentTypes");
const groupedOpenList = run(`pub keep (x: list (('a))) = x
pub holes (x: list ((_))) (y: list (_)) = (x,y)
keep ["a"]
holes [42] ["b"]`);
assert.equal(groupedOpenList.error, null);
assert.deepEqual(groupedOpenList.types, [
    ["keep", "list 'a -> list 'a"],
    ["holes", "list 'a -> list 'b -> (list 'a, list 'b)"],
]);
assert.deepEqual(groupedOpenList.roots, ['["a"]', '([42], ["b"])']);
const singletonList = run("pub f (x: list (int,)) = x\nf [(42,)]");
assert.equal(singletonList.error, null);
assert.deepEqual(singletonList.types, [["f", "list (int,) -> list (int,)"]]);
assert.deepEqual(singletonList.roots, ["[(42,)]"]);

for (const module of ["std::time", "std::text::bytes", "std::data::list"]) {
    const missing = `// 編集 🦋\npub f (x: list (${module}::ghost)) = x`;
    const invalid = run(missing);
    assert.equal(invalid.error.message, 'Unknown("ghost")');
    assert.equal(Buffer.from(missing).subarray(invalid.error.start, invalid.error.end).toString(), "::ghost");
}
for (const [owner, leaf] of [["std::time", "instant"], ["std::text::bytes", "bytes"]]) {
    const member = `${owner}::${leaf}`;
    const source = `// 編集 🦋\npub f (x: ${member}) = x`;
    const good = run(source);
    assert.equal(good.error, null);
    assert.deepEqual(good.types, [["f", `${member} -> ${member}`]]);
    const start = Buffer.byteLength(source.slice(0, source.lastIndexOf(leaf)));
    const broken = Buffer.from(source).subarray(0, start).toString() + "ghost" +
        Buffer.from(source).subarray(start + leaf.length).toString();
    const fresh = JSON.parse(new Playground().run(broken));
    const updated = edit(start, start + leaf.length, "ghost");
    assert.deepEqual(updated.error, fresh.error);
    assert.equal(updated.error.message, 'Unknown("ghost")');
    assert.equal(Buffer.from(broken).subarray(updated.error.start, updated.error.end).toString(), "::ghost");
    assert.deepEqual(edit(start, start + leaf.length, leaf).types, good.types);
}

const writtenRecordDeclarations = `pub view(b:bool): {child:{x?:int,y:int},marker:int} =
    if b: ({child:{x:1,y:8,hidden:20},marker:10,other:90}) else: ({child:{x:3,y:9,hidden:30},marker:11,other:91})
pub value = view true
pub alias = value
pub child = alias.child
pub forwarded() = {say "called"; alias}
pub own = {child:{x:7,y:8},marker:0}
pub carry (b:bool): ({x?:int,y:int},int) =
    ((if b: ({x:1,y:8,hidden:20}) else: ({x:3,y:9,hidden:30})),10)
pub tuple_value = carry false
pub tuple_child = tuple_value.0`;
const writtenRecord = run(`${writtenRecordDeclarations}
my {child:{x:a={say "unwanted";2},y}} = forwarded()
my {x:b={say "unwanted";2}} = tuple_child
(a,y,b)`);
assert.equal(writtenRecord.error, null);
assert.deepEqual(writtenRecord.types, [
    ["view", "bool -> {child: {x?: int, y: int}, marker: int}"],
    ["value", "{child: {x?: int, y: int}, marker: int}"],
    ["alias", "{child: {x?: int, y: int}, marker: int}"],
    ["child", "{x?: int, y: int}"],
    ["forwarded", "() -> [out] {child: {x?: int, y: int}, marker: int}"],
    ["own", "{child: {x: int, y: int}, marker: int}"],
    ["carry", "bool -> ({x?: int, y: int}, int)"],
    ["tuple_value", "({x?: int, y: int}, int)"],
    ["tuple_child", "{x?: int, y: int}"],
]);
assert.deepEqual(writtenRecord.roots, ["(1, 8, 3)"]);
assert.equal(writtenRecord.stdout, "called\n");
for (const [usage, cause, site] of [
    ["child.hidden", 'Unknown("hidden")', ".hidden"],
    ["value.other", 'Unknown("other")', ".other"],
    ["tuple_child.hidden", 'Unknown("hidden")', ".hidden"],
    ["child.x", "InconsistentTypes", ".x"],
    ["my {y=2}=child", "InconsistentTypes", "y=2"],
    ["my {x=2}=own.child", "InconsistentTypes", "x=2"],
]) {
    const source = `${writtenRecordDeclarations}\n${usage}`;
    const error = run(source).error;
    assert.equal(error.message, cause);
    assert.equal(Buffer.from(source).subarray(error.start, error.end).toString().trim(), site);
}

// Parentheses don't change the written record under a checked result row.
const bareRecordRow = `pub direct(): [out] {x:int} = {say "plain"; {x:7,extra:99}}
pub pick(b:bool): [out] {x?:int,y:int} =
    {say "seen"; if b: ({x:42,y:3,hidden:8}) else: ({y:4,hidden:9})}
my {x:a=2,y:m}=pick true
my {x:b=2,y:n}=pick false
(direct(),a,m,b,n)`;
const groupedRecordRow = bareRecordRow
    .replace("[out] {x:int}", "[out] ({x:int})")
    .replace("[out] {x?:int,y:int}", "[out] ({x?:int,y:int})");
for (const source of [bareRecordRow, groupedRecordRow]) {
    const result = run(source);
    assert.equal(result.error, null);
    assert.deepEqual(result.types, [
        ["direct", "() -> [out] {x: int}"],
        ["pick", "bool -> [out] {x?: int, y: int}"],
    ]);
    assert.deepEqual(result.roots, ["({x: 7}, 42, 3, 2, 4)"]);
    assert.equal(result.stdout, "seen\nseen\nplain\n");
}
for (const [row, body, usage, bad] of [
    ["[]", '{say "seen"; {x:42,}}', "", "[]"],
    ["[out]", '{say "seen"; {x:true,}}', "", '{say "seen"; {x:true,}}'],
    ["[out]", '{say "seen"; {x:42,extra:9}}', "\n(bad()).extra", "(bad()).extra"],
]) {
    for (const ty of ["{x:int}", "({x:int})"]) {
        const source = `pub bad(): ${row} ${ty} = ${body}${usage}`;
        const error = run(source).error;
        assert.equal(error.message, "InconsistentTypes");
        assert.equal(Buffer.from(source).subarray(error.start, error.end).toString().trim(), bad);
    }
}

// Structural projections evaluate one receiver before the written selectors.
const structuralProjection = `struct point {x:int,y:int} with:
    our p.add n = {say "method"; p.y+n}
    our p.hidden n = {say "method"; "hidden"}
my take() = {say "receiver"; point {x:2,y:3}}
pub picked() = take().(x, add({say "argument";4}))
pub renamed() = take().{first:x, first:hidden({say "argument";4})}
pub empty() = take().()
pub empty_record() = take().{}
(picked(), renamed(), empty(), empty_record())`;
const structuralProduct = run(structuralProjection);
assert.equal(structuralProduct.error, null);
assert.deepEqual(structuralProduct.types, [
    ["picked", "() -> [out] (int, int)"],
    ["renamed", "() -> [out] {first: int}"],
    ["empty", "() -> [out] ()"],
    ["empty_record", "() -> [out] {}"],
]);
assert.deepEqual(structuralProduct.roots, ["((2, 7), {first: 2}, (), {})"]);
assert.equal(structuralProduct.stdout,
    "receiver\nargument\nmethod\nreceiver\nargument\nmethod\nreceiver\nreceiver\n");
assert.equal(run("my p = {x:2,}\np.(missing,x)").error.message,
    run("my p = {x:2,}\n(p.missing,p.x)").error.message);
const projectedMissingSelector = "1.(missing,)";
const ordinaryMissingSelector = "1.missing";
const projectedMissingIssue = run(projectedMissingSelector).error;
const ordinaryMissingIssue = run(ordinaryMissingSelector).error;
assert.equal(projectedMissingIssue.message, ordinaryMissingIssue.message);
assert.equal(projectedMissingSelector.slice(projectedMissingIssue.start, projectedMissingIssue.end), "missing");
assert.equal(ordinaryMissingSelector.slice(ordinaryMissingIssue.start, ordinaryMissingIssue.end), ".missing");

// A dormant, explicitly typed selector may not acquire a nonexistent field.
// Check initial, edited and fresh images; a valid repair must execute again.
for (const body of ["p.(x,x)", "p.{first:x,second:x}"]) {
    const source = `// 編集 🦋\nstruct point {x:int}\npub pick(p:point)=${body}\nsay 42`;
    const engine = new Playground();
    const initial = JSON.parse(engine.run(source));
    assert.equal(initial.error, null);
    assert.equal(initial.stdout, "42\n");
    const at = Buffer.byteLength(source.slice(0, source.lastIndexOf("x")));
    const invalidSource = source.replace(/x([)}])\nsay 42$/, "missing$1\nsay 42");
    const invalid = JSON.parse(engine.run_edit(at, at + 1, "missing"));
    const fresh = run(invalidSource);
    assert.deepEqual(invalid.error, fresh.error);
    assert.equal(invalid.error.message, 'Unknown("missing")');
    assert.equal(invalid.error.start, at);
    assert.equal(invalid.error.end, at + "missing".length);
    assert.equal(invalid.stdout, "");
    assert.deepEqual(invalid.roots, []);
    // A compile error does not replace the last checked UTF-8 source.
    const repaired = JSON.parse(engine.run_edit(at, at + 1, "x"));
    assert.equal(repaired.error, null);
    assert.equal(repaired.stdout, initial.stdout);
    assert.deepEqual(repaired.types, initial.types);
}

// Module paths and imported constructor names are resolved at the written
// parameter, including when a function remains unused throughout editing.
for (const [prefix, type] of [
    ["mod m:\n    pub struct point {x:int}\n", "m::point"],
    ["mod m:\n    pub struct point {x:int}\nuse m::point as alias\n", "alias"],
]) {
    for (const [body, invalidBody, span] of [
        ["p.x", "p.missing", ".missing"],
        ["p.(x,x)", "p.(x,missing)", "missing"],
        ["p.{first:x,second:x}", "p.{first:x,second:missing}", "missing"],
    ]) {
        const source = `// 編集 🦋\n${prefix}pub pick(p:${type})=${body}\nsay 42`;
        const engine = new Playground();
        const initial = JSON.parse(engine.run(source));
        assert.equal(initial.error, null);
        assert.equal(initial.stdout, "42\n");
        const at = Buffer.byteLength(source.slice(0, source.lastIndexOf("x")));
        const invalidSource = source.replace(body, invalidBody);
        const invalid = JSON.parse(engine.run_edit(at, at + 1, "missing"));
        const fresh = run(invalidSource);
        assert.deepEqual(invalid.error, fresh.error);
        assert.equal(invalid.error.message, 'Unknown("missing")');
        const rangeStart = span.startsWith(".") ? at - 1 : at;
        assert.equal(invalid.error.start, rangeStart);
        assert.equal(invalid.error.end, at + "missing".length);
        assert.equal(invalid.stdout, "");
        assert.deepEqual(invalid.roots, []);
        // A compile error leaves the last successful source in place.
        const repaired = JSON.parse(engine.run_edit(at, at + 1, "x"));
        assert.equal(repaired.error, null);
        assert.equal(repaired.stdout, initial.stdout);
        assert.deepEqual(repaired.types, initial.types);
    }
}

const projectedCalls = run(String.raw`pub read() = {my $cell = "kept"; my r = &cell; r.(get(), get())}
pub apply_record() = {my r = {call:(\n -> n+1),item:7}; r.(item, call(5))}
(read(), apply_record())`);
assert.equal(projectedCalls.error, null);
assert.deepEqual(projectedCalls.types, [
    ["read", "() -> (str, str)"],
    ["apply_record", "() -> (int, int)"],
]);
assert.deepEqual(projectedCalls.roots, ['(("kept", "kept"), (7, 6))']);
for (const [source, kind] of [
    ["my p = {x:1,y:{a:2,}}\np.{first:x,..y}", "ProjectionRecordTail"],
    ["my $p = {x:1,y:2}\n&p.(x,y) = (8,9)\n$p.x", "OperatorChain"],
    ["my $p = {x:1,y:2}\n&p.{x,y} = {x:8,y:9}\n$p.x", "OperatorChain"],
]) {
    assert.equal(run(source).error.message, `Unsupported(${kind})`);
}

// Qualification keeps both the scalar and open list representations.
for (const annotation of ["int", "((int))", "_", "'a"]) {
    const source = `pub f (x: list ${annotation}) = x\nf [1]`;
    const short = run(source);
    const qualified = run(source.replace("list ", "std::data::list::list "));
    assert.equal(qualified.error, null);
    assert.deepEqual(qualified.types, short.types);
    assert.deepEqual(qualified.roots, ["[1]"]);
    if (annotation.includes("int")) {
        const wrong = source.replace("list ", "std::data::list::list ").replace("f [1]", "f [true]");
        assert.equal(run(wrong).error.message, "InconsistentTypes");
    }
}
// A public value keeps its ordinary call behavior but is not a type.
const nominalType = "pub f (x: std::time::instant) = x.epoch_nanos";
assert.deepEqual(run(nominalType).types, [["f", "std::time::instant -> int"]]);
const typeLeaf = nominalType.indexOf("instant");
const wrongNamespace = edit(typeLeaf, typeLeaf + "instant".length, "nanos");
assert.equal(wrongNamespace.error.message, 'Unknown("nanos")');
assert.deepEqual(
    wrongNamespace.error,
    JSON.parse(new Playground().run(nominalType.replace("instant", "nanos"))).error,
);
assert.deepEqual(run("(std::time::nanos 42).nanos").roots, ["42"]);

const optAnnotation = "pub f (x: std::data::opt::opt int): std::data::opt::opt int = x\nf (opt::just 42)\nf opt::nil";
const scopedAlias = run(`type meters = int
mod one:
    pub keep (x:meters): meters = x
mod two:
    type meters = bool
    pub keep (x:meters): meters = x
(one::keep 42, two::keep true)`);
assert.equal(scopedAlias.error, null);
assert.deepEqual(scopedAlias.types, [
    ["one::keep", "int -> int"],
    ["two::keep", "bool -> bool"],
]);
assert.deepEqual(scopedAlias.roots, ["(42, true)"]);
assert.ok(run(`mod child:
    type hidden = int
    pub sample = false
my d: hidden = 42
d`).error);

const directScalarRangeAlias = `type range=int
pub keep(value:range):range=value
keep 42`;
const scalarAlias = run(directScalarRangeAlias);
assert.equal(scalarAlias.error, null);
assert.deepEqual(scalarAlias.types, [["keep", "int -> int"]]);
assert.deepEqual(scalarAlias.roots, ["42"]);
assert.equal(
    run(directScalarRangeAlias.replace("keep 42", "keep (1..3)")).error?.message,
    "InconsistentTypes",
);
const builtinRangeColumn = run(`type range=int
type fields={span:range}
pub keep(value:fields):fields=value
(keep {span:1..3,}).span`);
assert.equal(builtinRangeColumn.error, null);
assert.deepEqual(builtinRangeColumn.roots, ["range::within (bound::included 1, bound::included 3)"]);

const aliasedOperation = run(`mod unused:
    pub k = 0
type meters = int
act some:
    our send: meters -> meters
catch some::send 42:
    some::send x, k -> k x
    v -> v`);
assert.equal(aliasedOperation.error, null);
assert.deepEqual(aliasedOperation.roots, ["42"]);

const hiddenAlias = `mod child:
    type hidden = int
    pub value = 0
pub dormant (x:hidden) = x
0`;
const invisibleAlias = run(hiddenAlias).error;
assert.equal(invisibleAlias.message, 'Unknown("hidden")');
assert.equal(invisibleAlias.start, hiddenAlias.lastIndexOf("hidden"));
assert.equal(invisibleAlias.end, invisibleAlias.start + "hidden".length);

const annotatedOpt = run(optAnnotation);
assert.equal(annotatedOpt.error, null);
assert.deepEqual(annotatedOpt.types, [["f", "opt int -> opt int"]]);
assert.deepEqual(annotatedOpt.roots, ["opt::just 42", "opt::nil"]);
assert.equal(run(optAnnotation.replace("just 42", "just true")).error.message, "InconsistentTypes");

const qualifiedStr = 'pub f (x: std::text::str::str): std::text::str::str = x\nf "a"';
const strResult = run(qualifiedStr);
assert.equal(strResult.error, null);
assert.deepEqual(strResult.types, [["f", "str -> str"]]);
assert.deepEqual(strResult.roots, ['"a"']);
assert.equal(run(qualifiedStr.replace('"a"', "1")).error.message, "InconsistentTypes");

// The match guard and the captured text belong to the producing arm.
const textPacket = `use std::text::parse::*
act ask:
    our get: () -> int
my handle (e:[ask] _) = catch e:
    ask::get(), k -> k 7
    x -> x
pub parse (s:str) = case s:
    ~"take :part" -> (handle ({text:part,})).text
    _ -> "miss"
parse "take users"
parse "skip"
parse "take groups"`;
const parsedPacket = run(textPacket);
assert.equal(parsedPacket.error, null);
assert.deepEqual(parsedPacket.types, [["parse", "str -> str"]]);
assert.deepEqual(parsedPacket.roots, ['"users"', '"miss"', '"groups"']);
assert.equal(run(textPacket.replace("text:part,", "text:part + 1,")).error.message, "InconsistentTypes");

// Only successful matches send a request, and the handler's reply is
// returned in the same packet as the captured text.
const requestedTextPacket = run(`use std::text::parse::*
act ask:
    our get: () -> int
my handle (e:[ask] _) = catch e:
    ask::get(), k -> {say "caught"; k 7}
    x -> x
my parse_with_request (s:str) = case s:
    ~"take :part" -> {
        my packet = handle ({text:part,n:ask::get(),})
        "%{packet.text}:%{packet.n}"
    }
    _ -> "miss"
parse_with_request "take users"
parse_with_request "skip"
parse_with_request "take groups"`);
assert.equal(requestedTextPacket.error, null);
assert.equal(requestedTextPacket.stdout, "caught\ncaught\n");
assert.deepEqual(requestedTextPacket.roots, ['"users:7"', '"miss"', '"groups:7"']);

const sharedProductPrefix = 'my keep x y = y\n';
const sharedProductUse = '\nif p true: p 41+1 else: 0';
for (const binding of [
    'my (p, _) = (keep (0+1), ())',
    'my {p} = {p:keep (0+1),}',
    'my r = (keep (0+1), ())\nmy (p, _) = r',
    'my r = {p:keep (0+1),}\nmy p = r.p',
    'my r={p:(keep (0+1),()),}\nmy (p,_)=r.p',
]) {
    assert.equal(run(sharedProductPrefix + binding + sharedProductUse).error.message, "Branch(Inconsistent)");
}
const repeatedProjection = run(sharedProductPrefix +
    'my r={p:keep (0+1),}\nmy p=r.p\nmy q=r.p\nif p true: q 41+1 else: 0');
assert.equal(repeatedProjection.error.message, "Branch(Inconsistent)");
const weakProduct = run(sharedProductPrefix + 'pub (p, _) = (keep (0+1), ())');
assert.equal(weakProduct.error, null);
assert.deepEqual(weakProduct.types, [["p", "'_a -> '_a"]]);
const weakProductAlias = run(sharedProductPrefix + 'my r={p:keep (0+1),}\npub {p}=r\npub t=(r,keep 1)');
assert.equal(weakProductAlias.error, null);
assert.deepEqual(weakProductAlias.types, [["p", "'_a -> '_a"], ["t", "({p: '_a -> '_a}, 'b -> 'b)"]]);
const independentProduct = run(sharedProductPrefix +
    'my (p, q) = (keep (0+1), keep (0+2))\nif p true: q 41+1 else: 0');
assert.equal(independentProduct.error, null);
assert.deepEqual(independentProduct.roots, ["42"]);
const valueProduct = run(sharedProductPrefix + 'my (p, _) = (keep 1, ())' + sharedProductUse);
assert.equal(valueProduct.error, null);
assert.deepEqual(valueProduct.roots, ["42"]);

const rotatingCallbacks = `pub go(n: int, f: () -> int, g: () -> int): int =
    if n == 0: f()*10+g() else: go(n-1,g,f)
go(0, \\() -> 1, \\() -> 2)
go(1, \\() -> 1, \\() -> 2)
go(2, \\() -> 1, \\() -> 2)`;
const rotation = run(rotatingCallbacks);
assert.equal(rotation.error, null);
assert.deepEqual(rotation.types, run(rotatingCallbacks.replace("n-1,g,f", "n-1,f,g")).types);
assert.deepEqual(rotation.roots, ["12", "21", "12"]);

const rotationCall = "go(n-1,g,f)";
const groupedRotationCall = "(go (n-1)) g f";
const rotationCallAt = rotatingCallbacks.indexOf(rotationCall);
assert.equal(run(rotatingCallbacks).error, null);
const groupedRotation = edit(rotationCallAt, rotationCallAt + rotationCall.length, groupedRotationCall);
const coldGroupedRotation = JSON.parse(new Playground().run(
    rotatingCallbacks.replace(rotationCall, groupedRotationCall)));
assert.equal(groupedRotation.error, null);
assert.equal(coldGroupedRotation.error, null);
assert.deepEqual(groupedRotation.types, coldGroupedRotation.types);
assert.deepEqual(groupedRotation.roots, rotation.roots);
assert.deepEqual(groupedRotation.roots, coldGroupedRotation.roots);
const rotationRestored = edit(rotationCallAt, rotationCallAt + groupedRotationCall.length, rotationCall);
assert.equal(rotationRestored.error, null);
assert.deepEqual(rotationRestored.types, rotation.types);
assert.deepEqual(rotationRestored.roots, rotation.roots);

for (const [head, value, inferred, root] of [
    ["list", '["a"]', "list str -> list str", '["a"]'],
    ["std::data::opt::opt", 'opt::just "a"', "opt str -> opt str", 'opt::just "a"'],
]) {
    const source = `pub f (x: ${head} (std::text::str::str)) = x\nf (${value})`;
    const result = run(source);
    assert.equal(result.error, null);
    assert.deepEqual(result.types, [["f", inferred]]);
    assert.deepEqual(result.roots, [root]);
    assert.equal(run(source.replace('"a"', "true")).error.message, "InconsistentTypes");
}

const freshCallbacks = `pub go(n: int, f: () -> int): int =
    if n == 0: f() else: go(n-1, \\() -> f()+1)
go(0, \\() -> 10)
go(1, \\() -> 10)
go(3, \\() -> 10)
go(2, \\() -> 30)`;
const freshCallback = run(freshCallbacks);
assert.equal(freshCallback.error, null);
assert.deepEqual(freshCallback.types, [["go", "int -> (() -> ['e] int) -> ['e] int"]]);
assert.deepEqual(freshCallback.roots, ["10", "11", "13", "32"]);

// A binding-free integer case uses the same callback and scalar slots as an if.
const caseCallbacks = String.raw`pub go(n: int, f: () -> int): int = case n:
    0 -> f()
    _ -> go(n - 1, \() -> f() + n)
go(0, \() -> 7)
go(1, \() -> 7)
go(3, \() -> 7)
go(3, \() -> 30)`;
const caseCallback = run(caseCallbacks);
assert.equal(caseCallback.error, null);
assert.deepEqual(caseCallback.types, [["go", "int -> (() -> ['e] int) -> ['e] int"]]);
assert.deepEqual(caseCallback.roots, ["7", "8", "13", "36"]);

// Grouping a callback preserves its route. Inserting a comma instead passes a tuple.
const groupedSwap = String.raw`// 交換
our go(n: int, f, g) = case ((n)):
    0 -> f() * 10 + g()
    _ -> go(n - 1, (g), ((f)))
go(2, \() -> 1, \() -> 2)
go(3, \() -> 1, \() -> 2)`;
const swapOriginal = run(groupedSwap);
assert.equal(swapOriginal.error, null);
assert.deepEqual(swapOriginal.roots, ["12", "21"]);
const commaAt = Buffer.byteLength(groupedSwap.slice(0, groupedSwap.indexOf("(g)") + 2));
const tupleSwap = edit(commaAt, commaAt, ",");
assert.equal(tupleSwap.error.message, "InconsistentTypes");
assert.deepEqual(tupleSwap.error, JSON.parse(new Playground().run(groupedSwap.replace("(g)", "(g,)"))).error);
// The failed edit leaves the original "(g)" at this range.
const swapRestored = edit(commaAt - 2, commaAt + 1, "((g))");
const swapFresh = JSON.parse(new Playground().run(groupedSwap.replace("(g)", "((g))")));
assert.equal(swapRestored.error, null);
assert.equal(swapFresh.error, null);
assert.deepEqual(swapRestored.roots, swapFresh.roots);
assert.deepEqual(swapRestored.types, swapFresh.types);
assert.deepEqual(swapRestored.roots, swapOriginal.roots);
assert.deepEqual(swapRestored.types, swapOriginal.types);

// Edit the final integer-case arm to use a fresh name for the same scalar.
const aliasArmStart = Buffer.byteLength(groupedSwap.slice(0, groupedSwap.indexOf("_ ->")));
const ordinarySwapArm = "_ -> go(n - 1, (g), ((f)))";
const aliasSwapArm = "remaining -> go(remaining - 1, (g), ((f)))";
const aliasSwapBefore = run(groupedSwap);
assert.equal(aliasSwapBefore.error, null);
const aliasSwap = edit(aliasArmStart, aliasArmStart + ordinarySwapArm.length, aliasSwapArm);
const aliasSwapSource = groupedSwap.replace(ordinarySwapArm, aliasSwapArm);
const aliasSwapCold = JSON.parse(new Playground().run(aliasSwapSource));
assert.equal(aliasSwap.error, null);
assert.equal(aliasSwapCold.error, null);
assert.deepEqual(aliasSwap.roots, ["12", "21"]);
assert.deepEqual(aliasSwap.roots, aliasSwapCold.roots);
assert.deepEqual(aliasSwap.types, aliasSwapCold.types);
assert.deepEqual(aliasSwap.types, aliasSwapBefore.types);

// Compute the case subject before choosing the arm that exchanges the callbacks.
const comparedSwap = run(String.raw`our go(n: int, f, g) = case n == 0:
    true -> f() * 10 + g()
    false -> go(n - 1, g, f)
go(2, \() -> 1, \() -> 2)
go(3, \() -> 1, \() -> 2)`);
assert.equal(comparedSwap.error, null);
assert.deepEqual(comparedSwap.roots, ["12", "21"]);

// In a list element, do is still the innermost call's continuation argument.
for (const [name, fn, body, rest, stdout, root, type] of [
    ["ignored", "skip", "11", "say 99;25", "", "[11]", "array int"],
    ["chosen", "invoke", "k(5)", "say x;x+1", "5\n", "[6]", "[out] array int"],
]) {
    const prefix = `my do n=30\nmy ${fn} k=${body}\n`;
    const suffix = `\n${name}()`;
    for (const definition of [
        `our ${name}()={my x=[${fn} do]; ${rest}}`,
        `our ${name}()=[${fn} (\\x -> {${rest}})]`,
    ]) {
        const result = run(prefix + definition + suffix);
        assert.equal(result.error, null, definition);
        assert.equal(result.stdout, stdout, definition);
        assert.deepEqual(result.roots, [root], definition);
        assert.deepEqual(result.types, [[name, `() -> ${type}`]], definition);
    }
}
for (const [source, root] of [
    ["my do = 9\nour value()={my xs=[do];xs}\nvalue()", "[9]"],
    ["my do n=30\nour callee()={my xs=[do 5];xs}\ncallee()", "[30]"],
]) {
    const result = run(source);
    assert.equal(result.error, null, source);
    assert.equal(result.stdout, "", source);
    assert.deepEqual(result.roots, [root], source);
}

// Literal symbol cases check all arms but execute only the selected arm.
const literalSymbolCase = `our result() = case (:ready):
    :waiting -> {say 99; 2}
    :ready -> 7
    _ -> {say 98; 5}
result()`;
const literalGuard = literalSymbolCase
    .replace(":waiting -> {say 99; 2}", ":waiting if {say 99; true} -> 2")
    .replace("{say 98; 5}", "5");
for (const [source, type, stdout] of [
    [literalSymbolCase, "() -> [out] int", ""],
    [literalGuard, "() -> [out] int", ""],
    [literalSymbolCase.replace(":ready -> 7", ":ready -> {say 7; 7}"), "() -> [out] int", "7\n"],
    [literalSymbolCase.replace("{say 99; 2}", "2").replace("{say 98; 5}", '"text"'), "() -> int | str", ""],
]) {
    const result = run(source);
    assert.equal(result.error, null, source);
    assert.deepEqual(result.types, [["result", type]], source);
    assert.equal(result.stdout, stdout, source);
    assert.deepEqual(result.roots, ["7"], source);
}
// Stored arrow annotations describe values without performing their latent effects.
const storedArrows = run(read("../../../crates/yu-core/tests/fixtures/stored-arrow.yu").toString("utf8"));
assert.equal(storedArrows.error, null);
assert.equal(storedArrows.stdout, "6\n41.0\n3\n42\n7\n8\n18\n9\n19\n11\n42\n9\n");
assert.deepEqual(storedArrows.types, [
    ["widened", "int -> float"],
    ["increment", "int -> int"],
    ["capture", "int -> int"],
    ["unopened", "int -> int"],
    ["called", "int -> [out] int"],
    ["explicit", "int -> [out] int"],
    ["upper", "() -> int"],
    ["pure_unit", "() -> int"],
]);
for (const source of [
    "our p()={my f:int->int=\\x->true;1}\nsay 3",
    "our p()={my f:int->[]int=\\x->{say x;x};1}\nsay 3",
    "my f:bool->int=\\(x:int)->x\nsay 3",
]) {
    const invalid = run(source);
    assert.equal(invalid.error.message, "InconsistentTypes", source);
    assert.equal(invalid.stdout, "", source);
}
const groupedStoredArrows = run(read("../../../crates/yu-core/tests/fixtures/grouped-stored-arrow.yu").toString("utf8"));
assert.equal(groupedStoredArrows.error, null);
assert.equal(groupedStoredArrows.stdout, storedArrows.stdout);
assert.deepEqual(groupedStoredArrows.types, storedArrows.types);
for (const source of [
    "our p()={my f:((int)->(int))=\\x->true;1}\nsay 3",
    "our p()={my f:((int)->[](int))=\\x->{say x;x};1}\nsay 3",
]) {
    const bad = run(source);
    assert.equal(bad.error.message, "InconsistentTypes", source);
    assert.equal(bad.stdout, "", source);
}
// A free ordinary branch result keeps the fixed arity of each alternative.
const fixedProductJoin = run(read("../../../crates/yu-core/tests/fixtures/fixed-product-join.yu").toString("utf8"));
assert.equal(fixedProductJoin.error, null);
assert.equal(fixedProductJoin.stdout, "3\n0\n4\n0\n");
assert.deepEqual(fixedProductJoin.roots, ["((1,), (1, 2), (1, 2), (1,), (1,), (1, 2), (3,), (0, 1), (4,), (-1, 0), (1,), (1, 2))"]);
assert.deepEqual(fixedProductJoin.types, [
    ["forward", "bool -> ((int,) | (int, int))"],
    ["reverse", "bool -> ((int, int) | (int,))"],
    ["by_case", "int -> ((int,) | (int, int))"],
    ["dynamic", "int -> [out] ((int,) | (int, int))"],
    ["recursive", "int -> ((int,) | (int, int))"],
]);
for (const source of [
    "our f b = if b: (1,) else: (1,2)\nour g b={my x:(int,int)=f b;2}\nsay 3",
    "our f b = if b: (1,) else: (1,2)\nour g(b:bool):(int,int)=f b\nsay 3",
    "our f b = if b: ((1,),7) else: ((1,2),8)\nour g b={my x:((int,int),int)=f b;2}\nsay 3",
]) {
    const bad = run(source);
    assert.ok(["Arity", "InconsistentTypes"].includes(bad.error?.message), source);
    assert.equal(bad.stdout, "", source);
}

// A dormant numeric selector cannot read a missing alternative field.
for (const source of [
    read("../../../crates/yu-core/tests/fixtures/missing-joined-position.yu").toString("utf8"),
    "our g b=(if b: (1,) else: (1,2)).1\nsay 3",
    "our f b=if b: (1,) else: (1,2)\nmy identity x=x\nour g b=(identity (f b)).1\nsay 3",
]) {
    const bad = run(source);
    assert.equal(bad.error?.message, "InconsistentTypes", source);
    assert.equal(bad.stdout, "", source);
    const start = source.indexOf(".1");
    assert.deepEqual([bad.error.start, bad.error.end], [start, start + 2], source);
}

// Each selected branch carries its entire homogeneous closure list.
const closureListChoice = run(read("../../../crates/yu-core/tests/fixtures/closure-list-choice.yu").toString("utf8"));
assert.equal(closureListChoice.error, null);
assert.equal(closureListChoice.stdout, "41\n0\n");
assert.deepEqual(closureListChoice.roots, ["([<closure>], 1, 1, [<closure>], [<closure>], 1, [<closure>], 1)"]);
assert.deepEqual(closureListChoice.types, [
    ["pick", "bool -> (int | array (int -> int))"],
    ["reverse", "bool -> (int | array (int -> int))"],
    ["captured", "int -> bool -> (int | array (int -> int))"],
]);
for (const body of [
    "my xs:list int = [f true]",
    "f true == f false",
    "case f true:\n    x -> x",
    "my g b = {my $x = f b; $x}\ng true",
]) {
    const source = "our f(b:bool) = if b: [\\(x:int) -> x+1] else: 1\n" + body;
    const bad = run(source);
    assert.notEqual(bad.error, null, source);
    assert.equal(bad.stdout, "", source);
}

const positionalTypeNames = run(read("../../../crates/yu-core/tests/fixtures/positional-type-names.yu").toString("utf8"));
assert.equal(positionalTypeNames.error, null);
assert.equal(positionalTypeNames.stdout, "42\n42\n41\n2\n2\n");
assert.deepEqual(positionalTypeNames.types, [
    ["named", "() -> int"],
    ["nested", "() -> int"],
    ["discarded", "() -> [out] int"],
    ["singleton", "() -> int"],
]);
for (const source of [
    "our p()={my (_:missing_type,x)=(1,2);x}\nsay 3",
    "our p((_:missing_type,x))=x\nsay 3",
    "our p=\\((_:missing_type,x))->x\nsay 3",
    "my (u:missing_type,x)=(1,2)\nsay 3",
]) {
    const rejected = run(source);
    assert.equal(rejected.error?.message, 'Unknown("missing_type")', source);
    assert.equal(rejected.error.start, source.indexOf("missing_type"));
    assert.equal(rejected.error.end, source.indexOf("missing_type") + "missing_type".length);
    assert.equal(rejected.stdout, "");
}

const localFunctionNames = run(read("../../../crates/yu-core/tests/fixtures/local-function-type-names.yu").toString("utf8"));
assert.equal(localFunctionNames.error, null);
assert.equal(localFunctionNames.stdout, "42\n42\n41\n2\n");
assert.deepEqual(localFunctionNames.types, [
    ["formal_view", "() -> int"],
    ["result_view", "() -> int"],
    ["formal_effect", "() -> [out] int"],
]);
for (const source of [
    "our p()={my g(x:missing_type)=1;2}\nsay 3",
    "our p()={my g(_:missing_type)=1;2}\nsay 3",
    "our p()={my g():((missing_type))=1;2}\nsay 3",
]) {
    const rejected = run(source);
    assert.equal(rejected.error?.message, 'Unknown("missing_type")', source);
    assert.equal(rejected.error.start, source.indexOf("missing_type"));
    assert.equal(rejected.error.end, source.indexOf("missing_type") + "missing_type".length);
    assert.equal(rejected.stdout, "");
}

const discardedLocals = run(read("../../../crates/yu-core/tests/fixtures/discarded-local-type-names.yu").toString("utf8"));
assert.equal(discardedLocals.error, null);
assert.equal(discardedLocals.stdout, "41\n2\n1\n2\n2\n2\n");
assert.deepEqual(discardedLocals.types, [
    ["kept_effect", "() -> [out] int"],
    ["kept_formal", "() -> int"],
    ["kept_group", "() -> int"],
    ["kept_tuple", "() -> int"],
    ["kept_hole", "() -> int"],
]);
for (const source of [
    "our p()={my _:missing_type=1;2}\nsay 3",
    "our p()={my (_:missing_type)=1;2}\nsay 3",
    "our p()={my (n:missing_type)=1;2}\nsay 3",
    "our p()={my f=\\((_:list ((missing_type))))->1;2}\nsay 3",
]) {
    const rejected = run(source);
    assert.equal(rejected.error?.message, 'Unknown("missing_type")', source);
    assert.equal(rejected.error.start, source.indexOf("missing_type"));
    assert.equal(rejected.error.end, source.indexOf("missing_type") + "missing_type".length);
    assert.equal(rejected.stdout, "");
}

const directLambdaLocal = run("our f=\\()->{my x:((int))=41;x+1}\nsay: f()");
assert.equal(directLambdaLocal.error, null);
assert.equal(directLambdaLocal.stdout, "42\n");
for (const body of ["my x:missing_type=1", "my g=\\(x:missing_type)->1"]) {
    const source = `our f=\\()->{${body};2}\nsay 3`;
    const rejected = run(source);
    assert.equal(rejected.error?.message, 'Unknown("missing_type")');
    assert.equal(rejected.error.start, source.indexOf("missing_type"));
    assert.equal(rejected.error.end, source.indexOf("missing_type") + "missing_type".length);
    assert.equal(rejected.stdout, "");
}
const localLambdaType = run("our p()={my f=\\(x:((int)))->x+1;f 41}\nsay: p()");
assert.equal(localLambdaType.error, null);
assert.equal(localLambdaType.stdout, "42\n");
for (const ty of ["missing_type", "((missing_type))", "list ((missing_type))", "array missing_type"]) {
    const source = `our p()={my f=\\(x:${ty})->1;2}\nsay 3`;
    const rejected = run(source);
    assert.equal(rejected.error.message, 'Unknown("missing_type")');
    assert.equal(rejected.error.start, source.indexOf("missing_type"));
    assert.equal(rejected.error.end, source.indexOf("missing_type") + "missing_type".length);
    assert.equal(rejected.stdout, "");
}
const localTypeNames = run(read("../../../crates/yu-core/tests/fixtures/local-value-type-names.yu").toString("utf8"));
assert.equal(localTypeNames.error, null);
assert.equal(localTypeNames.stdout, "3\n2\n2\n2\n2\n2\n");
for (const ty of ["missing_type", "((missing_type))", "list ((missing_type))", "array missing_type"]) {
    const rejected = run(`our p()={my x:${ty}=1;2}\nsay 3`);
    assert.equal(rejected.error?.message, 'Unknown("missing_type")');
    assert.equal(rejected.stdout, "");
}
const groupedMissingSignature = run("our p(n:(missing_type))=1\nsay 3");
assert.notEqual(groupedMissingSignature.error, null);
assert.equal(groupedMissingSignature.stdout, "");

const scopedStoredArrow = run("type scalar=int\nmod m:\n    type scalar=float\n    pub p()={my f:scalar->scalar=\\x->{say x;x};f 41}\nsay: m::p()");
assert.equal(scopedStoredArrow.error, null);
assert.equal(scopedStoredArrow.stdout, "41.0\n41.0\n");
const weakStoredArrow = run("our make(n:int)={say n;\\x->x+n}\nmy raw=make 6\nour f:int->float=raw\nmy alias=f\nsay: raw 1\nsay: f 2\nsay: alias 3\nsay: raw 4");
assert.equal(weakStoredArrow.error, null);
assert.equal(weakStoredArrow.stdout, "6\n7\n8.0\n9.0\n10\n");
// A typed tuple field is a view of the original value.
const annotatedTuplePaths = run(read("../../../crates/yu-core/tests/fixtures/annotated-tuple-paths.yu").toString("utf8"));
assert.equal(annotatedTuplePaths.error, null);
assert.equal(annotatedTuplePaths.stdout, "(41.0, true, 2, ((41, true), 2))\n41\n41.0\n(41, true)\n41\n(41.0, true)\n");
assert.deepEqual(annotatedTuplePaths.types, [
    ["nested", "int -> bool -> (float, bool, int, ((int, bool), int))"],
    ["tagged", "int -> bool -> [out] (int, bool)"],
    ["dormant", "int -> bool -> [out] int"],
]);
const badAnnotatedTag = run("say: case (:pt (1,true)): :pt ((n:float),b) -> n, :pt (a,b) -> {my wrong:int=true;wrong}");
assert.equal(badAnnotatedTag.error.message, "InconsistentTypes");
assert.equal(badAnnotatedTag.stdout, "");
const badNestedAnnotation = run("say: case ((true,41),2): _ -> 7, ((n:int,b),x) -> n");
assert.equal(badNestedAnnotation.error.message, "InconsistentTypes");
assert.equal(badNestedAnnotation.stdout, "");

const taggedNestedTuple = run(read("../../../crates/yu-core/tests/fixtures/tagged-nested-tuple.yu").toString("utf8"));
assert.equal(taggedNestedTuple.error, null);
assert.equal(taggedNestedTuple.stdout, "41\n41.0\n41\n41\n43\n43.0\n");

// Directly tagged records use the closed record matrix and preserve typed field views.
const taggedRecord = run(read("../../../crates/yu-core/tests/fixtures/tagged-record-case.yu").toString("utf8"));
assert.equal(taggedRecord.error, null);
assert.equal(taggedRecord.stdout, "41.0\n41\n41.0\n41\n41\n42\n41\n43\n44\n");
assert.deepEqual(taggedRecord.types, [
    ["typed", "int -> [out] float"],
    ["guarded", "int -> bool -> [out] int"],
    ["subset", "int -> bool -> int"],
    ["whole", "int -> int"],
    ["short", "int -> [out] int"],
]);
for (const source of [
    "our p(n:int)=case (:pt {a:n,b:true}): :pt {a:x,b:y}->x, :pt {a:x,b:y}->{my wrong:int=true;wrong}\nsay 3",
    "our p(n:int)=case (:pt {a:n,b:true}): :pt {a:x,b:y}->x, :pt {a:x,b:y} if 3->x\nsay: p 41",
]) {
    const invalid = run(source);
    assert.equal(invalid.error.message, "InconsistentTypes", source);
    assert.equal(invalid.stdout, "", source);
}

const groupedNominalCase = run(read("../../../crates/yu-core/tests/fixtures/grouped-nominal-case.yu").toString("utf8"));
assert.equal(groupedNominalCase.error, null);
assert.equal(groupedNominalCase.stdout, "20.5\n20.5\n20.5\n9\n(0.0, 20.5, 0.0)\n0\n");
assert.deepEqual(groupedNominalCase.types, [
    ["plain", "() -> float"],
    ["grouped", "() -> float"],
    ["typed", "() -> float"],
    ["half", "bool -> [out] float"],
    ["dormant", "() -> [out] int"],
]);
for (const [source, cause] of [
    ["pub f()=case opt::just 41: ((opt::just n))->0, ((opt::just (n:bool)))->1, _->2\nsay 3", "InconsistentTypes"],
    ["pub f()=case opt::nil: ((opt::nil))->0, ((opt::just (n:int))) if n>0->n\nf()", "NonExhaustiveCase"],
]) {
    const invalid = run(source);
    assert.equal(invalid.error?.message, cause, source);
    assert.equal(invalid.stdout, "");
}

const groupedScalarCase = run(read("../../../crates/yu-core/tests/fixtures/grouped-scalar-case-annotation.yu").toString("utf8"));
assert.equal(groupedScalarCase.error, null);
assert.equal(groupedScalarCase.stdout, "41.0\n1\n41.0\n42\n(41.0, (41, true))\n(41.0, 41, true)\n41.0\n(41.0, true, 2)\n(41.0, true)\n");
assert.deepEqual(groupedScalarCase.types, [["pick", "int -> float"]]);
for (const source of [
    "our f(n:int)=case n: _->1, x:((bool))->0\nsay 3",
    "our f(n:int)=case (:pt n): :pt raw->raw, :pt (x:((bool)))->0\nsay 3",
]) {
    const invalid = run(source);
    assert.equal(invalid.error?.message, "InconsistentTypes");
    assert.equal(invalid.stdout, "");
}

// Scalar ascriptions on a tagged payload bind a view, not a new test.
const typedTaggedScalar = run(read("../../../crates/yu-core/tests/fixtures/tagged-scalar-annotation.yu").toString("utf8"));
assert.equal(typedTaggedScalar.error, null);
assert.equal(typedTaggedScalar.stdout, "41.0\n41\n41.0\n41\n41.0\n8\n42.0\n");
assert.deepEqual(typedTaggedScalar.types, [
    ["typed", "int -> float"],
    ["guarded", "int -> [out] int"],
    ["dormant", "int -> [out] float"],
    ["flag", "bool -> int"],
    ["exact", "int -> float"],
]);
for (const source of [
    "our p(n:int)=case (:pt n): :pt (x:float)->x, :pt y->{my wrong:int=true;y}\nsay 3",
    "our p(n:int)=case (:pt n): :pt (x:float)->x, :pt y if 3->y\nsay: p 41",
]) {
    const invalid = run(source);
    assert.equal(invalid.error.message, "InconsistentTypes", source);
    assert.equal(invalid.stdout, "", source);
}

// A directly constructed scalar tag uses the same payload for coverage, bindings and guards.
const taggedScalarSource = read("../../../crates/yu-core/tests/fixtures/tagged-scalar-case.yu").toString("utf8");
const taggedScalar = run(taggedScalarSource);
assert.equal(taggedScalar.error, null);
assert.deepEqual(taggedScalar.types, [
    ["choose", "bool -> [out] int"],
    ["pick", "int -> [out] int"],
    ["sign", "int -> int"],
    ["keep", "int -> [out] int"],
]);
assert.equal(taggedScalar.stdout, "31\n11\n31\nfalse\n(1, 2)\n0\n8\n(42, 8)\n(7, 8)\n8\n");
for (const arm of [
    ":entry b -> {my wrong:int=true;b}",
    "_ -> {my wrong:int=true;wrong}",
    ":entry b if 3 -> b",
]) {
    const source = `our p()=case (:entry 1): :entry a->a, ${arm}\nsay p()`;
    const bad = run(source);
    assert.equal(bad.error.message, "InconsistentTypes");
    assert.equal(bad.stdout, "");
}
const taggedScalarFallback = `our p()=case (:entry 1):
    :entry a -> a
    :entry b ->
        my ignored = (case 'go 0: _ -> 0)
        say 99
        b
p()`;
const validScalarFallback = run(taggedScalarFallback);
assert.equal(validScalarFallback.error, null);
assert.deepEqual(validScalarFallback.roots, ["1"]);
assert.equal(validScalarFallback.stdout, "");
const invalidScalarFallback = run(taggedScalarFallback.replace("say 99", "my wrong:int=true"));
assert.equal(invalidScalarFallback.error.message, "InconsistentTypes");
assert.equal(invalidScalarFallback.stdout, "");
const taggedScalarGap = run("our p(b:bool)=case (:flag b): :flag true -> 1, :flag false if true -> 2\nsay p false");
assert.equal(taggedScalarGap.error.message, "NonExhaustiveCase");
assert.equal(taggedScalarGap.stdout, "");

// A directly constructed tuple tag shares the ordinary case matrix.
const taggedTupleSource = read("../../../crates/yu-core/tests/fixtures/tagged-tuple-case.yu").toString("utf8");
const taggedTuple = run(taggedTupleSource);
assert.equal(taggedTuple.error, null);
assert.deepEqual(taggedTuple.types.find(([name]) => name === "p"), ["p", "int -> bool -> [out] bool"]);
assert.equal(taggedTuple.stdout, "true\n0\ntrue\n0\nfalse\n1\n((42, true), (0, false), (1, true))\n");
const invalidTaggedTuple = run("our p()=case (:pt (1,true)): :pt (a,b) -> b, :pt (x,y) -> {my wrong:int=true;y}\nsay p()");
assert.equal(invalidTaggedTuple.error.message, "InconsistentTypes");
assert.equal(invalidTaggedTuple.stdout, "");
const taggedTupleGap = run("our bit(a:bool,b:bool) = case (:pt (a,b)): :pt (false,x) -> x, :pt (true,x) if true -> x\nbit(true,false)");
assert.equal(taggedTupleGap.error.message, "NonExhaustiveCase");
assert.equal(taggedTupleGap.stdout, "");

// A foreign tag still has to give its guard and body a valid binding scope.
const duplicateTagPayload = 'case (:other 9): :pt (x,x) -> x, :other y -> y';
const invalidTagBindings = run(duplicateTagPayload);
assert.equal(invalidTagBindings.error.message, 'Duplicate("x")');
assert.equal(invalidTagBindings.error.start, duplicateTagPayload.indexOf(",x") + 1);
assert.equal(invalidTagBindings.error.end, invalidTagBindings.error.start + 1);
assert.equal(invalidTagBindings.stdout, "");
const freshTagBindings = run(duplicateTagPayload.replace("(x,x)", "(x,y)"));
assert.equal(freshTagBindings.error, null);
assert.deepEqual(freshTagBindings.roots, ["9"]);

const badLiteralCase = run(literalSymbolCase.replace("{say 98; 5}", "{my v: int = true; v}"));
assert.ok(badLiteralCase.error);
assert.match(badLiteralCase.error.message, /InconsistentTypes|bool is not int/);
assert.equal(badLiteralCase.stdout, "");

for (const tag of [":ready", ":ready ()"]) {
    for (const pattern of [":ready", ":ready ()", ":ready item"]) {
        const source = `our result() = case (${tag}):
    :ready item if {say item; false} -> 9
    ${pattern} -> 7
    _ -> 2
result()`;
        const result = run(source);
        assert.equal(result.error, null, source);
        assert.deepEqual(result.types, [["result", "() -> [out] int"]], source);
        assert.deepEqual(result.roots, ["7"], source);
        assert.equal(result.stdout, "()\n", source);
        const invalid = run(source.replace("_ -> 2", "_ -> {my bad: int = true; bad}"));
        assert.ok(invalid.error, source);
        assert.equal(invalid.stdout, "", source);
    }
}
for (const [source, leaf] of JSON.parse(read("../../../crates/yu-core/tests/fixtures/written-scalar-formals.json").toString("utf8"))) {
    const result = run(source);
    assert.equal(result.error.message, "RefutableParameter", source);
    assert.equal(source.slice(result.error.start, result.error.end), leaf, source);
    assert.equal(result.stdout, "", source);
    assert.deepEqual(result.roots, [], source);
}
for (const [source, leaf] of JSON.parse(read("../../../crates/yu-core/tests/fixtures/scalar-formal-domain-mismatches.json").toString("utf8"))) {
    const result = run(source);
    assert.equal(result.error.message, "RefutableParameter", source);
    assert.equal(source.slice(result.error.start, result.error.end), leaf, source);
    assert.equal(result.stdout, "", source);
    assert.deepEqual(result.roots, [], source);
}
for (const [source, stdout] of JSON.parse(read("../../../crates/yu-core/tests/fixtures/scalar-formal-domain-controls.json").toString("utf8"))) {
    const result = run(source);
    assert.equal(result.error, null, source);
    assert.equal(result.stdout, stdout, source);
}
const totalScalarAsFormals = run(read("../../../crates/yu-core/tests/fixtures/total-scalar-as-formals.yu").toString("utf8"));
assert.equal(totalScalarAsFormals.error, null);
assert.equal(totalScalarAsFormals.stdout, "42\nfalse\n");
const typedRecordCase = run(read("../../../crates/yu-core/tests/fixtures/typed-record-case.yu").toString("utf8"));
assert.equal(typedRecordCase.error, null);
assert.equal(typedRecordCase.stdout, "41.0\n1\n41.0\n42\n(41.0, 41, true)\n41\n");
const typedTupleCase = run(read("../../../crates/yu-core/tests/fixtures/typed-tuple-case.yu").toString("utf8"));
assert.equal(typedTupleCase.error, null);
assert.equal(typedTupleCase.stdout, "41\n1\n41.0\n42\n(41.0, (41, true))\n41\n");
const restListParameter = run(read("../../../crates/yu-core/tests/fixtures/rest-list-parameter.yu").toString("utf8"));
assert.equal(restListParameter.error, null);
assert.deepEqual(restListParameter.types.find(([name]) => name === "keep"), ["keep", "list int -> list int"]);
assert.equal(restListParameter.stdout, "[]\n[1, 2]\n[3, 4]\n19\n7\n17\n42\n");
const escapedReferenceBinding = run(read("../../../crates/yu-core/tests/fixtures/reference-binding-escape.yu").toString("utf8"));
assert.equal(escapedReferenceBinding.error, null);
assert.equal(escapedReferenceBinding.stdout, "3\n7\n13\n17\n19\n(29, 29)\n31\n47\n");
const escapedRecordBinding = run(read("../../../crates/yu-core/tests/fixtures/record-binding-escape.yu").toString("utf8"));
assert.equal(escapedRecordBinding.error, null);
assert.deepEqual(escapedRecordBinding.types.find(([name]) => name === "sample"), ["sample", "() -> [out] int"]);
assert.equal(escapedRecordBinding.stdout, "3\n7\n13\n17\n19\n23\n29\n(31, 37)\n(31, 37)\n");
const nestedListBindings = run(read("../../../crates/yu-core/tests/fixtures/nested-list-bindings.yu").toString("utf8"));
assert.equal(nestedListBindings.error, null);
assert.deepEqual(nestedListBindings.types.find(([name]) => name === "keep"), ["keep", "(list 'a, 'b) -> (list 'a, 'b)"]);
assert.equal(nestedListBindings.stdout, "([], 1)\n([2, 3], 4)\n([5, 6], 7)\n17\n42\n19\n([8, 9], [8, 9])\n");
const refutableNestedParameter = run("our bad (([x],y))=1\nsay 7");
assert.ok(refutableNestedParameter.error);
assert.equal(refutableNestedParameter.stdout, "");
const wrongRestArgument = run("our f ([..]) = 1\nsay: f 8");
assert.ok(wrongRestArgument.error);
assert.equal(wrongRestArgument.stdout, "");

const sigilSubjects = run(read("../../../crates/yu-core/tests/fixtures/sigil-scrutinees.yu").toString("utf8"));
assert.equal(sigilSubjects.error, null);
assert.equal(sigilSubjects.stdout, "42\n42\n42\n42\n1\n7\n");

const curriedSub = run(read("../../../crates/yu-core/tests/fixtures/curried-sub-receiver.yu").toString("utf8"));
assert.equal(curriedSub.error, null);
assert.deepEqual(curriedSub.types.find(([name]) => name === "make"), ["make", "() -> int -> int -> [out] int"]);
assert.equal(curriedSub.stdout, "10\n20\n30\n19\n7\n19\n8\n");
const escapedSub = run(String.raw`my f = sub \'old x -> 'old.return x
say: sub 'old: f 42`);
assert.ok(escapedSub.error);
assert.equal(escapedSub.stdout, "");

const namedUnitSource = read("../../../crates/yu-core/tests/fixtures/labeled-unit-binding.yu").toString("utf8");
const namedUnit = run(namedUnitSource);
assert.equal(namedUnit.error, null);
assert.deepEqual(namedUnit.types.find(([name]) => name === "identity"), ["identity", "() -> ()"]);
assert.deepEqual(namedUnit.roots, ["()", "(42, 41)"]);
assert.equal(namedUnit.stdout, "()\n()\n");
const wrongNamedUnit = run("case 'c (): item -> {my bad:int=item; bad}");
assert.ok(wrongNamedUnit.error);
assert.equal(wrongNamedUnit.stdout, "");

const labeledUnitSource = read("../../../crates/yu-core/tests/fixtures/labeled-unit-case.yu").toString("utf8");
const labeledUnitCase = run(labeledUnitSource);
assert.equal(labeledUnitCase.error, null);
assert.deepEqual(labeledUnitCase.types, [["result", "() -> [out] int"]]);
assert.deepEqual(labeledUnitCase.roots, ["42"]);
assert.equal(labeledUnitCase.stdout, "1\n2\n");

const groupedTagCase = run(`our f() = case (:ready):
    (:other) if {say 99; true} -> 0
    ((:ready x)) if {say x; false} -> 1
    (:ready ()) -> 42
f()
case (:some 7): ((:some x)) -> x, _ -> 0`);
assert.equal(groupedTagCase.error, null);
assert.deepEqual(groupedTagCase.types, [["f", "() -> [out] int"]]);
assert.deepEqual(groupedTagCase.roots, ["42", "7"]);
assert.equal(groupedTagCase.stdout, "()\n");

const computedSymbolUnit = run("my f() = case (:ready {say 31; ()}):\n    :ready -> 7\nf()");
assert.equal(computedSymbolUnit.error, null);
assert.deepEqual(computedSymbolUnit.roots, ["7"]);
assert.equal(computedSymbolUnit.stdout, "31\n");

// The callbacks still see their original outer handler after transfer.
const callbackOuter = `act ask:
    our get: () -> int
our run(n: int, action: [ask] _) = catch action:
    ask::get(), k -> run(n, k n)
    v -> v
`;
// Each recursive handler captures the closure made in that arm, not the
// outermost or innermost handler repeated at each digit.
const armWrapper = callbackOuter + String.raw`our go(n: int, f) = case n == 0:
    true -> f()
    false ->
        my g() = f()*10 + ask::get()
        run(n, go(n-1, g))
run(9, go(3, \() -> ask::get()))`;
const wrappedArm = run(armWrapper);
assert.equal(wrappedArm.error, null);
assert.deepEqual(wrappedArm.roots, ["9321"]);
const stepsAt = Buffer.byteLength(armWrapper.slice(0, armWrapper.lastIndexOf("go(3") + 3));
const fewerSteps = edit(stepsAt, stepsAt + 1, "2");
const fewerFresh = JSON.parse(new Playground().run(armWrapper.replace("go(3", "go(2")));
assert.equal(fewerSteps.error, null);
assert.equal(fewerFresh.error, null);
assert.deepEqual(fewerSteps.roots, ["921"]);
assert.deepEqual(fewerSteps.roots, fewerFresh.roots);
assert.deepEqual(fewerSteps.types, fewerFresh.types);

// The last wildcard is the remaining Boolean arm, including when an
// incremental edit turns an explicit false pattern into the wildcard.
assert.equal(run(armWrapper).error, null);
const falseArmAt = Buffer.byteLength(armWrapper.slice(0, armWrapper.indexOf("false ->")));
const wildcardWrapperSource = armWrapper.replace("false ->", "_ ->");
const wildcardWrapper = edit(falseArmAt, falseArmAt + "false".length, "_");
const wildcardWrapperFresh = JSON.parse(new Playground().run(wildcardWrapperSource));
assert.equal(wildcardWrapper.error, null);
assert.equal(wildcardWrapperFresh.error, null);
assert.deepEqual(wildcardWrapper.roots, ["9321"]);
assert.deepEqual(wildcardWrapper.roots, wildcardWrapperFresh.roots);
assert.deepEqual(wildcardWrapper.types, wildcardWrapperFresh.types);
assert.deepEqual(wildcardWrapper.types, wrappedArm.types);

const wildcardRotation = run(callbackOuter + String.raw`pub go(n: int, f: () -> [ask] _, g) = case n == 0:
    true -> f() * 10 + g()
    _ -> run(n, go(n - 1, g, f))
our z() = ask::get()
run(9, go(0, z, z))
run(9, go(1, z, z))
run(9, go(2, z, z))
run(9, go(3, z, z))
run(9, go(4, z, z))`);
assert.equal(wildcardRotation.error, null);
assert.deepEqual(wildcardRotation.roots, ["99", "91", "29", "93", "49"]);

const namedRotationSource = callbackOuter + String.raw`pub go(n: int, f: () -> [ask] _, g) = case n > 0:
    false -> f() * 10 + g()
    other -> if other: run(n, go(n - 1, g, f)) else: 888
our z() = ask::get()
run(9, go(0, z, z))
run(9, go(1, z, z))
run(9, go(2, z, z))
run(9, go(3, z, z))
run(9, go(4, z, z))`;
const namedRotation = run(namedRotationSource);
assert.equal(namedRotation.error, null);
assert.deepEqual(namedRotation.roots, wildcardRotation.roots);
assert.deepEqual(namedRotation.types, wildcardRotation.types);
const printedRotation = run(namedRotationSource.replace("case n > 0:", "case {say n; n > 0}:"));
const localSubject = run(namedRotationSource.replace(
    "case n > 0:",
    "case {my ready = {say n; n > 0}; my selected = ready; selected}:",
));
assert.equal(printedRotation.error, null);
assert.equal(localSubject.error, null);
assert.deepEqual(localSubject.roots, namedRotation.roots);
assert.deepEqual(localSubject.types, printedRotation.types);
assert.equal(localSubject.stdout, "0\n1\n0\n2\n1\n0\n3\n2\n1\n0\n4\n3\n2\n1\n0\n");

for (const [body, output] of [
    [String.raw`our go(n: int, f: () -> int, g: () -> int): (int, int) =
    if n == 0: (f(), g()) else: go(n-1, g, f)
our left() = 100 + ask::get()
our right() = 200 + ask::get()
say: run(9, go(0, left, right))
say: run(9, go(1, left, right))
say: run(8, go(2, left, right))`, "(109, 209)\n(209, 109)\n(108, 208)\n"],
    [String.raw`our go(n: int, f: () -> int): int =
    if n == 0: f() else: go(n-1, \() -> f()+1)
our z() = ask::get()
say: run(9, go(0, z))
say: run(9, go(2, z))
say: run(8, go(3, z))`, "9\n11\n11\n"],
]) {
    const result = run(callbackOuter + body);
    assert.equal(result.error, null);
    assert.equal(result.stdout, output);
    assert.deepEqual(result.roots, ["()", "()", "()"]);
}

const namedCallback = String.raw`my g() = 99
pub go(n: int, f: () -> int): int = if n == 0: f() else:
    my g() = f()+1
    go(n-1, g)
go(3, \() -> 7)
go(2, \() -> 30)
g()`;
const namedResult = run(namedCallback);
assert.equal(namedResult.error, null);
assert.deepEqual(namedResult.types, [["go", "int -> (() -> ['e] int) -> ['e] int"]]);
assert.deepEqual(namedResult.roots, ["10", "32", "99"]);
assert.equal(run(namedCallback.replace("-> 7)", "-> true)")).error.message, "InconsistentTypes");

const inferredNamed = String.raw`pub go(n: int, f) = if n == 0: f() else:
    my g() = f()
    go(n-1, g)
go(3, \() -> 7)`;
const inferredNamedResult = run(inferredNamed);
assert.equal(inferredNamedResult.error, null);
assert.deepEqual(inferredNamedResult.types, [["go", "int -> (() -> ['e] 'a) -> ['e] 'a"]]);
assert.deepEqual(inferredNamedResult.roots, ["7"]);

const inferredRotation = rotatingCallbacks.replace("f: () -> int, g: () -> int): int", "f, g)");
const inferredRotationResult = run(inferredRotation);
assert.equal(inferredRotationResult.error, null);
assert.deepEqual(inferredRotationResult.roots, ["12", "21", "12"]);
assert.equal(run(inferredRotation.replace("-> 2)", "-> false)")).error.message, "InconsistentTypes");

const capturedCounter = String.raw`pub go(n: int, f) = if n == 0: f() else:
    my g() = f()+n
    go(n-1, g)
go(0, \() -> 17)
go(1, \() -> 17)
go(3, \() -> 17)
go(3, \() -> 70)`;
const counterResult = run(capturedCounter);
assert.equal(counterResult.error, null);
assert.deepEqual(counterResult.roots, ["17", "18", "23", "76"]);

const retainedCaller = String.raw`pub go(n: int, f: () -> int): int = if n == 0: f() else:
    my g() = f()+n
    (100*n) + go(n-1, g)
go(3, \() -> 17)`;
const retainedResult = run(retainedCaller);
assert.equal(retainedResult.error, null);
assert.deepEqual(retainedResult.types, [["go", "int -> (() -> ['e] int) -> ['e] int"]]);
assert.deepEqual(retainedResult.roots, ["623"]);

for (const [ty, shown, value, root, wrong] of [
    ["((list int))", "list int", "[1,2]", "[1, 2]", "[false]"],
    ["(opt int)", "opt int", "(opt::just 7)", "opt::just 7", "(opt::just false)"],
    ["std::data::opt::opt (list int)", "opt (list int)", "(opt::just [1,2])",
        "opt::just [1, 2]", "(opt::just [false])"],
]) {
    const decl = `pub f(x: ${ty}): ${ty} = x`;
    const valueResult = run(`${decl}\nf ${value}`);
    assert.equal(valueResult.error, null);
    assert.deepEqual(valueResult.types, [["f", `${shown} -> ${shown}`]]);
    assert.deepEqual(valueResult.roots, [root]);
    assert.equal(run(`${decl}\nf ${wrong}`).error.message, "InconsistentTypes");
}

const forwardingAdapter = String.raw`pub go(n: int, f: () -> int): int = if n == 0: f() else:
    my g() = f()
    run(n, go(n-1, g))
our z() = ask::get()
run(9, go(0, z))
run(8, go(1, z))
run(9, go(3, z))
run(8, go(4, z))`;
const forwarded = run(callbackOuter + forwardingAdapter);
assert.equal(forwarded.error, null);
assert.deepEqual(forwarded.roots, ["9", "8", "9", "8"]);
assert.equal(forwarded.types.find(([name]) => name === "go")[1],
    "int -> (() -> ['e] int) -> ['e] int");

const operationValue = run(String.raw`act query:
    our get: () -> int
pub first = query::get
pub apply_query f = f query::get
my ignore f = 7
ignore query::get
catch first(): query::get(), k -> k 4`);
assert.equal(operationValue.error, null);
assert.deepEqual(operationValue.roots, ["7", "4"]);
assert.equal(operationValue.types.find(([name]) => name === "first")[1], "() -> [query] int");
assert.equal(operationValue.types.find(([name]) => name === "apply_query")[1],
    "((() -> [query] int) -> ['e] 'a) -> ['e] 'a");
for (const [parameter, expected] of [[" f", "2"], ["(f: () -> [query] int)", "1"]]) {
    for (const argument of ["query::get", String.raw`(\() -> query::get())`]) {
        const result = run(`act query:
    our get: () -> int
my inner${parameter} = catch f(): query::get(), k -> k 1
catch inner ${argument}: query::get(), k -> k 2`);
        assert.equal(result.error, null);
        assert.deepEqual(result.roots, [expected]);
    }
}

// A declared operation row is latent until application. Catching the
// requested key does not remove another family's declared row or send it.
const operationReturnRow = `type answer = int
act query:
    our get: () -> [spare, spare, query] (answer)
act spare:
    our note: () -> int
pub saved = query::get
pub called() = saved()
pub delayed(): [] int = {my f = query::get; 7}
pub residual() = catch query::get():
    query::get(), _ -> 42
delayed()
residual()
catch (catch called():
    query::get(), k -> {say 5; k 5}
):
    spare::note(), _ -> {say 99; 99}`;
const returnedRow = run(operationReturnRow);
assert.equal(returnedRow.error, null);
assert.deepEqual(returnedRow.types, [
    ["saved", "() -> [query, spare] int"],
    ["called", "() -> [query, spare] int"],
    ["delayed", "() -> int"],
    ["residual", "() -> [spare] int"],
]);
assert.deepEqual(returnedRow.roots, ["7", "42", "5"]);
assert.equal(returnedRow.stdout, "5\n");
const emptyReturnRow = run(operationReturnRow.replace("[spare, spare, query]", "[]"));
assert.equal(emptyReturnRow.error, null);
assert.deepEqual(emptyReturnRow.types, [
    ["saved", "() -> [query] int"],
    ["called", "() -> [query] int"],
    ["delayed", "() -> int"],
    ["residual", "() -> int"],
]);
assert.deepEqual(emptyReturnRow.roots, returnedRow.roots);
assert.equal(emptyReturnRow.stdout, returnedRow.stdout);
assert.equal(run(operationReturnRow.replace("pub residual() =", "pub residual(): [] int ="))
    .error.message, "InconsistentTypes");
assert.ok(run(operationReturnRow.replace("[spare, spare, query]", "[std::io::console::out]")).error);

// A module's ordinary function cannot stand in for a standard operation.
const branchExport = "std::control::nondet::branch";
const capturedBranch = `catch ${branchExport}():
    ${branchExport}(), k -> k true`;
assert.equal(run(capturedBranch).error, null);
assert.deepEqual(run(capturedBranch).roots, ["true"]);
const shadowedModule = "mod nondet:\n    pub branch() = false\n";
assert.deepEqual(run(shadowedModule + "nondet::branch()").roots, ["false"]);
const shadowedArm = "catch nondet::branch():\n    nondet::branch(), k -> k true";
const shadowedBranch = run(shadowedModule + shadowedArm);
assert.equal(shadowedBranch.error.message, "InvalidHandler");
assert.deepEqual(run(shadowedModule + capturedBranch).roots, ["true"]);
const sameBranch = `mod nondet:
    pub use ${branchExport}
`;
assert.deepEqual(run(sameBranch + shadowedArm).roots, ["true"]);
const differentBranch = sameBranch.replace(branchExport, "std::control::nondet::reject as branch");
assert.equal(run(differentBranch + shadowedArm).error.message, "InvalidHandler");
assert.ok(run(capturedBranch.replace(
    `\n    ${branchExport}`, "\n    missing::nondet::branch")).error);

// Qualified arms follow the exact declaration through renamed exports.
const renamedOperation = `mod front:
    pub use ${branchExport} as choose
`;
const renamedArm = `catch front::choose():
    front::choose(), k -> k true`;
assert.deepEqual(run(renamedOperation + renamedArm).roots, ["true"]);
assert.deepEqual(run(renamedOperation + `mod back:
    pub use front::choose as quoted
catch back::quoted():
    back::quoted(), k -> k true`).roots, ["true"]);
const renamedPattern = `catch ${branchExport}():
    front::choose(), k -> k true`;
assert.equal(run(renamedOperation.replace("pub use", "use") + renamedPattern).error.message,
    'Unknown("choose")');
assert.equal(run(renamedOperation.replace("::branch", "::guard") + renamedPattern).error.message,
    'Unknown("front")');

// Grouped operation endpoints keep the scalar or unit type and its effect.
const atomicOperation = `type score = int
type label = str
act exchange:
    our show: signature
pub send n = exchange::show n
catch send 7:
    exchange::show n, k -> k "%{n}!"`;
for (const signature of ["int -> str", "((int)) -> (str)", "(score) -> ((label))"]) {
    const source = atomicOperation.replace("signature", signature);
    const result = run(source);
    assert.equal(result.error, null);
    assert.deepEqual(result.types, [["send", "int -> [exchange] str"]]);
    assert.deepEqual(result.roots, ['"7!"']);
    for (const wrong of [
        source.replace("= exchange::show n", "= exchange::show true"),
        source.replace('k "%{n}!"', "k true"),
    ]) {
        assert.equal(run(wrong).error.message, "InconsistentTypes");
    }
}
assert.ok(run(atomicOperation.replace("signature", "((score,)) -> ((label))")).error);
const deferredUnit = `type empty = unit
act tick:
    our pulse: ((())) -> ((empty))
pub defer = tick::pulse
my ignore f = 7
ignore defer`;
const deferredResult = run(deferredUnit);
assert.equal(deferredResult.error, null);
assert.deepEqual(deferredResult.types, [["defer", "() -> [tick] ()"]]);
assert.deepEqual(deferredResult.roots, ["7"]);
assert.deepEqual(run(deferredUnit + "\ncatch defer(): tick::pulse(), k -> k ()").roots, ["7", "()"]);
assert.match(run(deferredUnit + "\ndefer()").error.message, /^Unhandled\(/);

const bad = "// 編集 🦋\nunknown";
const { error } = run(bad);
assert.equal(Buffer.from(bad).subarray(error.start, error.end).toString(), "unknown");
assert.equal(error.related, undefined);
const mismatch = "// 編集 🦋\nmy x: int = true";
const problem = run(mismatch).error;
assert.equal(problem.message, "InconsistentTypes");
assert.deepEqual(
    problem.related.map(({role, origin, ty, start, end}) =>
        [role, origin, ty, Buffer.from(mismatch).subarray(start, end).toString()]),
    [
        ["expected", "type_annotation", "int", "int"],
        ["actual", "expression", "bool", "true"],
    ],
);
const call = "my f(x) = if x: 1 else: 2\nf(42)";
assert.deepEqual(
    run(call).error.related.map(({role, start, end}) => [role, call.slice(start, end)]),
    [["expected", "x"], ["actual", "42"], ["callee", "f"]],
);
const listen = read("../../../examples/10_effect_handler.yu").toString();
const log = run(listen);
assert.equal(log.error, null);
assert.deepEqual(log.roots, ['(9, "3\\n6\\n")']);
assert.equal(log.stdout, "");
assert.deepEqual(JSON.parse(playground.rerun(listen)), {...log, cached: true});
const piped = run(`act ask:
    our get: () -> int
my h(n: int, x: [ask] _) = catch x:
    ask::get(), k -> k n | h (n+1)
ask::get() + ask::get() | h 20`);
assert.equal(piped.error, null);
assert.deepEqual(piped.roots, ["41"]);
const partial = listen.replace('listen add_and_say() ""', 'my start = add_and_say() | listen\nstart ""');
assert.notEqual(partial, listen);
assert.deepEqual(run(partial).roots, log.roots);
for (const [file, expected] of [
    ["../examples/yulang2-effects.yu", "42\n"],
    ["../../../examples/playground/nondet-queue.yu", "just (3, 4, 5)\n"],
    ["../../../examples/playground/list-update.yu", "[2, 6, 4]\n"],
    ["../../../examples/playground/string-match.yu", "GET color\nSET color = deep-blue\nuser alice\nunknown\n"],
    ["../../../examples/playground/config.yu", "(port, just 8080)\n(service, just \"api\")\n"],
]) {
    const source = read(file).toString();
    for (const cached of [false, true]) {
        const output = run(source);
        assert.equal(output.cached, cached);
        assert.equal(output.replayed, cached);
        assert.equal(output.error, null);
        assert.equal(output.stdout, expected);
        if (cached) {
            assert.deepEqual(JSON.parse(playground.rerun(source)), {...output, replayed: false});
        }
    }
}
// The named selector suspends first. Resuming it in opposite branches
// changes which side of the marker contains the forwarded write.
for (const [choice, expected] of [["silent else: id", "9\n7\n"], ["id else: silent", "7\n9\n"]]) {
    const output = run(`act sel:
    our pick: () -> bool
my silent (x:[out] _)=catch x: out::write _,k -> silent(k())
my id x=x
our h {on=true}=if on: ${choice}
our log ()=h(say 7,on=sel::pick())
my both(x:[sel] _)=catch x: sel::pick(),k -> {k true; say 9; k false}
both (log ())`);
    assert.equal(output.error, null);
    assert.deepEqual(output.types, [["h", "{on?: bool} -> 'a ['e[out, 'e]] -> ['e] 'a"],
        ["log", "() -> [out, sel] ()"]]);
    assert.equal(output.stdout, expected);
    assert.deepEqual(output.roots, ["()"]);
}
// The trailing comma keeps its callback in position 0 of a tuple.
const singletonCallback = String.raw`act observe:
    our ask: (() -> int,) -> int
pub send(n:int) = observe::ask ((\() -> n),)
my handle(a:[observe] _) = catch a:
    observe::ask (f,), k -> k (f() + 1)
handle (send 7)
handle (send 30)`;
const singletonPayload = run(singletonCallback);
assert.equal(singletonPayload.error, null);
assert.deepEqual(singletonPayload.types, [["send", "int -> [observe] int"]]);
assert.deepEqual(singletonPayload.roots, ["8", "31"]);
const nakedCallback = singletonCallback.replace(String.raw`((\() -> n),)`, String.raw`(\() -> n)`)
    .replace("(f,),", "f,");
assert.equal(run(nakedCallback).error.message, "InconsistentTypes");
assert.deepEqual(run(nakedCallback.replace("int,) ->", "int) ->")).roots, singletonPayload.roots);
assert.equal(run(singletonCallback.replace("-> n),", "-> true),")).error.message, "InconsistentTypes");
const abstractSingleton = singletonCallback.replace("() -> int,", "() -> ['e] int,");
assert.equal(run(abstractSingleton).error.message, "InconsistentTypes");
assert.deepEqual(run(abstractSingleton.replace("k (f() + 1)", "k 5")).roots, ["5", "5"]);

const recordReply = `struct face {axis:int, name:str}
struct twin {axis:int, name:str}
act font:
    our current: () -> face
pub read_face() = font::current()
my first = catch read_face():
    font::current(), k -> k (face {name:"first", axis:7})
    x -> x
my second = catch read_face():
    font::current(), k -> k (face {axis:13, name:"second"})
    x -> x
(first.axis, first.name, second.axis, second.name)`;
const recordResponse = run(recordReply);
assert.equal(recordResponse.error, null);
assert.deepEqual(recordResponse.types, [["read_face", "() -> [font] face"]]);
assert.deepEqual(recordResponse.roots, ['(7, "first", 13, "second")']);
for (const wrong of [
    'twin {axis:7, name:"first"}',
    '{axis:7, name:"first"}',
    'face {axis:false, name:"first"}',
]) {
    const badRecord = run(recordReply.replace('face {name:"first", axis:7}', wrong));
    assert.equal(badRecord.error.message, "InconsistentTypes");
}

const structuralReply = `act ask:
    our reply: () -> {count:int, label:str}
pub receive() = ask::reply()
my work() = {
    my packet = receive()
    [(packet.count,packet.label)]
}
catch work():
    ask::reply(), k -> k ({label:"first", extra:{say "extra";0}, count:1}) + k ({count:3,label:"second"})`;
const structuralResponse = run(structuralReply);
assert.equal(structuralResponse.error, null);
assert.deepEqual(structuralResponse.types, [["receive", "() -> [ask] {count: int, label: str}"]]);
assert.equal(structuralResponse.stdout, "extra\n");
assert.deepEqual(structuralResponse.roots, ['[(1, "first"), (3, "second")]']);
for (const wrong of ["{count:3,}", '{count:false,label:"second"}', '(3,"second")']) {
    const invalid = run(structuralReply.replace('{count:3,label:"second"}', wrong));
    assert.equal(invalid.error.message, "InconsistentTypes");
}

const shallowConsole = `our log x=say x
our relay (a:[out] _)=catch a: out::write s,k -> {k ();k ()}
our main ()=relay {log 1; log 2}
main ()`;
for (const cached of [false, true]) {
    const output = run(shallowConsole);
    assert.equal(output.cached, cached);
    assert.equal(output.error, null);
    assert.deepEqual(output.types, [["log", "'a -> [out] () where 'a: Display"],
        ["relay", "'a ['r[out]] -> ['r] 'a"], ["main", "() -> [out] ()"]]);
    assert.equal(output.stdout, "2\n2\n");
    assert.deepEqual(output.roots, ["()"]);
}
for (const cached of [false, true]) {
    const output = run("say 42\nsay: 1 / 0");
    assert.equal(output.cached, cached);
    assert.equal(output.replayed, false);
    assert.equal(output.stdout, "42\n");
    assert.equal(output.error.message, "division by zero");
}
// A wrap's success branch has the same nominal error family as its failure branch.
const wrappedFamily = read("../../../crates/yu-core/tests/fixtures/wrapped-error-family.yu").toString("utf8");
const wrappedOutput = "ok 7\nok 8\nok 9\nok 10\nok 11\n19\nok 12\n";
const wrappedGood = run(wrappedFamily);
assert.equal(wrappedGood.error, null);
assert.equal(wrappedGood.stdout, wrappedOutput);
const wrappedType = wrappedFamily.indexOf("result int origin::bad") + "result int ".length;
const wrongWrapped = edit(wrappedType, wrappedType + "origin::bad".length, "other::bad");
assert.equal(wrongWrapped.error.message, "InconsistentTypes");
assert.equal(wrongWrapped.stdout, "");
const freshWrapped = new Playground();
try {
    assert.deepEqual(wrongWrapped.error, JSON.parse(freshWrapped.run(wrappedFamily.replace("result int origin::bad", "result int other::bad"))).error);
} finally {
    freshWrapped.free();
}
// A failed edit must leave the same accepted error identity available.
const wrappedValue = wrappedFamily.indexOf("origin::bad::wrap: 7") + "origin::bad::wrap: ".length;
assert.equal(edit(wrappedValue, wrappedValue + 1, "6").stdout, wrappedOutput.replace("ok 7", "ok 6"));
assert.equal(edit(wrappedValue, wrappedValue + 1, "7").stdout, wrappedOutput);
for (const errorType of ["(origin::bad int)", "absent"]) {
    assert.ok(run(wrappedFamily.replace("result int origin::bad", "result int " + errorType)).error);
}

// Reference centers and generic nominal payloads distinguish resolved types from spellings.
for (const c of ['reference-sequence-heads', 'lexical-type-centers', 'lexical-nominal-and-dense'].flatMap(name =>
    JSON.parse(read(`../../../crates/yu-core/tests/fixtures/${name}.json`)))) {
    const source = "// 型の照合 🦋\n" + c.source;
    const result = run(source);
    if (c.error) {
        assert.equal(result.error?.message, c.error, c.name);
        const start = Buffer.byteLength(source.slice(0, source.lastIndexOf(c.span)));
        assert.deepEqual([result.error.start, result.error.end], [start, start + Buffer.byteLength(c.span)], c.name);
        assert.equal(result.stdout, "", c.name);
    } else {
        assert.equal(result.error, null, c.name);
        assert.deepEqual(result.types, c.types, c.name);
        assert.equal(result.stdout, c.stdout, c.name);
    }
}

// A wrapped result's bare arms resolve at the written scope, not by their spelling.
const wrappedPatterns = read("../../../crates/yu-core/tests/fixtures/wrapped-result-patterns.yu").toString("utf8");
const wrappedPatternOutput = "7\n5\nok 7\n13\n";
const clearPattern = run(wrappedPatterns);
assert.equal(clearPattern.error, null);
assert.equal(clearPattern.stdout, wrappedPatternOutput);
const beforePattern = wrappedPatterns.indexOf("error bad:");
const conflictPattern = edit(beforePattern, beforePattern, "use other::*\n");
assert.equal(conflictPattern.error.message, 'Ambiguous("ok")');
assert.equal(conflictPattern.stdout, "");
const coldPattern = new Playground();
try {
    assert.deepEqual(conflictPattern.error, JSON.parse(coldPattern.run(wrappedPatterns.replace("error bad:", "use other::*\nerror bad:"))).error);
} finally {
    coldPattern.free();
}
assert.equal(run(wrappedPatterns).stdout, wrappedPatternOutput);

// A known missing record field affects selection, not guard/body checking.
const missingCaseField = "our pick()=case {}: {x:_} -> {say 9; 7}, _ -> 0\npick()";
const missedRecord = run(missingCaseField);
assert.equal(missedRecord.error, null);
assert.deepEqual(missedRecord.types, [["pick", "() -> [out] int"]]);
assert.deepEqual(missedRecord.roots, ["0"]);
assert.equal(missedRecord.stdout, "");
const missedBody = missingCaseField.indexOf("say 9");
const badMissedField = edit(missedBody, missedBody + 5, "absent_body");
const coldMissedField = JSON.parse(new Playground().run(missingCaseField.replace("say 9", "absent_body")));
assert.deepEqual(badMissedField.error, coldMissedField.error);
assert.equal(badMissedField.error.message, 'Unknown("absent_body")');
assert.equal(badMissedField.stdout, "");

// A role default is checked at its declaration, even if unused or overridden.
const defaultFormal = read("../../../crates/yu-core/tests/fixtures/grouped-role-default.yu").toString("utf8");
assert.equal(run(defaultFormal).stdout, "(true, false)\n");
const defaultOverridden = defaultFormal.replace("say:", "    our x.ne y = false\nsay:");
assert.equal(run(defaultOverridden).stdout, "(false, false)\n");
for (const source of [defaultFormal, defaultOverridden, defaultFormal.split("impl Eq")[0] + "say 42"]) {
    const bad = run(source.replace("((b))", "nil").replace("a.eq b", "a.eq nil"));
    assert.equal(bad.error.message, "Unsupported(IdentifierPattern)");
    assert.equal(bad.stdout, "");
}

// Two projected arguments keep their original named slots under grouping.
const groupedProjection = read("../../../crates/yu-core/tests/fixtures/grouped-projected-role-arguments.yu").toString("utf8");
const groupedProjectionOutput = "left|right\nfirst|second\n";
assert.equal(run(groupedProjection).stdout, groupedProjectionOutput);
const projectedRight = groupedProjection.indexOf("((r))");
const duplicateProjected = edit(projectedRight, projectedRight + "((r))".length, "((l))");
assert.equal(duplicateProjected.error.message, 'Duplicate("l")');
assert.equal(duplicateProjected.stdout, "");
const freshProjection = new Playground();
try {
    assert.deepEqual(duplicateProjected.error, JSON.parse(freshProjection.run(groupedProjection.replace("((r))", "((l))"))).error);
} finally {
    freshProjection.free();
}
assert.equal(edit(projectedRight, projectedRight + "((r))".length, "r").stdout, groupedProjectionOutput);
assert.equal(edit(projectedRight, projectedRight + 1, "((r))").stdout, groupedProjectionOutput);

// Key formals are checked before the direct-field optimization.
const keyedFormal = `use std::list::*
struct box 'a {value: 'a} with:
    impl Index int:
        type value = 'a
        our b.index ((i)) = b.value
my b=box {value:7}
say: b[3]`;
assert.equal(run(keyedFormal).stdout, "7\n");
for (const formal of ["true", "(false)", "nil"]) {
    const source = keyedFormal.replace("((i))", formal);
    for (const bad of [source, source.replace("say: b[3]", "say 1")]) {
        const output = run(bad);
        assert.equal(output.error.message, "Unsupported(IdentifierPattern)");
        assert.equal(output.stdout, "");
    }
}

// A written required field cannot acquire a default from its formal.
const optionalFormal = "pub f ({a=0}: {a?:int})=a\nsay: f {a:3,}";
assert.equal(run(optionalFormal).stdout, "3\n");
const atOptional = optionalFormal.indexOf("a?");
const rejectedFormal = edit(atOptional + 1, atOptional + 2, "");
assert.equal(rejectedFormal.error.message, "InconsistentTypes");
assert.equal(rejectedFormal.stdout, "");
const coldRequiredFormal = run(optionalFormal.replace("a?", "a"));
assert.deepEqual(rejectedFormal.error, coldRequiredFormal.error);
assert.equal(run("pub f ({a=0}: {a:int})=a").error.message, "InconsistentTypes");
assert.equal(run(optionalFormal).stdout, "3\n");
for (const nested of [
  "pub f ({cfg:{a=0}}: {cfg:{a?:int}})=a\nsay: f {cfg:{a:3,},}",
  "pub f (({a=0}, n): ({a?:int},int))=a\nsay: f ({a:3,},8)",
]) {
  assert.equal(run(nested).stdout, "3\n");
  const pos = nested.indexOf("?");
  const bad = edit(pos, pos + 1, "");
  assert.equal(bad.stdout, "");
  assert.equal(bad.error.message, "InconsistentTypes");
  const cold = new Playground();
  try {
    assert.deepEqual(bad.error, JSON.parse(cold.run(nested.replace("?", ""))).error);
  } finally {
    cold.free();
  }
  // A failed edit retains the last accepted source, including the '?'.
  const value = nested.indexOf("a:3") + 2;
  assert.ok(value > 1);
  assert.equal(edit(value, value + 1, "4").stdout, "4\n");
  assert.equal(edit(value, value + 1, "3").stdout, "3\n");
}


console.log("Wasm prelude, nesting, recovery, UTF-8 ranges, replay and fresh execution passed.");
