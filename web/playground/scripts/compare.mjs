// One process and one precompiled module per implementation. Each pair
// gets fresh instances. No browser, bundler, network or disk in a sample.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { performance } from "node:perf_hooks";
import { familySource, familyTypes } from "./family-rows.mjs";
import { armCase, armGuardCase, armGuardTypes, armTypes, choiceTypes, guardCase, guardTypes, junctionGuardTypes, multiplicityCase, shotsCase, shotsTypes } from "./multiplicity.mjs";
import { localEchoSource, localEchoTypes } from "./local-echo.mjs";

if (!process.argv[2]) throw new Error("Expected the Yulang2 wasm-bindgen output directory");
const legacy = pathToFileURL(resolve(process.argv[2], "wasm.js"));
const candidate = new URL("../src/wasm/yu_playground.js", import.meta.url);
function load(glue) {
    const bytes = readFileSync(new URL(glue.href.replace(/\.js$/, "_bg.wasm")));
    return {glue, module: new WebAssembly.Module(bytes), bytes: bytes.length};
}

const builds = {legacy: load(legacy), candidate: load(candidate)};
const standard = [
    ["console", "../../../examples/playground/console.yu", "1 + 2", "hello from Yulang\n3\n"],
    ["list", "../../../examples/playground/list-update.yu", "= 6", "[2, 6, 4]\n"],
    ["effect", "../examples/yulang2-effects.yu", "k 42", "42\n"],
    ["types", "../../../examples/playground/types.yu", "id 42", "(42, Yulang)\n"],
].map(([label, path, initial, expected]) => {
    const source = readFileSync(new URL(path, import.meta.url), "utf8");
    assert.ok(source.includes(initial));
    const edits = Array.from({length: 5}, (_, index) => {
        const value = 10 + index;
        const before = initial.split(" ").at(-1);
        const after = label === "console" ? value + 1 : value;
        return [source.replace(initial, initial.replace(before, String(value))),
            expected.replace(label === "console" ? "3" : before, String(after))];
    });
    return {label, source, expected, edits};
});

function searchCases() {
    const inputs = [
        ["choices", "../examples/yulang2-nondet-list.yu", "2, 3]", n => "2, " + n + "]",
            n => `[5, 6, 7, 6, 7, 8, ${n+4}, ${n+5}, ${n+6}]\n`],
        ["tour", "../../../examples/showcase.yu", "x: 3,", n => "x: " + n + ",",
            n => [
                n * n + 16,
                "[(3, 4, 5), (5, 12, 13), (6, 8, 10), (9, 12, 15)]",
                "every left dominated",
                "[[ok] hello, [err 404], ...]",
                "[111, 11, 101, 1, 110, 10, 100, 0]",
                "",
            ].join("\n")],
    ];
    return inputs.map(([label, path, before, after, expected]) => {
        const source = readFileSync(new URL(path, import.meta.url), "utf8");
        assert.equal(source.split(before).length, 2);
        const edits = [10, 11, 12, 13, 14].map(n => [source.replace(before, after(n)), expected(n)]);
        return {label, source, expected: expected(3), edits};
    });
}

function stateCase() {
    const source = readFileSync(new URL("../../../examples/10_effect_handler.yu", import.meta.url), "utf8");
    const before = "my a = 1 + 2";
    assert.equal(source.split(before).length, 2);
    const expected = n => `(${2*n+7}, "${n+2}\\n${n+5}\\n")`;
    const edits = [10, 11, 12, 13, 14].map(n =>
        [source.replace(before, `my a = ${n} + 2`), expected(n)]);
    return {label: "listen", source, expected: expected(1), edits};
}

function onceCase() {
    const source = readFileSync(new URL("../../../examples/06_undet_once.yu", import.meta.url), "utf8");
    assert.equal(source.split("each 1..").length, 2);
    const edits = [2, 3, 4, 5, 6].map(n => [
        source.replace("each 1..", "each " + n + ".."),
        n <= 3 ? "just (3, 4, 5)" : "just (6, 8, 10)",
    ]);
    return {label: "once", source, expected: "just (3, 4, 5)", edits};
}

function consoleCase() {
    const source = `our log x=say x
my listen (a:[out] _) = catch a:
    out::write s,k -> s
    _ -> ""
our main ()=listen (log 42)
main ()`;
    const edits = Array.from({length: 5}, (_, i) =>
        [source.replace("42", String(i + 10)), JSON.stringify((i + 10) + "\n")]);
    return {label: "console-handler", source, expected: JSON.stringify("42\n"), edits};
}

function capturedCase() {
    const source = `act ask:
    our get: () -> int
    our stop: () -> int
my h (a:[ask] _) = catch a:
    ask::get(), k -> {my f=h(k 4); \\x -> f x + 1}
    ask::stop(), _ -> (\\x -> x*10)
our run c = h(({my n=ask::get(); my m=if c: ask::stop() else: 1; \\x -> n + m + x}), 3)
(run false,run true)`;
    const edits = [10, 11, 12, 13, 14].map(n => [source.replace("k 4", "k " + n), `(${n+5}, 31)`]);
    return {label: "captured", source, expected: "(9, 31)", edits};
}

function familyRowsCase() {
    const edits = [10, 11, 12, 13, 14].map(n => [familySource.replace("run 2 7", "run 2 " + n), "[" + n + ", 2]"]);
    return {label: "family-rows", source: familySource, expected: "[7, 2]", edits};
}

function localEchoCase() {
    const expected = n => `[${n}, ${n}, ${n}, ${n}]`;
    const edits = [10, 11, 12, 13, 14].map(n => [localEchoSource.replace("run 7", "run " + n), expected(n)]);
    return {label: "local-echo", source: localEchoSource, expected: expected(7), edits};
}

function listPortsCase() {
    const source = `act batch:
    our change: list int -> list int
our h (a:[batch] list int) = catch a: batch::change xs,k -> h (k (xs + [1])) + h (k (xs + [2]))
our work n={my xs=batch::change [n]; batch::change xs}
our use_it n=h (work n)
use_it 7`;
    const expected = n => `[${n}, 1, 1, ${n}, 1, 2, ${n}, 2, 1, ${n}, 2, 2]`;
    const edits = [10, 11, 12, 13, 14].map(n => [source.replace("use_it 7", "use_it " + n), expected(n)]);
    return {label: "list-ports", source, expected: expected(7), edits};
}

function indexCase() {
    const source = `use std::list::*
our at xs i=xs[i]
our run (n:int)=at [n, n+1] 1
run 4`;
    const edits = [10, 11, 12, 13, 14].map(n => [source.replace("run 4", "run " + n), String(n + 1)]);
    return {label: "index", source, expected: "5", edits};
}

function freshStateCase(payload) {
    if (payload) {
        const source = `act feed:
    our push: int -> int
my one ()=1
my h(f,x:[feed] _)=catch x:
    feed::push n, k -> h((\\_ -> f () * 10 + n),k (f ()))
our run n=h(one,feed::push(n)*10000+feed::push(n+1)*100+feed::push(n+2))
run 4`;
        const edits = [10, 11, 12, 13, 14].map(n =>
            [source.replace("run 4", "run " + n), String(11101 + 111*n)]);
        return {label: "payload-state", source, expected: "11545", edits};
    }
    const source = `act ask:
    our get: () -> int
my one ()=1
my h(f,n:int,x:[ask] _)=catch x:
    ask::get(), k -> h((\\_ -> f () + n),n+1,k (f ()))
our run n=h(one,n,ask::get()*10000+ask::get()*100+ask::get())
run 4`;
    const edits = [10, 11, 12, 13, 14].map(n =>
        [source.replace("run 4", "run " + n), String(10102 + 102*n)]);
    return {label: "fresh-state", source, expected: "10510", edits};
}

function callbackStateCase(mixed) {
    const params = mixed ? "f: int -> [ask] int,g" : "f,g";
    const source = `act ask:
    our get: () -> int
my h(${params},x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f 5))
our run a b=h((\\x -> x+a),(\\x -> x+b),ask::get()*100+ask::get())
(run 1 2, run 3 4)`;
    const edits = [10, 11, 12, 13, 14].map(n =>
        [source.replace("f 5", "f " + n), `(${101*n+102}, ${101*n+304})`]);
    return {label: mixed ? "mixed-state" : "callback-state", source, expected: "(607, 809)", edits};
}

function replyCase() {
    const source = `act ask:
    our get: () -> int
    our next_value: () -> int
my h (x:[ask] _) = catch x:
    ask::get(), k -> h (k (ask::next_value()))
    ask::next_value(), j -> h (j 2) + h (j 3)
our run () = h (ask::get() + ask::get())
run ()`;
    // Four leaves choose each response twice per position.
    const edits = [10, 11, 12, 13, 14].map(n => [source.replace("j 3", "j " + n), String(4 * (2 + n))]);
    return {label: "reply", source, expected: "20", edits};
}

function foldCase() {
    const source = n => `our total xs = xs.fold 0 (\\s x -> s+x)\ntotal (1..${n})`;
    const sum = n => String(n * (n + 1) / 2);
    const edits = [1001, 1002, 1003, 1004, 1005].map(n => [source(n), sum(n)]);
    return {label: "fold", source: source(1000), expected: sum(1000), edits};
}

function loopCase() {
    const source = n => `our visit xs (f: _ -> [loop] _) = loop::for_in xs f
my go n =
    my $count = 0
    my step x =
        &count = $count + 1
        if $count < 5: redo
        if x == n: last
        next
    visit (1..2000) step
    $count
go ${n}`;
    const visits = n => String(n + 4);
    const edits = [101, 102, 103, 104, 105].map(n => [source(n), visits(n)]);
    return {label: "loop", source: source(100), expected: visits(100), edits};
}

function textCases() {
    // Both profiles have scalar string indexing, length, and equality.
    const section = n => `my section(s: str) = std::text::str::index_range_raw s 1 (s.len - 1)
my name = section "[サービス ${n}]"
say name
say (name == "サービス 1")
`;
    const name = n => `サービス ${n}\n${n === 1}\n`;
    const config = readFileSync(new URL("../../../examples/playground/config.yu", import.meta.url), "utf8");
    assert.equal(config.split("8080").length, 2);
    const lines = port => `(port, just ${port})\n(service, just "api")\n`;
    const changes = [2, 3, 4, 5, 6];
    return [
        {label: "section", source: section(1), expected: name(1), edits: changes.map(n => [section(n), name(n)])},
        {label: "config", source: config, expected: lines(8080), fullLibrary: true,
            edits: changes.map(n => [config.replace("8080", String(8080 + n)), lines(8080 + n)])},
    ];
}

const search = process.argv[3] === "--search";
const state = process.argv[3] === "--state";
const once = process.argv[3] === "--once";
const text = process.argv[3] === "--text";
const fold = process.argv[3] === "--fold";
const loop = process.argv[3] === "--loop";
const captured = process.argv[3] === "--captured";
const consoleHandler = process.argv[3] === "--console-handler";
const reply = process.argv[3] === "--reply";
const mixedState = process.argv[3] === "--mixed-state";
const payloadState = process.argv[3] === "--payload-state";
const freshState = payloadState || process.argv[3] === "--fresh-state";
const callbackState = mixedState || process.argv[3] === "--callback-state";
const indexing = process.argv[3] === "--index";
const listPorts = process.argv[3] === "--list-ports";
const familyRows = process.argv[3] === "--family-rows";
const multiplicity = process.argv[3] === "--multiplicity";
const guard = process.argv[3] === "--guard-replay";
const armJunction = process.argv[3] === "--arm-junction";
const armGuard = armJunction || process.argv[3] === "--arm-guard";
const armBody = process.argv[3] === "--arm-body";
const shots = process.argv[3] === "--user-shots";
const localEcho = process.argv[3] === "--local-echo";
const roots = state || once || fold || loop || captured || consoleHandler || reply || callbackState || freshState || indexing || listPorts || localEcho || familyRows || multiplicity || guard || shots || armBody || armGuard;
const checkReplay = search || text || roots;
const cases = armGuard ? [armGuardCase(armJunction)] : armBody ? [armCase()] : shots ? [shotsCase()] : guard ? [guardCase()] : multiplicity ? [multiplicityCase()] : familyRows ? [familyRowsCase()] : localEcho ? [localEchoCase()] : listPorts ? [listPortsCase()] : indexing ? [indexCase()] : freshState ? [freshStateCase(payloadState)] : callbackState ? [callbackStateCase(mixedState)] : reply ? [replyCase()] : consoleHandler ? [consoleCase()] : captured ? [capturedCase()] : loop ? [loopCase()] : fold ? [foldCase()] : text ? textCases() : once ? [onceCase()] : state ? [stateCase()] : search ? searchCases() : standard;
const repeats = search ? 5 : 32;
const records = [];
const start = performance.now();

async function measure(build, sample) {
    const {glue, module} = builds[build];
    const api = await import(glue.href + "?sample=" + sample);
    api.initSync({module});
    const session = build === "candidate" ? new api.Playground() : null;
    function run(source) {
        return session ? JSON.parse(session.run(source)) : api.run(source, "en");
    }
    function verify(out, expected) {
        assert.ok(session ? !out.error : out.ok, JSON.stringify(out.error ?? out.diagnostics));
        if (fold && session) {
            assert.deepEqual(out.types, [["total", "'a -> ('b | int) where 'a: Fold(item = ('b & float))"]]);
        }
        if (loop && session) {
            assert.deepEqual(out.types, [["visit", "'a -> ('b -> ['e[loop]] any) -> ['e] () where 'a: Fold(item = 'b)"]]);
        }
        if (captured) {
            assert.deepEqual(session ? out.types : out.types.map(({name, ty}) => [name, ty]), [["run", "bool -> int"]]);
        }
        if (consoleHandler) {
            assert.deepEqual(session ? out.types : out.types.map(({name, ty}) => [name, ty]),
                [["log", "'a -> [out] () where 'a: Display"], ["main", "() -> str"]]);
        }
        if (reply) {
            assert.deepEqual(session ? out.types : out.types.map(({name, ty}) => [name, ty]), [["run", "() -> int"]]);
        }
        if (callbackState) {
            assert.deepEqual(session ? out.types : out.types.map(({name, ty}) => [name, ty]), [["run", "int -> int -> int"]]);
        }
        if (freshState) {
            assert.deepEqual(session ? out.types : out.types.map(({name, ty}) => [name, ty]), [["run", "int -> int"]]);
        }
        if (multiplicity) {
            assert.deepEqual(session ? out.types : out.types.map(({name, ty}) => [name, ty]), choiceTypes(!!session));
        }
        if (armGuard) {
            const types = armJunction ? junctionGuardTypes : armGuardTypes(!!session);
            assert.deepEqual(session ? out.types : out.types.map(({name, ty}) => [name, ty]), types);
        }
        if (armBody) {
            assert.deepEqual(session ? out.types : out.types.map(({name, ty}) => [name, ty]), armTypes(!!session));
        }
        if (shots) {
            assert.deepEqual(session ? out.types : out.types.map(({name, ty}) => [name, ty]), shotsTypes(!!session));
        }
        if (guard) {
            assert.deepEqual(session ? out.types : out.types.map(({name, ty}) => [name, ty]), guardTypes(!!session));
        }
        if (familyRows) {
            assert.deepEqual(session ? out.types : out.types.map(({name, ty}) => [name, ty]), familyTypes(!!session));
        }
        if (localEcho) {
            assert.deepEqual(session ? out.types : out.types.map(({name, ty}) => [name, ty]), localEchoTypes(!!session));
        }
        if (listPorts) {
            const h = session ? "list int [batch, 'r] -> ['r] list int" : "list int [batch; 'a] -> ['a] list int";
            assert.deepEqual(session ? out.types : out.types.map(({name, ty}) => [name, ty]),
                [["h", h], ["work", "int -> [batch] list int"], ["use_it", "int -> list int"]]);
        }
        if (indexing) {
            assert.deepEqual(session ? out.types : out.types.map(({name, ty}) => [name, ty]),
                [["at", "'a -> 'b -> 'c where 'a: Index('b, value = 'c)"], ["run", "int -> int"]]);
        }
        if (roots) {
            assert.equal(out.stdout, "");
            const prefix = once && session ? "opt::" : "";
            assert.deepEqual(session ? out.roots : out.results.map(r => r.value), [prefix + expected]);
            return;
        }
        // Each example prints exactly one line per write. The old
        // playground numbers writes, while the new worker uses CLI stdout.
        let index = 0;
        const numbered = expected.replace(/^.+/gm, line => "Out " + (++index) + ": " + line);
        assert.equal(out.stdout, session ? expected : numbered);
    }
    function record(label, count, elapsed) {
        records.push({build, sample, label, count, us: elapsed * 1000 / count});
    }
    const first = run(cases[0].source);
    verify(first, cases[0].expected);
    for (let j = 0; j < cases.length; j++) {
        const item = cases[(sample + j) % cases.length];
        if (item.fullLibrary) {
            if (!session) continue;
            verify(run(item.source), item.expected);
        }
        const {label, edits} = item;
        let elapsed = 0;
        for (const [source, expected] of edits) {
            const t = performance.now();
            const output = run(source);
            elapsed += performance.now() - t;
            verify(output, expected);
            if (session) assert.equal(output.cached, false);
            if (session && checkReplay) assert.equal(output.replayed, false);
        }
        record(label + "/edit", edits.length, elapsed);
        const [source, expected] = edits.at(-1);
        elapsed = 0;
        for (let i = 0; i < repeats; i++) {
            const t = performance.now();
            const output = run(source);
            elapsed += performance.now() - t;
            verify(output, expected);
            if (session) assert.equal(output.cached, true);
            if (session && checkReplay) assert.equal(output.replayed, true);
        }
        record(label + "/repeat", repeats, elapsed);
        if (session && checkReplay) {
            // The legacy API cannot force a fresh VM on an image hit.
            elapsed = 0;
            for (let i = 0; i < repeats; i++) {
                const t = performance.now();
                const output = JSON.parse(session.rerun(source));
                elapsed += performance.now() - t;
                verify(output, expected);
                assert.equal(output.cached, true);
                assert.equal(output.replayed, false);
            }
            record(label + "/vm", repeats, elapsed);
        }
    }
    session?.free();
}

for (let sample = 0; sample <= 3; sample++) {
    const order = sample % 2 ? ["candidate", "legacy"] : ["legacy", "candidate"];
    for (const build of order) await measure(build, sample);
}
const wall = performance.now() - start;
for (const record of records) console.log(JSON.stringify(record));
console.error({wallMs: wall, legacy: builds.legacy.bytes, candidate: builds.candidate.bytes});
for (const label of new Set(records.map(r => r.label))) {
    const columns = [label];
    for (const build of ["legacy", "candidate"]) {
        const [lo, mid, hi] = records
            .filter(r => r.sample > 0 && r.label === label && r.build === build)
            .map(r => r.us).sort((a, b) => a - b).map(n => n.toFixed(2));
        columns.push(mid === undefined ? "—" : mid + " (" + lo + "–" + hi + ")");
    }
    console.error(columns.join(" | "));
}
