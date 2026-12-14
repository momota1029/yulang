// Compare type inspection before and after open row inference. The
// initial build has no scheme, so also compare two equivalent solvers.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

const builds = process.argv.slice(2);
assert.ok(builds.length === 2 || builds.length === 3, "rows.mjs BASE [UNCOMPRESSED] CURRENT");
const resume = process.env.ROWS_RESUME === "1";
const stored = process.env.ROWS_STORED === "1";
const structured = process.env.ROWS_STRUCTURED === "1";
const state = stored || structured || process.env.ROWS_STATE === "1";
const arithmetic = process.env.ROWS_ARITHMETIC === "1";
const reinstall = process.env.ROWS_REINSTALL === "1";
const first = process.env.ROWS_ONCE === "1";
const iterate = first || process.env.ROWS_EACH === "1";
// The pre-Fold baseline already infers the signatures of each and gather.
const typedBaseline = process.env.ROWS_TYPED === "1";
if (typedBaseline) assert.ok(iterate);
const collect = iterate || process.env.ROWS_COLLECT === "1";
const joins = process.env.ROWS_JOINS === "1";
const conditions = process.env.ROWS_CONDITIONS === "1";
const selection = process.env.ROWS_SELECTION === "1";
const returning = process.env.ROWS_RETURN === "1";
const context = process.env.ROWS_CONTEXT === "1";
const executable = resume || state || arithmetic || reinstall || collect || joins || conditions || selection || returning || context;
const rerun = executable && process.env.ROWS_EDIT !== "1";
const ranges = process.env.ROWS_RANGES === "1";
const count = context ? 1000 : joins ? 16 : executable ? 32 : ranges ? 2 : 256;
const products = process.env.ROWS_PRODUCTS === "1";
// Mode 1 compares pre-inference and presence-sensitive builds.
// Mode 2 compares the latter against the arrow contract.
const contract = process.env.ROWS_DEFAULTS === "2";
const defaults = contract || process.env.ROWS_DEFAULTS === "1";
const spreads = process.env.ROWS_SPREADS === "1";
const children = process.env.ROWS_CHILDREN === "1";
const linked = process.env.ROWS_MODULES === "1";
const clauses = process.env.ROWS_CLAUSES === "1";
const fields = process.env.ROWS_FIELDS === "1";
const nested = process.env.ROWS_NESTED === "1";
assert.ok([products, defaults, spreads, children, linked, clauses, fields, resume, state, arithmetic, reinstall, collect, ranges, nested, joins, conditions, selection, returning, context].filter(Boolean).length <= 1);
const names = Array.from({length: count}, (_, i) => "step" + i);
const owner = i => i < count / 2 ? "left" : "right";
const labels = linked ? names.map((name, i) => owner(i) + "::" + name) : names;
const callee = products ? "f.run" : "f";
const cycle = names.map((name, i) => {
    const header = linked && i % (count / 2) === 0 ? `mod ${owner(i)}:\n` : "";
    const prefix = linked ? "    pub" : "our";
    return `${header}${prefix} ${name} f x = if true: ${callee} x else: ${labels[(i+1)%count]} f x`;
}).join("\n");
// Each use opens the same scheme afresh. No top-level call may specialize it.
const records = [
    ["{} {}", "() -> int"],
    ["{} {x:true,}", "() -> bool"],
    ['{x:"a",} {x:true,}', "() -> str"],
    ["{x:1,} {x:true,}", "() -> int"],
];
// No actual record is supplied in these definitions. The field
// remains optional and the result retains both alternatives.
const childCases = [
    ["r = {..r,child:{name:1,}}", "{child?: 'a, ..} -> {child: ('a | {name: int}), ..}"],
    ["{child={name:1,}} = child", "{child?: 'a} -> ('a | {name: int})"],
];
// The handler definitions have no callers. Check the residual operation,
// the guard's own row, product bindings and an unwrapped continuation.
const clauseCases = [
    ["x = catch ask::choose x:\n    ask::choose true, k -> 1", "bool -> [ask] int"],
    ["x = catch ask::choose x:\n    ask::choose b, k if log::guard b -> 1\n    ask::choose _, k -> 2", "bool -> [log] int"],
    ["r = catch ask::pair r:\n    ask::pair {flag:true, n}, k -> n\n    ask::pair {n}, k -> 0", "{flag: bool, n: int} -> int"],
    ["x = catch ask::choose x:\n    ask::choose true, k -> k 1\n    ask::choose _, k -> 2", "bool -> [ask] int"],
];
// No caller supplies the missing keys, Boolean cases or range bounds.
const fieldCases = [
    ["r = catch ask::take r:\n    ask::take {flag:true,opt=log::emit()}, k -> opt\n    ask::take _, k -> 0", "{flag: bool, opt?: int} -> [log] int"],
    ["r = case r: {n} -> n, _ -> 2", "{n?: 'a} -> ('a | int)"],
    ["r = case r:\n    {flag:true,n:(..0)} -> 0\n    {flag:true,n:(1..)} -> 1\n    {flag:false,n:_} -> 2", "{flag: bool, n: int} -> int"],
    ["x = catch ({key:x,}): {key} -> key", "'a -> 'a"],
];
// Both builds can type these nested defaults. The other value
// arms already cover z, so neither n nor flag is required there.
const nestedCases = [
    ["r = case r:\n    {child:{flag:true,n} = {flag:true,n:4},z:_} -> n\n    {z:true} -> 1\n    {z:false} -> 2", "{child?: {flag?: bool, n?: 'a}, z: bool} -> ('a | int)"],
    ["r = catch r:\n    {child:{flag:true,n} = {flag:true,n:log::emit()},z:_} -> n\n    {z:true} -> 1\n    {z:false} -> 2", "{child?: {flag?: bool, n?: 'a}, z: bool} -> [log] ('a | int)"],
    ["r = catch ask::take r:\n    ask::take {child:{flag:true,n} = {flag:true,n:4}}, k -> n", "{child?: {flag: bool, n: int}} -> [ask] int"],
    ["r = catch ask::take r:\n    ask::take {child:{flag:true,n} = {flag:true,n:log::emit()}}, k -> n\n    ask::take _, k -> 0", "{child?: {flag: bool, n: int}} -> [log] int"],
];
// Both builds infer these types. At each cut one range and the
// wildcard survive to test z. No call specializes either function.
function classifier(name, form) {
    const intervals = Array.from({length: 512}, (_, i) => {
        const range = i === 0 ? "(..0)" : i === 511 ? "(511..)" : i;
        return `    {a:${range}, z:true} -> ${i}`;
    });
    return [`our ${name} r = ${form} r:`, ...intervals, "    {a:_, z:false} -> 0"].join("\n");
}
const program = ranges ? classifier(names[0], "case") + "\n" + classifier(names[1], "catch")
    : context ? `act ask:
    our get: () -> int
our h (x:[ask] _)=catch x: ask::get(), k -> h (k 3)
h {my $x=0;for n in 1..${count}: &x=$x+ask::get(); $x}`
    : returning ? `act ask:
    our get: () -> int
    our stop: () -> int
my h (x:[ask] _) = catch x:
    ask::get(), k -> h(k 4)
    ask::stop(), _ -> (\\x -> x*10)
` + names.map(name => `our ${name} c = h(({my n=ask::get(); my m=if c: ask::stop() else: 1; \\x -> n+m+x}), 3)`).join("\n")
    + "\n" + names.map((name, i) => `${name} ${i % 2 === 1}`).join("\n")
    : selection ? `act a:
    our get: () -> int
my ha(x:[a] _) = catch x: a::get(), k -> ha(k 4)
my id x=x
our h c=if c: ha else: id
my outside(x:[a] _) = catch x: a::get(), k -> k 10
` + names.map(name => `our ${name} c=h c (a::get())`).join("\n")
    + "\n" + names.map((name, i) => `outside (${name} ${i % 2 === 0})`).join("\n")
    : arithmetic ? "my twice x = x+x\n"
    + names.map(name => `our ${name} x = twice (twice x)`).join("\n")
    + "\n" + names.map(name => name + " 2").join("\n")
    : conditions ? "our choose xs = if any xs == 2: 7 else: 8\n"
    + "choose [1,2,3]\n".repeat(count)
    : joins ? `my make b = if b: ({child:{x:4,},}) else: ({})
my again a b = if a: make b else: ({child:{x:3,},})
my read {child={x:9,}} = child.x
my both a b = read (again a b)
` + `both true true
both true false
both false false
`.repeat(count)
    : iterate ? "our gather (xs:[nondet] _) = (each xs)." + (first ? "once" : "list") + "\n"
    + names.map((name, i) => `our ${name} () = gather ${i % 2 ? "[1,2]" : "(1..2)"}`).join("\n")
    + "\n" + names.map(name => name + "()").join("\n")
    : collect ? "our gather (x:[nondet] _) = nondet::list x\n"
    + names.map(name => `our ${name} () = gather (if nondet::branch(): 1 else: 2)`).join("\n")
    + "\n" + names.map(name => name + "()").join("\n")
    : structured ? `act ask:
    our get: () -> int
my choose t x=x
my p=choose 1
my read ()=ask::get()
` + names.map(name => `our ${name} () = p read ()`).join("\n")
    + "\n" + names.map(name => `catch ${name}(): ask::get(), j -> j 42`).join("\n")
    : stored ? `act ask:
    our get: () -> int
my h(n: int, x: [ask] _) = catch x:
    ask::get(), k -> k n
    v -> 99
my saved = h 20
` + names.map(name => `our ${name} () = saved (ask::get() + ask::get())`).join("\n")
    + "\n" + names.map(name => `catch ${name}(): ask::get(), j -> j 22`).join("\n")
    : state ? `act ask:
    our get: () -> int
my h(x: [ask] _, n: int) = catch x:
    ask::get(), k -> k n
    v -> 99
` + names.map(name => `our ${name} () = h(ask::get() + ask::get(), 20)`).join("\n")
    + "\n" + names.map(name => `catch ${name}(): ask::get(), j -> j 22`).join("\n")
    : reinstall ? `act ask:
    our get: () -> int
our loop (x:[ask] _) = catch x:
    ask::get(), k -> loop (k 7)
` + names.map(name => `our ${name} () = loop (ask::get() + ask::get())`).join("\n")
    + "\n" + names.map(name => name + "()").join("\n")
    : resume ? `act q:
    our take: {flag:bool,n:int} -> int
` + `catch (q::take {flag:true,n:2}):
    q::take {flag:true,n}, k -> k n + k 3
    q::take _, k -> 0
`.repeat(count)
    : nested ? `act ask:
    our take: {child?:{flag:bool,n:int}} -> int
act log:
    our emit: () -> int
` + names.map((name, i) => `our ${name} ${nestedCases[i % nestedCases.length][0]}`).join("\n")
    : fields ? `act ask:
    our take: {flag: bool, opt?: int} -> int
act log:
    our emit: () -> int
` + names.map((name, i) => `our ${name} ${fieldCases[i % fieldCases.length][0]}`).join("\n")
    : clauses ? `act ask:
    our choose: bool -> int
    our pair: {flag: bool, n: int} -> int
act log:
    our guard: bool -> bool
` + names.map((name, i) => `our ${name} ${clauseCases[i % clauseCases.length][0]}`).join("\n")
    : children ? names.map((name, i) =>
    `our ${name} ${childCases[i % childCases.length][0]}`).join("\n")
    : spreads ? `my merged a b = {..a,x:({..b,x:0}).x}
my relay r s = merged r s
` + names.map((name, i) => `our ${name} () = (relay ${records[i % records.length][0]}).x`).join("\n")
    : defaults ? `act ask:
    our get: () -> int
my pick {x=ask::get()} y = x
my relay r y = pick r y
` + names.map((name, i) => `our ${name} () = relay(${i}${i % 2 ? ", x=true" : ""})`).join("\n")
    : cycle;
// Builds through 76622d3fb printed a marker even for direct returns.
const legacy = Number(process.env.ROWS_LEGACY ?? 0);
assert.ok(Number.isInteger(legacy) && legacy >= 0 && legacy < builds.length);
const expected = builds.map((_, i) => i === 0 ? null : products
    ? "{run: 'a -> ['e] 'b} -> 'a -> ['e] 'b"
    : i <= legacy
    ? "('a -> ['e] 'b) -> 'a -> ['e?] 'b"
    : "('a -> ['e] 'b) -> 'a -> ['e] 'b");
const modules = await Promise.all(builds.map(async path => {
    const wrapper = pathToFileURL(resolve(path, "yu_playground.js"));
    const bytes = readFileSync(resolve(path, "yu_playground_bg.wasm"));
    return {wrapper, module: await WebAssembly.compile(bytes)};
}));

const start = performance.now();
// Under host contention compare CPU consumed on the calling thread.
const cpu = process.env.ROWS_CPU === "1";
const now = cpu ? () => {
    const usage = process.threadCpuUsage();
    return (usage.user + usage.system) / 1000;
} : () => performance.now();
const samples = builds.map(() => []);
for (let sample = 0; sample <= (cpu ? 5 : 3); sample++) {
    for (let pos = 0; pos < builds.length; pos++) {
        const i = (sample + pos) % builds.length;
        const {wrapper, module} = modules[i];
        const {initSync, Playground} = await import(wrapper.href + "?sample=" + sample);
        initSync({module});
        const pg = new Playground();
        assert.equal(JSON.parse(pg.run("say 0")).stdout, "0\n");
        // Compile once outside the timer. rerun executes the image again
        // even when the input matches the preceding successful execution.
        // These small images take tens of microseconds once optimized.
        // Give it a longer batch to amortize timer and compilation noise.
        const repeats = rerun ? (state || arithmetic || selection || returning ? 1000 : 50) : 5;
        // With this additive loop, replying 3 and replying 1 with a
        // pending +2 give the same total. Use ROWS_DELAYED to compare
        // two builds that can both run the second form.
        const delayed = context && (process.env.ROWS_DELAYED === "1" || i === builds.length - 1);
        const input = delayed ? program.replace("k 3", "k 1 + 2") : program;
        if (rerun) assert.equal(JSON.parse(pg.run(input)).error, null);
        let elapsed = 0;
        for (let edit = 1; edit <= repeats; edit++) {
            const source = rerun ? input : input + "\nsay " + edit;
            const t = now();
            const result = JSON.parse(rerun ? pg.rerun(source) : pg.run(source));
            elapsed += now() - t;
            assert.equal(result.error, null);
            assert.equal(result.cached, rerun);
            if (executable) {
                assert.equal(result.replayed, false);
                const roots = context ? [String(count * 3)] : arithmetic ? Array(count).fill("8")
                    : returning ? names.map((_, j) => j % 2 ? "30" : "8")
                    : selection ? names.map((_, j) => j % 2 ? "10" : "4")
                    : conditions ? Array(count).fill("7") : joins ? Array(count).fill(["4", "9", "3"]).flat()
                    : Array(count).fill(first ? "opt::just 1" : collect ? "[1, 2]" : reinstall ? "14" : state ? "42" : "5");
                if (!rerun) roots.push("()");
                assert.deepEqual(result.roots, roots);
                assert.equal(result.stdout, rerun ? "" : edit + "\n");
                assert.deepEqual(result.types, context
                    ? [["h", delayed ? "('a & float) [ask, 'r] -> ['r] ('a | int)" : "'a [ask, 'r] -> ['r] 'a"]]
                    : arithmetic
                    ? names.map(name => [name, i === 0 ? "int -> int" : "'a -> 'a where 'a: Add"])
                    : returning
                    ? names.map(name => [name, "bool -> int"])
                    : state
                    ? names.map(name => [name, i === 0 ? null : "() -> [ask] int"])
                    : selection ? [
                    ["h", i === 0 ? "bool -> 'a -> 'a" : "bool -> 'a ['e[a, 'e]] -> ['e] 'a"],
                    ...names.map(name => [name, "bool -> [a] int"]),
                ] : conditions ? [
                    ["choose", i === 0 ? null : "'a -> int where 'a: Fold(item = ('b & float))"],
                ] : collect ? [
                    ["gather", i === 0 && !typedBaseline ? null : first
                        ? "'a [nondet, 'r] -> ['r] opt 'b where 'a: Fold(item = 'b)"
                        : iterate
                        ? "'a [nondet, 'r] -> ['r] list 'b where 'a: Fold(item = 'b)"
                        : "'a [nondet, 'r] -> ['r] list 'a"],
                    ...names.map(name => [name, i === 0 && !typedBaseline ? null : first ? "() -> opt int" : "() -> list int"]),
                ] : reinstall ? [
                    ["loop", i === 0 ? null : "'a [ask, 'r] -> ['r] 'a"],
                    ...names.map(name => [name, i === 0 ? null : "() -> int"]),
                ] : []);
                continue;
            }
            assert.equal(result.stdout, edit + "\n");
            // Before linked inference, even the public labels were absent.
            assert.deepEqual(result.types, linked && i === 0 ? [] : labels.map((name, j) => [name, ranges
                ? "{a: int, z: bool} -> int"
                : nested
                ? nestedCases[j % nestedCases.length][1]
                : spreads && i > 0
                ? records[j % records.length][1]
                : children && i > 0
                ? childCases[j % childCases.length][1]
                : defaults && (contract || i > 0)
                ? (j % 2 ? (contract && i > 0 ? "() -> [ask] int | bool" : "() -> bool") : "() -> [ask] int")
                : clauses && i > 0
                ? clauseCases[j % clauseCases.length][1]
                : fields && i > 0
                ? fieldCases[j % fieldCases.length][1]
                : expected[i]]));
        }
        pg.free();
        const ms = elapsed / repeats;
        console.log(JSON.stringify({build: builds[i], sample, count, products, defaults, spreads, children, linked, clauses, fields, resume, state, stored, structured, arithmetic, reinstall, collect, iterate, first, ranges, nested, joins, conditions, selection, returning, context, delayed, rerun, cpu, ms}));
        if (sample) samples[i].push(ms);
    }
}
console.error("wall ms", performance.now() - start);
for (const [i, times] of samples.entries()) {
    times.sort((a,b) => a-b);
    const low = times[0], median = times[Math.floor(times.length / 2)], high = times.at(-1);
    console.error(builds[i], {median,low,high});
}
