// The first frame must work without fetching or initializing either Wasm module.
import assert from "node:assert/strict";
import { draft } from "../preview/colors.js";

function paint(source, previous) {
    let end = 0;
    const spans = draft(source, previous);
    for (const [a, b] of spans) {
        assert.ok(end <= a && a < b && b <= source.length, source);
        end = b;
    }
    return kind => spans.filter(s => s[2] === kind).map(([a,b]) => source.slice(a,b));
}

const members = paint('my xs = [{name:"和🦋",}]\nsay: xs.map(\\.name).join(" ")');
assert.deepEqual(members("method"), ["map", "join"]);
assert.deepEqual(members("property"), ["name", "name"]);
const names = paint('my increment(n: int) = n + 1\nsay (increment 2)');
assert.deepEqual(names("function"), ["increment", "say", "increment"]);
assert.deepEqual(names("parameter"), ["n", "n"]);
assert.deepEqual(names("type"), ["int"]);
const source = '/* outer /* $nested */ &hidden */ my $合計 = 2.5e-3\n&合計 = $合計 + 1 // $ignored';
const refs = paint(source);
assert.deepEqual(refs("sigil"), ["$", "&", "$"]);
assert.deepEqual(refs("comment"), ["/* outer /* $nested */ &hidden */", "// $ignored"]);
assert.deepEqual(refs("number"), ["2.5e-3", "1"]);
assert.deepEqual(paint("x & y && z\n&\n$\n/* $never")("sigil"), []);
assert.deepEqual(paint("struct box 'a {value: 'a}")("typeParameter"), ["'a", "'a"]);
const quoted = paint('my f x = "和🦋 $literal %{x.show}\\n %{&ref} %{ {a:$value,} }');
assert.deepEqual(quoted("sigil"), ["&", "$"]);
assert.deepEqual(quoted("escape"), ["\\n"]);
assert.deepEqual(quoted("parameter"), ["x", "x"]);
const paper = paint("use std::mark::*\n...\nmy $x$ 3 &text \\title: 名前\n`$x`\n```txt\n$y\n```");
assert.deepEqual(paper("sigil"), []);
assert.deepEqual(paper("function"), ["title"]);
assert.deepEqual(paper("keyword"), ["use", "...", "\\", "```", "```"]);

// The selected member was callable despite the absence of parentheses.
const old = {source:"x.stored\n0\ny.stored", spans:[[2,8,"method"],[13,19,"method"]]};
assert.deepEqual(paint(old.source.replace("0", '"🦋"'), old)("method"), ["stored","stored"]);
assert.deepEqual(paint('"' + old.source, old)("method"), []);
assert.deepEqual(paint("/* " + old.source, old)("method"), []);
assert.deepEqual(paint(old.source + "More", old)("method"), ["stored"]);

assert.deepEqual(paint("infix (&) 5.0.0 5.0.1 = f\na &b\n&ref")("sigil"), ["&"]);
assert.deepEqual(paint("my f &x = &x")("parameter"), ["x","x"]);
assert.deepEqual(paint("my f x = x\nmy y = x")("parameter"), ["x","x"]);
assert.deepEqual(paint("my f p = case p:\n    :some (x, tail) -> x + tail")("parameter"),
    ["p","p","x","tail","x","tail"]);
const book = {source:"...\n$x$ 日本語 $y$", spans:[[0,3,"keyword"],[4,5,"operator"],[5,6,"regexp"],[6,7,"operator"],
    [12,13,"operator"],[13,14,"regexp"],[14,15,"operator"]]};
assert.deepEqual(paint(book.source.replace("日本語","手元の本文"), book)("regexp"), ["x","y"]);
const fence = paint("...\n```yuami\nmy f &x = &x\n```\n```rust\n&value\n```\n$y$");
assert.deepEqual(fence("sigil"), ["&","&"]);
assert.deepEqual(fence("parameter"), ["x","x"]);
assert.deepEqual(fence("function"), ["f"]);
assert.deepEqual(paint("my x = 1\nmy g x = x\nsay x")("parameter"), ["x","x"]);
const docs = paint("-- \\say($total)\n---\n\\say(&value)\n---\nmy $actual = 1");
assert.deepEqual(docs("comment"), ["-- \\say($total)", "---\n\\say(&value)\n---"]);
assert.deepEqual(docs("sigil"), ["$"]);

// A fenced Yuami program has its own manuscript boundary. Ranges and
// dots inside strings must not start the surrounding document.
const chapter = paint('say "..."\r\n... \t\r\n```yuami\nsay xs[1..]\n...\n# Title\n```\n...');
assert.deepEqual(chapter("keyword"), ["...", "```", "...", "#", "```"]);
assert.deepEqual(chapter("operator"), [".."]);
assert.deepEqual(paint("  ...\n...suffix\n....")("keyword"), []);
assert.deepEqual(paint("say 1\n...")("keyword"), ["..."]);
