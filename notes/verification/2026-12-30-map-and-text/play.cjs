const path = require("node:path");
const fs = require("node:fs");
const assert = require("node:assert/strict");
const root = path.resolve(process.argv[2]);
const build = path.resolve(process.argv[3] || root);
const { Playground } = require(path.join(build, "wasm/yu_playground.js"));
const results = new Map();
const rows = fs.readFileSync(path.join(root, "result-base.tsv"), "utf8").trimEnd().split("\n");
for (const row of rows.slice(1)) {
    const fields = row.split("\t");
    assert.equal(fields.length, 7);
    results.set(fields[0], fields[6]);
}
const session = new Playground();
let cases = 0;
try {
    for (const sub of ["compare", "cases"]) {
        const folder = path.join(root, sub);
        for (const file of fs.readdirSync(folder).filter(x => x.endsWith(".yu")).sort()) {
            const src = fs.readFileSync(path.join(folder, file), "utf8");
            const expected = results.get(file.slice(0, -3));
            const fail = expected.match(/^Abort\("(.+)"\)$/);
            for (const action of ["run", "rerun"]) {
                const r = JSON.parse(session[action](src));
                if (fail) {
                    assert.ok(r.error?.message.includes(fail[1]), file + " " + r.error?.message);
                } else {
                    assert.equal(r.error?.message, undefined, file + " " + r.error?.message);
                    const value = expected.replace(/\\u\{([0-9a-f]+)\}/g,
                        (_, hex) => String.fromCodePoint(parseInt(hex, 16)));
                    assert.equal(r.stdout, JSON.parse(value), file);
                }
            }
            console.log(file, "ok");
            cases++;
        }
    }
    assert.equal(cases, Number(process.argv[4] || 67));
    assert.equal(cases, results.size);
} finally {
    session.free();
}
