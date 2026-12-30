const path = require("node:path");
const fs = require("node:fs");
const assert = require("node:assert/strict");
const root = path.resolve(process.argv[2]);
const { Playground } = require(path.join(root, "wasm/yu_playground.js"));
const { checked } = require(path.join(root, "wasm/check.js"));
const folder = path.join(root, "compare");
const session = new Playground();
let cases = 0;
try {
    for (const name of fs.readdirSync(folder).filter(x => x.endsWith(".yu")).sort()) {
        const src = fs.readFileSync(path.join(folder, name), "utf8");
        const expected = fs.readFileSync(path.join(folder, name.slice(0, -3) + ".out"), "utf8");
        assert.equal(checked(src), expected, name);
        for (const action of ["run", "rerun"]) {
            const r = JSON.parse(session[action](src));
            assert.equal(r.error?.message, undefined, name);
            assert.equal(r.stdout, expected, name);
        }
        console.log(name, expected.trim());
        cases++;
    }
    assert.equal(cases, 15);
} finally {
    session.free();
}
