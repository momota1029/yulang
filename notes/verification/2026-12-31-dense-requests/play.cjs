const path = require("node:path");
const fs = require("node:fs");
const assert = require("node:assert/strict");
const root = path.resolve(process.argv[2]);
const { Playground } = require(path.join(root, "wasm/yu_playground.js"));
const { checked } = require(path.join(root, "wasm/check.js"));
const folder = path.join(root, "compare");
const session = new Playground();
const files = fs.readdirSync(folder).filter(x => x.endsWith(".yu")).sort();
let dense = 0;
try {
    for (const name of files) {
        const src = fs.readFileSync(path.join(folder, name), "utf8");
        const expected = fs.readFileSync(path.join(folder, name.slice(0, -3) + ".out"), "utf8");
        const allSteps = fs.existsSync(path.join(root, "dense/cases", name));
        if (allSteps) dense++;
        assert.equal(checked(src, allSteps), expected, name);
        for (const action of ["run", "rerun"]) {
            const r = JSON.parse(session[action](src));
            assert.equal(r.error?.message, undefined, name);
            assert.equal(r.stdout, expected, name);
        }
        console.log(name, expected.trim());
    }
    assert.equal(dense, 13);
    assert.equal(files.length, 54);
} finally {
    session.free();
}
