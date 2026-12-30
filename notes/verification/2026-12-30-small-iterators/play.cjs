// The Playground uses Script. Check both fresh compilation and reruns.
const { Playground } = require(process.argv[2]);
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const session = new Playground();
let checked = 0;
try {
    for (const dir of ['strict', 'rect']) {
        const base = process.argv[3];
        const folder = path.join(base, dir);
        const out = path.join(base, dir === 'strict' ? 'probe' : dir);
        for (const name of fs.readdirSync(folder).filter(n => n.endsWith('.yu')).sort()) {
            const source = fs.readFileSync(path.join(folder, name), 'utf8');
            const expected = fs.readFileSync(path.join(out, name.slice(0,-3)+'.out'), 'utf8');
            for (const action of ['run','rerun']) {
                const result = JSON.parse(session[action](source));
                assert.equal(result.error?.message, undefined, name+' '+result.error?.message);
                assert.equal(result.stdout, expected, name);
                checked++;
            }
        }
    }
} finally {
    session.free();
}
console.log(checked, 'matching Playground runs');
