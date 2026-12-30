// The Playground executes Script. Compare each fresh VM with the same oracle as the CLI.
const { Playground } = require(process.argv[2]);
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');

const root = process.argv[3];
const views = fs.readFileSync(process.argv[4], 'utf8').trimEnd().split('\n').slice(1);
const session = new Playground();
let checked = 0;

function compare(src, stdout, message) {
    for (const action of ['run','rerun']) {
        const result = JSON.parse(session[action](src));
        assert.equal(result.error?.message, message, src);
        assert.equal(result.stdout, stdout, src);
        checked++;
    }
}
try {
    for (const row of views) {
        const parts = row.split('\t');
        const src = fs.readFileSync(path.join(root, 'views', parts[0]+'.yu'), 'utf8');
        const expected = parts[6];
        if (expected.startsWith('Abort(')) compare(src, '', JSON.parse(expected.slice(6, -1)));
        else compare(src, JSON.parse(expected));
    }
    for (const dir of ['probe','edit']) {
        const folder = path.join(root,dir);
        for (const name of fs.readdirSync(folder).filter(n => n.endsWith('.yu')).sort()) {
            const src = fs.readFileSync(path.join(folder, name),'utf8');
            const stdout = dir==='probe'
                ? fs.readFileSync(path.join(folder, name.slice(0,-3)+'.out'),'utf8')
                : '(326, 107841, 16902693)\n';
            compare(src, stdout);
        }
    }
} finally {
    session.free();
}
console.log(checked, 'matching Playground runs');
