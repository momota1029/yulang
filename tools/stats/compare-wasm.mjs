// Run from the repository root after wasm-bindgen --target web.
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync, readdirSync } from 'node:fs'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'

const [, , cli, web] = process.argv
if (!cli || !web) throw Error('usage: node tools/stats/compare-wasm.mjs YULANG BINDGEN_DIR')
const { default: init, Playground } = await import(pathToFileURL(join(web, 'yu_playground.js')))
await init({ module_or_path: readFileSync(join(web, 'yu_playground_bg.wasm')) })
const pg = new Playground()
try {
    // CLI examples that take local input files run separately.
    const external = new Set(['airquality.yu', 'fit.yu', 'iris.yu'])
    const examples = readdirSync('examples/stats').filter(file => file.endsWith('.yu') && !external.has(file))
    assert.ok(examples.length)
    for (const file of examples.sort()) {
        const path = join('examples/stats', file)
        const source = readFileSync(path, 'utf8')
        const expected = execFileSync(cli, ['run'], { input: source, encoding: 'utf8' })
        for (const method of ['run', 'rerun']) {
            const result = JSON.parse(pg[method](source))
            assert.equal(result.error, null, path + ' ' + method + ' ' + JSON.stringify(result.error))
            assert.equal(result.stdout, expected, path + ' ' + method)
        }
        console.log(file, 'identical outputs')
    }
} finally {
    pg.free()
}
