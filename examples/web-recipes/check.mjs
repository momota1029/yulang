import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {readdirSync} from "node:fs";
import {join, resolve} from "node:path";
import * as javascript from "./reference.mjs";
import {views} from "./views.mjs";

const bin = resolve(process.argv[2] ?? "target/debug/yuami");
const prefix = process.argv[3] ?? "";
const expected = new Map();
for (const [group, cases] of Object.entries({...javascript, views})) {
  for (const [name, value] of Object.entries(cases)) expected.set(group + "/" + name, value);
}
const files = readdirSync(import.meta.dirname, {recursive: true})
  .map(path => path.replaceAll("\\", "/"))
  .filter(path => path.endsWith(".yu") && !/^(apps|node_modules)\//.test(path))
  .map(path => path.slice(0, -3));
assert.deepEqual(files.sort(), [...expected.keys()].sort(), "Check the list of programs and references");
const tests = files.filter(path => path.startsWith(prefix));
assert(tests.length, "No programs match " + prefix);
let failed = 0;
for (const path of tests) {
  const file = join(import.meta.dirname, path + ".yu");
  const result = spawnSync(bin, ["run", file], {encoding: "utf8", timeout: 30000});
  if (result.error) throw result.error;
  const output = result.stdout.replaceAll("\r\n", "\n");
  if (result.status !== 0 || output !== expected.get(path) + "\n") {
    failed++;
    console.error(path, {expected: expected.get(path), output, error: result.stderr});
  }
}
console.log((tests.length - failed) + "/" + tests.length + " programs matched");
if (failed) process.exitCode = 1;
