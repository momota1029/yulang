// Use the same public Playground as the web UI, with Node's Wasm host.
const fs = require("node:fs");
const { Playground } = require(process.argv[2]);
const play = new Playground();
const source = fs.readFileSync(process.argv[3], "utf8");
for (const result of [play.run(source), play.rerun(source)]) {
    const { error, stdout } = JSON.parse(result);
    if (error) throw new Error(String(error));
    process.stdout.write(stdout);
}
play.free();
