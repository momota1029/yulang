#!/bin/sh
# From the repository root after npm ci --prefix web/playground.
# The extra Wasm export exists only in this disposable copy of HEAD.
set -eu
root=$(pwd)
dir=$(mktemp -d "$HOME/yu-column-probe.XXXXXXXX")
echo "Building the isolated probe in $dir"
git archive --format=tar -o "$dir/tree.tar" HEAD
mkdir "$dir/src"
tar -xf "$dir/tree.tar" -C "$dir/src"
cd "$dir/src"
ln -s "$root/web/playground/node_modules" web/playground/node_modules
export CARGO_TARGET_DIR="$dir/target"
cat >> crates/yu-core/src/recursive/branch/vm/primitive.rs <<'RS'

pub fn probe_column(fields: &[String], now: fn() -> f64) -> Vec<f64> {
    use std::hint::black_box;
    let list = List::leaf(fields.iter().map(|s| Value::Text(s.as_str().into())).collect());
    let call = Call { op: Op::Decimals, args: [0; 3], result: 1 };
    let mut memo = Memo::default();
    let mut choices = Choices::default();
    let mut cells = [Slot::List(list), Slot::List(List::default())];
    let mut measure = |cached| {
        let start = now();
        for _ in 0..128 {
            let cache = if cached { Some(&mut memo) } else { None };
            assert!(matches!(call.execute(black_box(&mut cells), &mut choices, cache), Some(Exit::Return(()))));
            black_box(&cells[1]);
            cells[1] = Slot::List(List::default());
        }
        (now() - start) * 1000.0 / 128.0
    };
    let mut times = vec![fields.len() as f64];
    for i in 0..=3 {
        let cached_first = i % 2 != 0;
        let first = measure(cached_first);
        let second = measure(!cached_first);
        if i != 0 {
            times.extend(if cached_first { [second, first] } else { [first, second] });
        }
    }
    times
}
RS
echo 'pub use crate::recursive::branch::primitive::probe_column;' >> crates/yu-core/src/effect/nominal/syntax/script.rs
cat >> crates/yu-core/examples/math_pdf/preview.rs <<'RS'

#[wasm_bindgen]
impl Preview {
    pub fn probe(&self) -> Vec<f64> {
        yu_core::effect::nominal::syntax::script::probe_column(&self.arguments[2..], now)
    }
}
RS
sh web/playground/scripts/build-preview.sh --packages
cd "$CARGO_TARGET_DIR/yumark-packages"
cat > probe.mjs <<'JS'
import {Preview,initSync} from "./yumark_preview.js";
import {readFileSync} from "node:fs";
const read = name => readFileSync(new URL(name, import.meta.url));
const symbols = String(read("worker.js")).match(/const symbols = "(.*?)"/)[1];
initSync({module: read("yumark_preview_bg.wasm")});
const p = new Preview(symbols,...["STIXTwoMath-Regular","HaranoAjiMincho-Regular","HaranoAjiGothic-Medium"].map(name => read(name+".otf")));
console.log([...p.probe()]);
p.free();
JS
time timeout 30 node probe.mjs
