#!/usr/bin/env bash
# Rebuild the baseline trace with text constants represented by hex byte strings.
set -euo pipefail
here=$(realpath "$(dirname "$0")")
d=$(realpath "$1")
out="$d/text"
vm=crates/yu-core/src/recursive/branch/vm
for f in "$vm.rs" "$vm"/{select,tape,choices,handlers}.rs crates/yu-core/src/effect/nominal/syntax/script/flow/strict_exit_replay.rs; do
    cp "$d/old/$f" "$d/probe/$f"
done
python3 -B "$here/probe.py" "$d/probe"
python3 -B - "$d/probe/$vm/select.rs" <<'PY'
from pathlib import Path
import sys
f=Path(sys.argv[1])
s=f.read_text()
for old, replacement in [
    ('    let Some(path) = std::env::var_os("TRACE_STEPS")', r'''    fn text(bytes: &[u8]) -> String {
        use std::fmt::Write;
        let mut s = String::from("text:");
        for byte in bytes { write!(&mut s, "{byte:02x}").unwrap(); }
        s
    }
    let Some(path) = std::env::var_os("TRACE_STEPS")'''),
    ('Value::Text(_) => "text".into()', 'Value::Text(s) => text(s.as_bytes())'),
    ('Inputs::TextEq {left,..} => (format!("r{left}"), "text".into())',
     'Inputs::TextEq {left,len,bytes} => (format!("r{left}"), text(&bytes[..len as usize]))'),
]:
    assert s.count(old) == 1, old
    s = s.replace(old, replacement)
f.write_text(s)
PY
export CARGO_TARGET_DIR="$d/dev" CARGO_PROFILE_DEV_DEBUG=0 GIT_CEILING_DIRECTORIES="$d"
unset YUAMI_STANDARD_HEADERS
cd "$d/probe"
timeout 760 cargo build --locked -j4 -p yu-core --features syntax,pdf --bin yuami > "$d/text-build.log" 2>&1
export YUAMI_CACHE=off YULANG_CACHE=off YUMARK_FONTS="$d/fonts" SOURCE_DATE_EPOCH=1800000000
mkdir "$out"
for name in math paper;do
    export TRACE_STEPS="$out/$name.trace"
    cd "$d/input/$name"
    date -u
    timeout 195 taskset -c "${TRACE_CPU:-${CPU:-8}}" "$CARGO_TARGET_DIR/debug/yuami" article.yu -o "$out/$name.pdf" > "$out/$name.out"
    for ext in pc edges pdf out;do cmp "$out/$name.$ext" "$d/access-before/$name.$ext";done
    sed -E 's/text:[a-f0-9]*/text/g' "$out/$name.trace" | cmp - "$d/access-before/$name.trace"
done
date -u
