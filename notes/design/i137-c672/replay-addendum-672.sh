#!/usr/bin/env bash
# Exact archived scanner and conditional syntax supplement after the initial sixteen drivers.
set -euo pipefail
[[ $# = 8 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
archive=$(realpath "$3")
proof=$(realpath "$4")
fixture=$(realpath "$5")
demand=$(realpath "$6")
out=$(realpath -m "$7")
archiveDomain=$(realpath "$8")
mkdir -p "$out"
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
a="$repo/notes/design/i137-c672"
bash "$a/replay-ordered-faults.sh" "$lean" "$archive" "$fixture" "$out/ordered" > "$out/faults.txt"
cmp -- "$a/ordered-faults-replay.txt" "$out/faults.txt"
bash "$a/replay-ordered-native.sh" "$lean" "$archive" "$proof" "$fixture" "$out/ordered" "$demand" "$out/native" > "$out/bridge.txt"
cmp -- "$a/ordered-native-replay.txt" "$out/bridge.txt"
bash "$a/replay-ordered-domain.sh" "$lean" "$archive" "$proof" "$archiveDomain" "$fixture" "$out/ordered" "$demand" "$out/native" "$out/domain" > "$out/domain.txt"
cmp -- "$a/ordered-domain-replay.txt" "$out/domain.txt"
python3 "$a/check-native-snapshot-selftest.py" > "$out/wire.txt"
cmp -- "$a/native-snapshot-checker-replay.txt" "$out/wire.txt"
python3 - "$out" <<'PY'
import pathlib,re,sys
p=pathlib.Path(sys.argv[1])
allowed={'propext','Classical.choice','Quot.sound'}
all_decls=set()
for file,dc,rc in [('faults.txt',11,7),('bridge.txt',5,5),('domain.txt',4,3)]:
 text=(p/file).read_text()
 names=re.findall(r"^'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",text,re.M)
 assert len(names)==len({n for n,_ in names})==dc
 assert not all_decls & {n for n,_ in names}
 all_decls.update(n for n,_ in names)
 assert all(set(re.findall(r'[A-Za-z_.]+',a)) <= allowed for _,a in names)
 assert len(re.findall(r'^PASS ',text,re.M))==rc
assert len(re.findall(r'^PASS synthetic ',(p/'wire.txt').read_text(),re.M))==8
print('PASS ordered static and conditional gate: 20 additional distinct Lean declarations; 15 runtime controls')
print('PASS supplemental synthetic wire replay: 8 controls, excluded from Lean and native counts')
print('LIMIT: conditional native semantics only; no actual Rust parse or new freeze')
PY
