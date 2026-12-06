#!/usr/bin/env bash
# Re-run all published focused Lean packages from a retrieved C672 tree.
# No fresh whole-project build; the immutable prior objects are separate inputs.
set -euo pipefail
[[ $# = 7 ]]
repo=$(realpath "$1")
lean=$(realpath "$2")
authored=$(realpath "$3")
declared=$(realpath "$4")
archive=$(realpath "$5")
fixtures=$(realpath "$6")
out=$(realpath -m "$7")
mkdir -p "$out"
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
a="$repo/notes/design/i137-c672"
b="$repo/notes/design/i134-c672"
"$lean" --version | tee "$out/lean-version.txt"
run(){
  local label=$1 expected=$2 driver=$3
  shift 3
  bash -n "$driver"
  bash "$driver" "$@" > "$out/$label.txt"
  cmp -- "$expected" "$out/$label.txt"
  echo "PASS independent $label matches published verification bytes"
}
run brand "$a/brand-replay.txt" "$a/replay-brand.sh" "$lean" "$out/brand"
run selected-inputs "$a/selected-inputs-replay.txt" "$a/replay-selected-inputs.sh" "$lean" "$out/selected-inputs"
run bundle "$b/bundle-replay.txt" "$b/replay-bundle.sh" "$lean" "$authored" "$declared" "$out/bundle"
run demand "$a/demand-replay.txt" "$a/replay-demand.sh" "$lean" "$archive" "$fixtures" "$out/demand"
run batch "$a/batch-replay.txt" "$a/replay-batch.sh" "$lean" "$archive" "$fixtures" "$out/demand" "$out/batch"
run partition "$a/partition-replay.txt" "$a/replay-partition.sh" "$lean" "$archive" "$out/demand" "$out/batch" "$out/partition"
run loaded "$b/loaded-replay.txt" "$b/replay-loaded.sh" "$lean" "$authored" "$declared" "$archive" "$out/bundle" "$out/loaded"
run visibility "$b/visibility-replay.txt" "$b/replay-visibility.sh" "$lean" "$authored" "$declared" "$out/visibility"
run shared-recovery "$a/shared-recovery-replay.txt" "$a/replay-shared-recovery.sh" "$lean" "$out/shared-recovery"
run marked "$b/marked-replay.txt" "$b/replay-marked.sh" "$lean" "$authored" "$declared" "$archive" "$out/bundle" "$out/loaded" "$out/visibility" "$out/marked"
run binding "$b/binding-replay.txt" "$b/replay-binding.sh" "$lean" "$authored" "$declared" "$archive" "$out/bundle" "$out/loaded" "$out/visibility" "$out/marked" "$out/binding"
run source-row "$b/source-row-replay.txt" "$b/replay-source-row.sh" "$lean" "$authored" "$declared" "$archive" "$out/bundle" "$out/loaded" "$out/visibility" "$out/marked" "$out/binding" "$out/source-row"
run relay-header "$b/relay-header-replay.txt" "$b/replay-relay-header.sh" "$lean" "$authored" "$declared" "$archive" "$out/bundle" "$out/loaded" "$out/visibility" "$out/marked" "$out/binding" "$out/relay-header"
run relay-ingress "$b/relay-ingress-replay.txt" "$b/replay-relay-ingress.sh" "$lean" "$authored" "$declared" "$archive" "$out/bundle" "$out/loaded" "$out/visibility" "$out/marked" "$out/binding" "$out/source-row" "$out/relay-header" "$out/relay-ingress"
run relay-flow "$b/relay-flow-replay.txt" "$b/replay-relay-flow.sh" "$lean" "$authored" "$declared" "$archive" "$out/bundle" "$out/loaded" "$out/visibility" "$out/marked" "$out/binding" "$out/source-row" "$out/relay-header" "$out/relay-ingress" "$out/relay-flow"
run scoped-binder "$b/scoped-binder-replay.txt" "$b/replay-scoped-binder.sh" "$lean" "$authored" "$declared" "$archive" "$out/bundle" "$out/loaded" "$out/visibility" "$out/marked" "$out/binding" "$out/source-row" "$out/relay-header" "$out/relay-ingress" "$out/relay-flow" "$out/scoped-binder"
python3 - "$out" <<'PY'
import pathlib,re,sys
root=pathlib.Path(sys.argv[1])
allowed={'propext','Classical.choice','Quot.sound'}
layout={'brand':(8,8),'selected-inputs':(6,7),'bundle':(5,9),'demand':(5,10),'batch':(8,5),'partition':(8,6),
        'loaded':(5,9),'visibility':(7,6),'shared-recovery':(8,8),'marked':(6,6),'binding':(7,7),'source-row':(5,6),
        'relay-header':(3,6),'relay-ingress':(7,8),'relay-flow':(6,8),'scoped-binder':(7,6)}
all_decls=set()
all_controls=0
for f,(ds,cs) in layout.items():
    body=(root/(f+'.txt')).read_text()
    matches=re.findall(r"^'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",body,re.M)
    names={n for n,_ in matches}
    assert len(names)==len(matches)==ds,(f,names,ds)
    assert not names&all_decls,(f,names&all_decls)
    assert all(set(re.findall(r'[A-Za-z_.]+',xs))<=allowed for _,xs in matches),(f,matches)
    controls=len(re.findall(r'^PASS ',body,re.M))
    assert controls==cs,(f,controls,cs)
    all_decls.update(names)
    all_controls+=controls
print(f'PASS strict focused public audit: {len(all_decls)} distinct new declarations and {all_controls} runtime controls')
print('LIMIT: retained prior audited objects; no whole build, no fresh native Rust parser observation')
PY
