#!/usr/bin/env bash
# Verify the shared Effects source and rerun with one fresh, uniform object.
set -euo pipefail
[[ $# = 10 ]]
here=$(cd "$(dirname "$0")" && pwd)
repo=$(realpath "$1")
lean=$(realpath "$2")
authored=$(realpath "$3")
declared=$(realpath "$4")
archive=$(realpath "$5")
fixtures=$(realpath "$6")
oldSource=$(realpath "$7")
newSource=$(realpath "$8")
gitRepo=$(realpath "$9")
out=$(realpath -m "${10}")
mkdir -p "$out"
test -z "$(find "$out" -mindepth 1 -maxdepth 1 -print -quit)"
expected=4267387626b11cbfc096a72ba476c4a819cfb670
for commit in e6bdab26ea1c7767eaadc4b89bbf67018ae19705 5000431825d0f1bb0aac32d4f765054f8a57eaa2; do
  test "$(GIT_NO_LAZY_FETCH=1 git -C "$gitRepo" rev-parse "$commit:lean/Yulang/Effects.lean")" = "$expected"
done
for f in "$oldSource" "$newSource";do test "$(git hash-object -- "$f")" = "$expected";done
cmp "$oldSource" "$newSource"
echo "PASS shared Effects Git blob $expected at both pins and both retained sources"
a="$authored/combined/Yulang/Effects.olean"
b="$archive/combined/Yulang/Effects.olean"
for tag in a b;do test -s "${!tag}";printf 'Retained object %s sha256=' "$tag";sha256sum "${!tag}" | cut -d' ' -f1;done
mkdir -p "$out/src/Yulang" "$out/common/Yulang"
cp -- "$oldSource" "$out/src/Yulang/Effects.lean"
export LEAN_PATH="$out/common"
"$lean" --root="$out/src" -j 1 --trust=0 -DwarningAsError=true --deps "$out/src/Yulang/Effects.lean" > "$out/std-deps.txt"
grep -q '/Std.olean$' "$out/std-deps.txt"
test "$(sort -u "$out/std-deps.txt" | wc -l)" = 2
"$lean" --root="$out/src" -j 1 --trust=0 -DwarningAsError=true -o "$out/common/Yulang/Effects.olean" "$out/src/Yulang/Effects.lean"
cat > "$out/src/EffectsBoundary.lean" <<'LEAN'
import Yulang.Effects
#print axioms Yulang.Effects.RowExpr.eval_subst
#print axioms Yulang.Effects.RowExpr.substituted_tail_noncapture
#check Yulang.Effects.RowSubset
LEAN
"$lean" --root="$out/src" -j 1 --trust=0 -DwarningAsError=true "$out/src/EffectsBoundary.lean"
# Lean picks a module namespace root as a unit. Do not prepend a
# directory with only Effects to downstream import paths: that would
# hide the other Yulang modules. Preserve both complete selected trees.
python3 - "$out" "$authored/combined/Yulang" "$archive/combined/Yulang" <<'PYTREE'
import pathlib,sys
out=pathlib.Path(sys.argv[1])
fresh=out/'common/Yulang/Effects.olean'
for label,root in zip(('authored','archive'),map(pathlib.Path,sys.argv[2:])):
 to=out/(label+'-overlay')/'Yulang'
 n=0
 for path in root.rglob('*.olean'):
  if not path.is_file():
   continue
  where=to/path.relative_to(root)
  where.parent.mkdir(parents=True,exist_ok=True)
  where.symlink_to(fresh if path.relative_to(root).as_posix()=='Effects.olean' else path.resolve())
  n+=1
 assert n>0 and (to/'Effects.olean').resolve()==fresh.resolve()
 print(f'PASS {label} namespace overlay preserves {n} object paths; only Effects is re-selected')
PYTREE
export C672_LEAN_EXE="$lean"
export C672_ARCHIVE_COMBINED="$archive/combined"
export C672_AUTHORED_COMBINED="$authored/combined"
export C672_EFFECT_OUT="$out"
cat > "$out/use-one-effects" <<'RUN'
#!/usr/bin/env bash
set -euo pipefail
case ":${LEAN_PATH-}:" in
  *":$C672_ARCHIVE_COMBINED:"*) overlay="$C672_EFFECT_OUT/archive-overlay";;
  *":$C672_AUTHORED_COMBINED:"*) overlay="$C672_EFFECT_OUT/authored-overlay";;
  *) overlay="$C672_EFFECT_OUT/common";;
esac
export LEAN_PATH="$overlay${LEAN_PATH:+:$LEAN_PATH}"
exec "$C672_LEAN_EXE" "$@"
RUN
chmod +x "$out/use-one-effects"
for label in authored archive; do
  case "$label" in
   authored) prior="$C672_AUTHORED_COMBINED";;
   archive) prior="$C672_ARCHIVE_COMBINED";;
  esac
  LEAN_PATH="$prior" "$out/use-one-effects" --root="$out/src" --deps "$out/src/EffectsBoundary.lean" |
    grep -Fx "$out/$label-overlay/Yulang/Effects.olean" >/dev/null
done
echo "PASS fresh object is actually selected in both Lean namespace contexts"
bash "$here/replay-cycle-672.sh" "$repo" "$out/use-one-effects" "$authored" "$declared" "$archive" "$fixtures" "$out/replay"
