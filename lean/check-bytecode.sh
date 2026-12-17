#!/bin/sh
# Read actual term cells and the observed execution in separate streams.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake build --wfail Yulang.WindowByteWordPort Yulang.WindowByteNative
lake env lean --trust=0 --run RunRustWindow.lean
file="$out/Window.lean"
YULANG_WINDOW_REPORT="$file" \
  cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core \
    --features syntax --lib -- effect::bytecode
test "$(grep -c '^example : ¬ Replay.valid ' "$file")" -eq 6
test "$(grep -c '^example : Decoder.load ' "$file")" -eq 33
test "$(grep -c '^private theorem trace' "$file")" -eq 19
test "$(grep -c '^example := Bytecode.Replay.certified ' "$file")" -eq 19
test "$(grep -c '^example := (Physical.Trace.checked_start ' "$file")" -eq 19
test "$(grep -c '^example := (Physical.Eager.start_iff ' "$file")" -eq 19
test "$(grep -c '^example := (Bytecode.Replay.native ' "$file")" -eq 19
for change in extraRead wrongPulse; do
  test "$(grep -c "^example : ¬ Bytecode.Replay.check .*(Bytecode.Replay.$change " "$file")" -eq 19
done
LEAN_NUM_THREADS=2 lake env lean --trust=0 -DwarningAsError=true "$file"
echo "PASS 19 instruction schedules, 38 altered observations or costs, 33 load costs including 6 invalid arrays"
