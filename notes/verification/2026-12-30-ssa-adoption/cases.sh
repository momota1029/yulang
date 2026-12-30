#!/usr/bin/env bash
set -eu
here=$(realpath "$(dirname "$0")")
d=$1
mkdir "$d/matrix"
for name in reply stop product first_65536_0_0 first_2048_1023_1 mixed_65536 first_65536_32768_0 computed_65536; do
    cp "$d/compare/$name".{yu,out} "$d/matrix/"
done
cp "$here/early.yu" "$d/matrix/"
python3 -B -c 'print(sum(j+2 for j in range(512)))' >"$d/matrix/early.out"
sed 's/many 1024/many 1/' "$d/compare/reply.yu" >"$d/matrix/single.yu"
(cd "$here/../2026-12-30-ssa-plan-reuse" && python3 -B -c 'from rivals import reply; print(reply(0))') >"$d/matrix/single.out"
