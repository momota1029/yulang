# 直接比較する数値列の選別

[分位点の分割](../2026-12-29-partition-readers/README.md)で、定数と各要素を
比べた後に入力の値を残す繰り返しが多かった。x86-64 の JIT 版で AVX2 と
POPCNT が使え、比較と出力が既存の選別処理に収まる場合だけ、スカラーの
コード生成よりも前に四つの値を一度に選ぶ処理を試す。選択された値は
入力のビットをそのまま元の順で出力する。選択できなければ従来の処理を続ける。
先行判定は列全体に対して一度。マスクのない繰り返しでは呼び出さない。

## 測定

[共通手順](../2026-12-29-partition-readers/README.md)の 41 条件、
[実測](jit.txt)は各条件 16 組。65,536 件での中央値 ms を示す。
8 点で散在 10.729 → 8.791、同値の多い列 4.045 → 2.813。
12 点で散在 15.605 → 13.635、同値の多い列 6.144 → 4.214。
安定整列に戻る 16 点では散在 17.744 → 17.650。
504 個のベクトルと 5 件の診断の照合を完走した。

[同じ入力](clockless.yu)を 85 回実行したプロセスで、生成した `yu_traverse` の
上位二つの自己時間は[共有前](picks.txt) 15.78% と 4.72%、
[共有後](common.txt) 6.97% と 3.28%。
[選別経路の変更後](step.txt)は `compact::wide::run` が 7.38%、
VM の実行ループが 26.13% だった。ここにはコンパイルと出力の照合を含む。
[台帳](meter.tsv)は 113 起動相当、225.08 秒。

## 再現

```bash
v=$PWD/notes/verification
d=$v/2026-12-30-selection-steps
bash "$v/2026-12-29-partition-readers/replay.sh" "${d##*/}"
```

手順の出力先を `w` とし、自己時間の採取には `picks` もビルドする。

```bash
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" picks
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
for name in picks common step; do
    p=$w/$name-profile
    bash "$v/2026-12-29-word-counts/link.sh" "$v/2026-12-30-linear-comparison/profile.rs" "$w/$name-jit" "$p"
    taskset -c 15 perf record -q -m 128 -e cpu-clock:u -F 2201 -o "$p.data" -- "$p" 85 "$d/clockless.yu"
    perf report -i "$p.data" --no-children --stdio --sort symbol --percent-limit 0.45 --no-call-graph
done
```
