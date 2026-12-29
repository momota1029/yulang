# 16 件から 255 件の短い列でも選別をまとめる

[二段の分割](../2026-12-29-partition-readers/README.md)の末端で小さい列が繰り返し現れる。
256 件未満かを検査するときに、空の累積列から始まり、入力が既に整数、実数または
真偽値の連続した列なら、16 件から既存の経路を許す。
区間や一般の値の列では以前の境界を保つ。要素ごとの比較、順序、
出力の確定条件を変えず、対象かどうかの検査を列ごとに一度行う。
テストは 0、15、16、17、127、255、256 件の両端と空の出力を検査する。

[四つずつ選ぶ経路](../2026-12-30-selection-steps/README.md)と
[末端の境界](../2026-12-30-quantile-leaves/README.md)の両方を適用した `joint`
から比較した。JIT 版の 65,536 件、各 16 組の中央値 ms。
散在 4 点が 2.487 → 0.999、8 点が 4.385 → 1.550、12 点が 6.554 → 1.906。
この三つは全て 16 組で短縮。同値が多い 8 点は 2.058 → 1.563。
全順位を求める 16 点は 15.309 → 15.519。条件別の [範囲](jit.txt)も参照。

[共通手順](../2026-12-29-partition-readers/README.md)で 41 条件の出力、
504 個の境界のベクトル、5 件の診断を照合。
[自己時間](cut.txt)は 8 点を 8 回求める例を 240 回実行したプロセス。
`wide::run` 23.87%、実行ループ 11.12%、`_int_malloc` 7.53%。
[台帳](meter.tsv)には最初の期待出力ファイルがない試行も含め、111 起動相当、
124.76 秒。採取は期待値を設置して照合に成功した回を使った。

## 再現

```bash
v=$PWD/notes/verification
d=$v/2026-12-30-packed-thresholds
bash "$v/2026-12-29-partition-readers/replay.sh" "${d##*/}"
```

手順の出力先を `w` とし、選別を含む自己時間を計測する。

```bash
p=$w/cut-profile
bash "$v/2026-12-29-word-counts/link.sh" "$v/2026-12-30-linear-comparison/profile.rs" "$w/cut-jit" "$p"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
taskset -c 15 perf record -q -m 128 -e cpu-clock:u -F 2201 -o "$p.data" -- "$p" 240 "$v/2026-12-30-selection-steps/clockless.yu"
perf report -i "$p.data" --no-children --stdio --sort symbol --percent-limit 0.45 --no-call-graph
```
