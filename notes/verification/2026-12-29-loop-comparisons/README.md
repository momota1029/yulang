# 比較・反転・分岐を一度に解釈する

[計画](plan.md)。[状態を持つループ](../2026-12-29-indexed-loops/README.md)の計画を
作るとき、比較の直後にその結果を使う否定や条件分岐が続く場合は比較命令にまとめる。
分岐を確保してから子を展開するため、親の比較に子の命令を取り込むことはない。
双方の値を後で読む場合に備えて、元の真偽値と反転した結果の保存先を残す。
[実装](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/stateful/lower.rs)。
[Jump.lean](Jump.lean) は二つの結果と次の命令位置の一致を扱い、Lean 4.35.0 で
`--trust=0` により確認した。依存する公理はない。比較の実装自体は仮定に含まれる。
[テスト](../../../crates/yu-core/tests/cps_runtime/local_loops/long.rs)で
35,000 反復、負と非負の両方と比較結果の再利用を確認した。

## 実時間と命令数

[全標本](guards.csv)、[範囲と対の差](guards.txt)。単位は ms。
WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release、`syntax,pdf`、JIT 無効。
[両端の構成](versions.sh)は機械語生成のみに関わる前段を挟む。
変更前には既存の非 JIT ビルドを再利用した。入力準備後、出力の表示と全件照合の前まで。
予熱 2 組、ABBA と BAAB を各 12 組ずつ混ぜた 24 組。組内の 2 回の平均を使う。

| 処理 | 長さ | 前 | 後 | 変化 | 短縮した組 |
|---|---:|---:|---:|---:|---:|
| 添字 | 1,024 | 0.619 | 0.467 | −24.55% | 24/24 |
| 添字 | 8,192 | 6.298 | 4.405 | −30.06% | 24/24 |
| 添字 | 65,536 | 66.502 | 45.871 | −31.02% | 24/24 |
| 値 | 8,192 | 6.233 | 4.543 | −27.11% | 24/24 |
| 中央値 | 8,192 | 6.113 | 4.553 | −25.52% | 24/24 |
| 順位 | 8,192 | 8.409 | 6.672 | −20.66% | 24/24 |

[1,024 件の Ir](ir.tsv) は 7,330,241 から 7,663,752 へ **4.55% 増加**した。
命令の選択回数が減る一方で、比較命令の中での種類や保存先の判断が残る。
計算量は O(n log n) のまま。実時間の改善から採用するが、個々の CPU 命令の寄与は
特定できていない。対照の入力検査にはこの変更が直接働かないため、その 1 ～ 2 µs
での差を成果には数えない。[計時](meter.tsv)は 17 起動、34.96 秒。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-loop-comparisons
s=$v/2026-12-29-stable-order
p=$v/2026-12-29-column-scans
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
bash "$p/build.sh" "$w" columns guards
cd "$w/joint"
ulimit -s 65536
args=(arg-1024 arg-8192 checked-8192 arrange-8192 center-8192 positions-8192 arg-65536)
taskset -c 6-8 nice -n9 python3 -B "$s/compare.py" 24 "$w/columns-rlib" "$w/guards-rlib" "${args[@]}" > "$w/guards.csv"
python3 -B "$s/compare.py" 24 "$w/guards.csv"
mkdir "$w/ir"
python3 -B "$s/ordering.py" --inputs "$w/ir" 1024 arg checked
bash "$p/ir.sh" "$w/guards-rlib" "$w/ir" arg checked
```
