# 並べ替えにかかる命令と時間

[計画](plan.md)。[統計の順序](../../../lib/std/stats/order.yu)は、入力を検査し、
添字を二つの配列に交互に書く安定マージで昇順の並べ替えを行う。
[入力と照合](ordering.py)には同じ実数が離れた位置で繰り返し現れる。
入力の作成は計時外。Python の安定な並べ替えによる添字列と全件を照合し、
値の並べ替え、中央値、同順位を平均した順位列も独立に作った期待値に合わせた。
整列済みであることだけでは同値の要素の取り違えを見落とす。

## 調査

[入力を準備してからの時間](baseline.txt)は WSL2、Core i7-12700、CPU 8、
Rust 1.100.1、`syntax,pdf`、release、JIT 無効で予熱 1 回、本測定 3 回。
[全標本](baseline.csv)を収録した。`checked` は値を同じ順序で検査して長さを返す対照。

| 処理 | 件数 | 中央値 (ms) | 最小～最大 |
|---|---:|---:|---:|
| 添字の並べ替え | 1,024 | 11.7981 | 10.3314 ～ 11.8356 |
| 添字の並べ替え | 8,192 | 94.4965 | 88.0056 ～ 103.7605 |
| 入力検査の対照 | 8,192 | 0.0024 | 0.0018 ～ 0.0033 |
| 値の並べ替え | 8,192 | 101.0430 | 89.5222 ～ 104.8146 |
| 中央値 | 8,192 | 98.7634 | 97.7785 ～ 105.0135 |
| 順位 | 8,192 | 92.8412 | 90.7932 ～ 95.1729 |

1,024 件で Callgrind の Ir は添字の並べ替え 95,059,103、入力検査 9,674。
[関数内で直接実行した命令数](baseline-ir.tsv)を[集計](exclusive.py)した。
VM の命令実行ループが 48,163,786（50.67%）、参照先を引く `cell` が
12,853,710（13.52%）、`V` の破棄と複製が 6.94%、6.66%。
インライン化されたコードは呼び出し側に属する。個々の命令の時間比は測っていない。

カウンタでは 1,024 行の入力検査をまとめて処理できた。マージは複数の配列を
参照するため、状態を持つループをまとめて処理した回数 `local_steps` が 0。
この結果から[複数の配列を扱う変更](../2026-12-29-indexed-loops/README.md)を調べた。

## 再現

[計時枠](meter.tsv)は計 13 起動、25.54 秒。
[最初の系列](probe.csv)は入力検査を直接トップレベルに置いた対照が別の実行系を選び、
3 個目のワーカーの起動時に中断した。検査をライブラリと同じ形の型付き関数に入れた後、
全件を取り直した。カウンタは標準ライブラリの解決を含む [RunInput](counters.rs) で取得する。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-stable-order
p=$v/2026-12-29-column-scans
w=$(bash "$v/2026-12-29-indexed-gather/versions.sh" "$(mktemp -d)/work")
bash "$p/build.sh" "$w" joint
cd "$w/joint"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
args=(arg-1024 arg-8192 checked-8192 arrange-8192 center-8192 positions-8192)
taskset -c 6-8 nice -n10 python3 -B "$d/ordering.py" "$w/joint-rlib" 3 "${args[@]}" > "$w/baseline.csv"
python3 -B "$d/ordering.py" --report "$w/baseline.csv"
mkdir "$w/ir"
python3 -B "$d/ordering.py" --inputs "$w/ir" 1024 arg checked
bash "$d/counters.sh" "$w/count" "$w/joint-rlib" "$w/ir/"*.yu
bash "$p/ir.sh" "$w/joint-rlib" "$w/ir" arg checked
python3 -B "$d/exclusive.py" "$w/ir/"{arg,checked}.cg
```
