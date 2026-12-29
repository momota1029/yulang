# 正の値の個数、添字の合計、値の合計を 7 処理系で比べる

[計画](plan.md)。入力は `x[i] = 0.25 * (i % 1021) - 112`、`0 ≤ i < 200000`。
`mask` は正の要素数、`vary` は該当する 0 始まりの添字の合計に 17 を足した値、
`take` は 17.0 に正の値を順に加えた結果を計算する。
この入力で浮動小数点数の途中値はすべて binary64 で正確に表現できる。
各回のスカラー出力を照合した。一般の実数での丸め順の一致は主張しない。

## 条件

[巡回の実装](versus.py)。OS、CPU と各処理系は
[配列の比較](../2026-12-29-array-comparison/README.md)と同じ。
WSL2、Core i7-12700、CPU 8。各処理系で起動、コンパイル、入力準備、出力、照合を除く。
条件式の計算と集計を測る。一つの入力について七者を 7 回ごとに並べ替えて巡回。
14 回予熱後の 84 回で各処理系が各位置に 12 回ずつ来る。

- Yuami は release、`syntax,pdf`、JIT 無効。[整数の二例](../2026-12-29-conditional-counts/counts.py)
  と[実数の例](../2026-12-29-conditional-counts/delta.py)を使う。
- NumPy は `count_nonzero` と `sum(where=..., initial=...)`、
  [R](sum.R) は論理値の和と抽出後の和。必要な添字列は先に用意する。
- [V8](sum.js)、[OCaml](sum.ml)、[Rust](sum.rs)、[C](sum.c) は添字で列を走査する。
  Rust は `-O -C target-cpu=native`、C は `-O3 -march=native`。

## 中央値（ミリ秒）

`joint` は[不規則な読み出し](../2026-12-29-indexed-gather/README.md)の基準。
`selected` は[行番号の加減](../2026-12-29-selected-indices/README.md)、
`fused` はさらに[比較と集約の統合](../2026-12-29-selected-sums/README.md)を加えた版。
負荷が変動したため、処理系同士は同じ行で比較する。
各変更の効果にはリンク先の交互測定を使う。

| 系列 | 処理 | Yuami | NumPy | R | V8 | OCaml | Rust | C |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| [joint](joint.txt) | mask | 0.1113 | 0.2323 | 0.7523 | 0.3051 | 0.2706 | 0.1719 | 0.1777 |
| [joint](joint.txt) | vary | 0.2987 | 0.4030 | 0.8014 | 0.6497 | 0.2414 | 0.1435 | 0.1492 |
| [joint](joint.txt) | take | 0.6125 | 0.3816 | 0.8780 | 0.6957 | 0.2511 | 0.3255 | 0.1928 |
| [selected](selected.txt) | mask | 0.0496 | 0.1165 | 0.5354 | 0.1957 | 0.1835 | 0.0801 | 0.0857 |
| [selected](selected.txt) | vary | 0.0819 | 0.3484 | 0.6623 | 0.6846 | 0.1985 | 0.1229 | 0.1329 |
| [selected](selected.txt) | take | 0.4989 | 0.2667 | 0.6297 | 0.5430 | 0.1789 | 0.2552 | 0.1235 |
| [fused](fused.txt) | mask | 0.0670 | 0.1529 | 0.6109 | 0.2203 | 0.2081 | 0.1142 | 0.1192 |
| [fused](fused.txt) | vary | 0.0917 | 0.3543 | 0.7077 | 0.5550 | 0.2129 | 0.1266 | 0.1353 |
| [fused](fused.txt) | take | 0.2068 | 0.3886 | 0.9353 | 0.7147 | 0.2475 | 0.3174 | 0.1774 |
| [choice](choice.txt) | mask | 0.0790 | 0.1870 | 0.7919 | 0.2712 | 0.2515 | 0.1407 | 0.1544 |
| [choice](choice.txt) | vary | 0.1637 | 0.5291 | 1.1231 | 1.0423 | 0.3130 | 0.1739 | 0.1904 |
| [choice](choice.txt) | take | 0.1715 | 0.3786 | 0.8789 | 0.7750 | 0.2289 | 0.3253 | 0.1652 |

`choice` は[条件を満たさない行の扱い](../2026-12-29-irregular-sums/README.md)も含む。
この系列の正の実数の合計で Yuami の四分位範囲は 0.1522～0.1984 ms、
C は 0.1491～0.1958 ms。正の行の番号の合計でも Yuami と C、Rust の範囲は重なる。
個数の中央値は 4 系列ともここで測った実装の中で Yuami が最小。
この入力、API、起動済みのプロセスに限った結果で、標準ライブラリ全体や起動時間の比較には使えない。
[全標本 1](joint.csv)、[2](selected.csv)、[3](fused.csv)、[4](choice.csv)と
[計時の内訳](meter.tsv)は計 76 起動、40.27 秒。

## 再現

リポジトリ直下から実行する。[版の作成](../2026-12-29-irregular-sums/versions.sh)で
他の実験と同じソースを固定する。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-count-comparison
w=$(bash "$v/2026-12-29-irregular-sums/versions.sh" "$(mktemp -d)/work")
bash "$v/2026-12-29-column-scans/build.sh" "$w" joint selected fused choice
cd "$w/joint"
ulimit -s 65536
for t in joint selected fused choice; do
  taskset -c 6-8 nice -n9 python3 -B "$d/versus.py" "$w/$t-rlib" > "$w/$t.csv"
  python3 -B "$d/versus.py" "$w/$t.csv"
done
```
