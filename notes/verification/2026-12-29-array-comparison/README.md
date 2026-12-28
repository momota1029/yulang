# 20 万行の隣接差分・両端の差・不規則な添字

[事前の問い](plan.md)はどのアクセスに改善余地があるか。
[最初の比較](base.txt)では両端の差が Yuami 0.6112 ms、
C 0.3658 ms、Rust 0.4151 ms、NumPy 0.4960 ms だった。
これを受けて[逆方向からの読み出し](../2026-12-29-opposite-columns/README.md)を調べた。

## 同じ組の中央値 (ms)

[最後の比較](dispatch.txt)の Yuami は `702db023fe` の逆向きの演算まで含めた
実験用の版。`identity` は不規則な行番号で `xs[i]` を読むケースで、
連番でのコピーではない。この版には `1dbe2e4921` の専用処理は入っていない。

| 式（添字は 0 始まり） | Yuami | NumPy | R | V8 | OCaml | Rust | C |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `xs[i+1] - xs[i]` | 0.3567 | 0.3913 | 1.9044 | 1.2369 | 0.6534 | 0.4079 | 0.3350 |
| `xs[i] - xs[n-1-i]` | 0.3594 | 0.4694 | 1.8086 | 1.4306 | 0.7405 | 0.4325 | 0.3724 |
| `xs[ids[i]]` | 1.5841 | 1.4264 | 1.6648 | 1.8453 | 1.9424 | 1.1588 | 0.9971 |

両端の差の四分位範囲は Yuami 0.3057〜0.4271、C 0.3417〜0.4156。
ばらつきと双方の重なりが大きい。差分は近く、不規則な添字には改善の余地が残る。
[反転イテレータ](facing.txt)と[添字で読む案](indexed.txt)もそれぞれ独立に実施した。
マシンの状態が異なるので、各比較の絶対時間どうしを使って短縮率を求めない。

## 手順と制限

[ドライバ](versus.py)が `xs[i] = (i % 1021) / 4 - 112` と
`ids[i] = i * 131071 % 200000` を用意する各実装を CPU 8 で交代させる。
同一順の巡回中は各処理系が各位置を 1 回ずつ担当する。予熱 14 回を除外し、
1 式 1 実装につき 84 回。各回の長さと先頭、1、1020、中央、末尾の値を確認する。
Yuami では[全出力との照合](../2026-12-29-opposite-columns/dispatch-full.txt)も別に実施。
実行時間は用意済み配列を使って新たな配列を得るまで。起動、コンパイル、
プロセス間の入出力、値の検査は含めない。入力の添字の表現や時計、領域の初期化、
GC、解放のタイミング、VM の呼び出し費用には処理系による違いが残る。
単一 CPU・この実装とデータでの測定であり、言語全般の順位ではない。

Linux x86_64、Core i7-12700、Python 3.14.4、NumPy 2.3.5、
[R 4.5.2](read.R)、[Node 26.14.0](read.js)（V8 14.6.202.34-node.58）、
[OCaml 4.14.2](read.ml) `ocamlopt -O3`、
[Rust 1.100.1](read.rs) `-O -C target-cpu=native`、
[GCC 15.2.0](read.c) `-O3 -march=native`。Yuami は標準の release。
[記録](meter.tsv)は親を含む計時 76 起動、合計 46.64 秒。表は各 CSV から再集計できる。

```bash
set -euo pipefail
ulimit -s 65536
v=$(realpath notes/verification)
d=$v/2026-12-29-array-comparison
w=$(bash "$v/2026-12-29-opposite-columns/versions.sh" "$(mktemp -d)/work")
bash "$v/2026-12-29-column-scans/build.sh" "$w" zero facing indexed dispatch
cd "$w/finish"
export YUAMI_CACHE=off YULANG_CACHE=off
for t in zero facing indexed dispatch; do
    name=$t
    if [[ $t == zero ]]; then name=base; fi
    nice -n9 taskset -c 6-8 python3 -B "$d/versus.py" "$w/$t-rlib" > "$w/$name.csv"
    python3 -B "$d/versus.py" "$w/$name.csv"
done
```
