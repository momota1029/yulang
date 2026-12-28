# 母分散、共分散と重み付き母分散の走査

[計画](plan.md)に沿って [標準ライブラリ](../../../lib/std/stats.yu) の内部処理を変更した。
呼び出し側が平方和を使わない場合にも、正規化した列に対して `sum: zs.map square` を計算していた。
共分散は両方の列で、重み付き母分散は重みが 0 の行を除いてから 1 列でこの集計を省く。
母分散、標本分散、標準偏差、標準化などで必要な平方和は既存の `products zs zs` を通し、
積を丸めてから順に足す。二乗した値を一度すべてリストにする費用も省く。

## 計算の意味

[数の仕様](../../../spec/03-expressions.md)にある binary64 の比較と演算順を保つ。
[Squares.lean](Squares.lean) の `ColumnSquares.same_order` で、各積を作る演算と
状態を更新する演算を任意とし、同じ列の対応する要素を掛けながら進めた結果を示した。
丸めを含む演算も選べる。`same_check` と `projection` は、検査の成否が二乗の前後で
変わらないという条件で、検査を残して集計結果を捨てられることを扱う。
`lean/` で `lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-29-column-scans/Squares.lean`
を実行した。使用公理は順に、なし、`propext`、`propext`。
以下の数値の範囲と Rust や標準ライブラリとの対応はこの証明の外にある。

- 通常は絶対値の最大で割るので、正規化後の有限な値は絶対値が 1 以下。
  最大が 0 の場合、従来と同じく割り算と集計をせず、必要な平方和は 0 を用いる。
- 入力の絶対値が 4.0e307 を超える場合、4 分の 1 にしてから中心化し、分母は
  1.0e307 以上となる。有限な分子は絶対値が 1.8e308 未満で、有限な商は二乗しても
  十分小さい。非有限な商は二乗しても非有限である。
- どちらも有限性の検査を正規化列に対して同じ順で行う。各項の絶対値が
  324 以下で、格納可能な列長の範囲では加算と誤差の補正でオーバーフローしない。
  一般の `sum` と `mean` のオーバーフロー時の代替計算はそのまま残した。

## 入力と計測条件

[曲線の計測](../2026-12-29-curve-execution/README.md)で使用した `98b8c068ee` と
`18c700528e^..d7428a02ba` の Rust 変更、`3e3ea6f938` の組み合わせを基準とし、
`6a532c0b9f` の `lib/std/stats.yu` だけを変えた。
Core i7-12700、WSL2 Ubuntu 26.04.1、Rust 1.100.1、`--release --features syntax,pdf`、
mimalloc、キャッシュ無効。単一 CPU 8 に固定し、入力のコンパイル後の
[レジスタ VM 呼び出し](../../../tools/script-time/invocations.rs)を比較した。
起動、読み込み、コンパイルを含めない。用意済みでは入力列生成後の出力と集計直後の出力の間を、
列生成込みでは呼び出しと出力検査を計時する。
処理の各走査は O(n)。不要な一時列とそれを走査する処理を減らした。
データや実行時の検査で選ばれる経路によって走査が省略されることがある。

[入力生成](../../../tools/script-time/summaries.py)では 0 から始まる 20 万行。
`x = 0.25*i-1024`、`w = 1+i*0.0625` で、w の先頭 5 万行は 0。
逆数の平均だけは `x = 1/(i+1)`。変更した 3 計算には
[並べ替えた値と途中にゼロのある列](extra.py)も加えた。こちらは順序を保った
Python の補償和による出力を独立に作成。すべての Yuami 実行で結果をバイト照合した。

## 順番を均した追試

[実行器](balance.py)が両版の専用プロセスを用意し、1 組は ABBA または BAAB で
各版 2 回の平均を採った。予熱 2 組を除きそれぞれ 64 組の固定シードによる順不同。
[記録](stream.csv)から、中央値とその変化、連続 4 組ごとに 5,000 回復元抽出した
[区間](../2026-12-28-paths-time/summary.py)を示す。同じ機械で続けた試行のばらつきの目安。

| 条件と計算 | 中央値の変化 (ms) | 変化率 | 95% 区間 (%) | 短縮した組 / 128 |
| --- | ---: | ---: | ---: | ---: |
| 用意済み・母分散 | 0.448 → 0.367 | −18.20% | −20.30〜−15.45 | 117 |
| 同・母共分散 | 1.216 → 0.854 | −29.75% | −31.86〜−28.56 | 127 |
| 同・重み付き母分散 | 2.151 → 1.836 | −14.64% | −17.21〜−10.48 | 113 |
| 同・重み付き平均 | 0.505 → 0.520 | +3.02% | −0.23〜+5.47 | 64 |
| 同・逆数の平均 | 0.058 → 0.058 | −0.39% | −1.31〜+0.65 | 71 |
| 列生成込み・母分散 | 0.505 → 0.438 | −13.25% | −14.99〜−12.01 | 115 |
| 同・母共分散 | 1.392 → 1.032 | −25.87% | −28.80〜−23.68 | 125 |
| 同・重み付き母分散 | 2.120 → 1.826 | −13.89% | −15.74〜−12.39 | 118 |
| 同・重み付き平均 | 0.615 → 0.643 | +4.48% | +2.28〜+7.86 | 45 |
| 同・逆数の平均 | 0.186 → 0.185 | −0.65% | −2.83〜+1.87 | 76 |
| 並べ替え済み・母分散 | 1.394 → 1.299 | −6.81% | −8.29〜−4.42 | 106 |
| 同・母共分散 | 3.021 → 2.519 | −16.63% | −18.50〜−14.20 | 126 |
| 同・重み付き母分散 | 3.973 → 3.672 | −7.58% | −9.56〜−6.42 | 115 |

変更した 3 計算で短縮が見られた。対照とした重み付き平均で小さな増加が見られたため、
[起動順を逆にした追試](reverse.csv)も行った。こちらは **変更後 → 変更前** の順で集計。
列生成込みの平均は 0.788 → 0.760 ms (−3.56%、区間 −5.47〜+0.83%)、
用意済みは 0.451 → 0.454 ms (+0.66%、区間 −1.33〜+3.17%)。
平均の小さな後退の有無は未確定。重み付き母分散は逆順でも 3 条件とも変更後が短かった。

Callgrind 3.26.0 で [測定区間だけを有効化](ir.sh)した [命令数](ir.tsv)は
母分散 2,941,015 → 2,679,232 (−8.90%)、母共分散 7,121,564 → 3,782,430
(−46.89%)、重み付き母分散 16,419,161 → 14,971,507 (−8.82%)、
重み付き平均 3,040,586 → 3,040,274 (−0.01%)。各 1 回、予熱なし。

## 他言語と同じ回に測った時間

Python 3.14.4 と NumPy 2.3.5、[R 4.5.2](../../../tools/script-time/summaries.R)。
予熱 1 回と本計測 15 回を順番に折り返す。プロセスと実行スレッドを再利用し、
BLAS と OpenMP のスレッド数を 1 に固定した。確認用の短い初回の測定は
[用意済み](first-prepared.txt)、[列生成込み](first-all.txt)各 3 回。
中央値の単位は ms。集計順と中間値の扱いは処理系ごとの標準的な実装に従う。
R と NumPy は前記 5 例で参照値に対して相対誤差 2e-14 以下を確認。
NumPy の母共分散は 2 × 2 行列を作るため、1 成分だけ求める Yuami とは仕事量が異なる。
NumPy の後列は入力の生成時に配列を再利用し、重み付き母分散でも元の x を作業用に使う。
別の回である上の 128 組と時間を直接比較しない。

| 条件と計算 | Yuami 基準 | Yuami 変更後 | NumPy | NumPy 再利用 | R |
| --- | ---: | ---: | ---: | ---: | ---: |
| [用意済み](stream-prepared.txt)・母分散 | 0.714 | 0.543 | 0.276 | 0.680 | 0.550 |
| 同・母共分散 | 1.415 | 1.007 | 2.171 | 2.771 | 1.035 |
| 同・重み付き母分散 | 1.870 | 1.712 | 1.011 | 0.785 | 2.286 |
| 同・重み付き平均 | 0.555 | 0.606 | 0.258 | 0.340 | 1.071 |
| 同・逆数の平均 | 0.101 | 0.106 | 0.109 | 0.072 | 0.319 |
| [列生成込み](stream-all.txt)・母分散 | 0.960 | 0.864 | 1.495 | 1.461 | 1.495 |
| 同・母共分散 | 2.106 | 1.642 | 4.386 | 4.400 | 3.023 |
| 同・重み付き母分散 | 2.795 | 2.568 | 3.043 | 1.897 | 4.039 |
| 同・重み付き平均 | 0.959 | 0.954 | 0.694 | 0.845 | 1.801 |
| 同・逆数の平均 | 0.276 | 0.273 | 0.296 | 0.260 | 0.767 |

この入力では生成込みの母分散に強みがある。用意済みの母分散と重み付き計算は NumPy の
短い方より時間がかかる。列の生成規則、メモリ状態、CPU の負荷によって順位が変わり得る。
予熱を含む各試行は [用意済み](stream-prepared.jsonl)と [生成込み](stream-all.jsonl)に保存した。

## 結果の照合

[比較プログラム](compare.sh)で [入力](cases.py)ごとの出力と中断理由を [公開 API](output.rs)
から読み出した。空列、定数、非有限値、最小の非正規化数、最大の有限値、4e307 近傍、
重みの検査、符号の異なる列、大きなオフセット、ブロック長の前後を含む 311 件。
正常 223 件、中断 88 件。出力全体の SHA-256 は両方とも
`ed95820ab56e9872753cc9d9eed2094cb036aa7089240e9a1c1155ccbe11c9d3`。
両版とも `script_stats` 648 件、`script_nested_columns` 73 件が通過した。
初期の試作で分母が最後の引数に係った誤りは分散分析の 2 件が検出した。
積和を独立した束縛にして修正し、`anova::` の 3 件を再検査してから上の測定を行った。
新たに 515 行で二乗列と丸めが一致することを検査し、変更前後で通過した。

公開候補 `6a532c0b9f` では同じ機能構成のリリースライブラリで `script_stats` 649 件、
`script_nested_columns` 73 件を確認した。開発ビルドで新規テスト、`cargo fmt --check`、
`cargo xtask check-graph`、`cargo check --workspace`、`yu-playground` と
`yumark-editor-wasm` の Wasm 検査も通過。既存の `letter` 未使用警告がある。

## 再現

[ソース準備](prepare.sh)で再構成した両版の標準ライブラリ、yu-core のソースとビルド関連、
計測用スクリプトを実験時の複製と比較して一致を確認した。再現には履歴を含む clone と
[リリースビルド](build.sh)用の依存パッケージ、Python、NumPy、R、Valgrind と
その C ヘッダを用いる。両版の間でプロファイルを共有し、yu-core だけ作り直す。

```bash
set -euo pipefail
ulimit -s 65536
d=$(realpath notes/verification/2026-12-29-column-scans)
w=$(mktemp -d)/runs
bash "$d/prepare.sh" "$w"
bash "$d/build.sh" "$w" control stream
a=$w/control-rlib b=$w/stream-rlib
export YUAMI_CACHE=off YULANG_CACHE=off OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export MKL_NUM_THREADS=1 R_DEFAULT_PACKAGES=utils,stats,methods
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
cd "$w/control"
bash "$d/compare.sh" "$d" "$a" "$b"
for mode in prepared all; do
    opts=()
    if [[ $mode == prepared ]]; then opts+=(--prepared); fi
    nice -n 9 taskset -c 6-8 python3 -B tools/script-time/summaries.py "$a" \
        --case reciprocal --case variance --case weighted --case wvar --pairs 3 --r \
        "${opts[@]}" > "$w/first-$mode.jsonl"
    nice -n 9 taskset -c 6-8 python3 -B tools/script-time/summaries.py "$a" "$b" \
        --case variance --case covariance --case wvar --case weighted --case reciprocal \
        --pairs 15 --r --counts "${opts[@]}" > "$w/stream-$mode.jsonl"
done
nice -n 9 taskset -c 6-8 python3 -B "$d/balance.py" "$a" "$b" > "$w/stream.csv"
nice -n 9 taskset -c 6-8 python3 -B "$d/balance.py" "$b" "$a" weighted wvar > "$w/reverse.csv"
for lib in "$a" "$b"; do
    mkdir "$lib-ir"
    nice -n 13 taskset -c 6,7 bash "$d/ir.sh" "$lib" "$lib-ir" variance covariance weighted wvar
done
```

保存した両版の区間を再計算するにはリポジトリのルートで次を実行する。

```sh
d=notes/verification/2026-12-29-column-scans
for name in stream reverse; do python3 -B "$d/balance.py" "$d/$name.csv"; done
```

[計時記録](meter.tsv)は 119.25 秒。親、Yuami の各ワーカーと R を数えて
初回 12、15 回の比較 24、順番を均した比較 27、反転 11、命令数 8 の計 82 起動。
拡大枠は 120 起動、40 分。
