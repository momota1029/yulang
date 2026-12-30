# 日常処理の一括照合と時間の比較

12 月 30 日の提供入力 `v2/ev` 17 本と `v2/lv/mods.yu` の変形例を実行した。
測定の基準は `84d3fd19da`。同じソースに実行器の変更だけを重ねた版と比較した。
新しい小数メソッド、組版の編集、並行して進んだ型推論の変更はこの測定には含めていない。
[再構成スクリプト](versions.sh)の出力と測定に使った実装を照合した。

## 実行時間

i7-12700 の論理 CPU 16 に固定。Rust 1.100.1 の release 版、Python 3.14.4、
Node 26.14.0。プログラム内の計時を用い、起動とコンパイルを除く。
12 周、入力順をシャッフルし、処理系の順序を周回ごとに反転した。
各起動内で日常処理は予熱 2 回と計測 4 回、変形例は予熱 1 回と計測 3 回。
まず起動内の中央値を求め、次に 12 周の中央値を取った。単位は ms。
[集計と範囲](summary.txt)、[各回の値](times.csv)、[入力プログラムのハッシュと出力](inputs.csv)を保存した。
7,632 件の結果を予熱も含めて照合した。計時用の起動は 1,020 回、ハーネスは 77.89 秒。

| 入力 | 通常版の前 | 通常版の後 | JIT 有効 | Python | Node |
| --- | ---: | ---: | ---: | ---: | ---: |
| バイト列の母音数 | 4.030 | 0.196 | 0.111 | 0.288 | 0.274 |
| ライフゲーム | 106.619 | 6.122 | 6.215 | 21.486 | 0.852 |
| ナップサック | 0.998 | 0.706 | 0.105 | 1.561 | 0.098 |
| 単語の出現回数 | 13.811 | 13.956 | 13.665 | 0.143 | 0.781 |
| 二分木への挿入と走査 | 11.380 | 12.807 | 12.001 | 1.656 | 0.491 |
| 幅優先探索 | 1.781 | 1.683 | 1.467 | 0.232 | 0.106 |
| 剰余で添字を求める fold | 68.469 | 1.091 | 1.114 | — | — |
| 内側の fold と外側の値の和 | 14.746 | 0.463 | 0.430 | — | — |

比較相手が共通の入力だけで、各入力の実行時間の比の幾何平均を求めた。

| 所要時間の比 | 本数 | 通常版の前 | 通常版の後 | JIT 有効 |
| --- | ---: | ---: | ---: | ---: |
| Yuami / Python | 16 | 5.341 | 3.506 | 3.049 |
| Yuami / Node | 15 | 10.122 | 6.463 | 5.585 |

`physics` には両言語の対応例がなく、`harmonic` は Python だけと比べた。
JIT は機能を有効にしたビルドを表す。個々の反復が機械語になったかは
検査時に別に調べた。単語の集計や木の更新は依然として遅い。
`errors`、`physics`、`nested_acc` などは通常版で中央値の増加が見られた。
他のビルドが並行しており、各回の変動も大きい。小差や個々の処理での優劣を
全体に当てはめることはできない。

## 結果の照合

[一括検査](compare.sh)は従来の Script、通常実行、観測用の実行を比較し、
両ビルドでの結果も比較する。各行の数値は命令の種類ごとの処理数で、
異常終了の場合はエラー内容を記録した。

| 対象 | 件数 | 通常版 | JIT 有効 |
| --- | ---: | --- | --- |
| [計算した添字](../2026-12-30-everyday/README.md) | 64 | [結果](plain-everyday.tsv) | [結果](jit-everyday.tsv) |
| [独立した初期値](../2026-12-30-separate-folds/README.md) | 52 | [結果](plain-separate-folds.tsv) | [結果](jit-separate-folds.tsv) |
| [バイト列](../2026-12-30-boxed-columns/README.md) | 30 | [結果](plain-boxed-columns.tsv) | [結果](jit-boxed-columns.tsv) |
| [短い集計](../2026-12-30-short-reductions/README.md) | 44 | [結果](plain-short-reductions.tsv) | [結果](jit-short-reductions.tsv) |
| [小数の更新](../2026-12-30-real-local-state/README.md) | 33 | [結果](plain-real-local-state.tsv) | [結果](jit-real-local-state.tsv) |

[列の型変換と代入](../2026-12-30-cast-cell/README.md)、
[文字列の位置](../2026-12-30-text-positions/README.md)、
[正規表現の再利用](../2026-12-30-regex-reuse/README.md)は個別に測った。

## 再実行

`versions.sh` に新しいディレクトリを指定し、得られた `before` と `after` の各ルートで
`cargo build --locked --release -p yu-core --features syntax,pdf --bin yuami --lib`
を実行する。`after` の JIT 版だけ別の出力ディレクトリに `syntax,pdf,jit` でビルドする。
`before`、`after`、`jit` にそれぞれの release 出力の絶対パスを設定する。
照合用の入力はリポジトリ内だけで生成できる。速度比較には外部入力 `V2` が必要。

```bash
ulimit -s 65536
bash compare.sh "$work" "plain=$after" "jit=$jit"
run=../2026-12-30-everyday/daily.py
taskset -c 16 python3 -B "$run" "$V2" 12 all \
  "before=$before/yuami" "after=$after/yuami" "jit=$jit/yuami" > run.csv
python3 -B "$run" run.csv
```
