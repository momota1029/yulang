# 辞書の更新・検索と組を受ける関数の実行

1,021 件の永続辞書を作り、16,384 個のキーを引く操作が通常版で 148.1 ms から
17.0 ms に短縮した。入力の生成から計時し、起動とコンパイルの時間を除いた。
ヒットは 10,923 件で、値の合計は 5,583,605。参照した計画は
[構築](plans/2026-12-30-everyday-map.md)、[探索](plans/2026-12-30-persistent-map.md)、
[回転](plans/2026-12-30-map-balance.md)、[列挙型の取り込み](plans/2026-12-30-opened-enum.md)、
[引数](plan.md) に分けた。

## 変更した部分

* 変換の要らない複数フィールドの列挙型を構築する際、全引数がそろい、通常の呼び出しで
  深さを消費しない場合は直接組み立てる。枝に単純な名前だけが並ぶ場合は一括して取り出せる。
  ガード失敗時のため元の値を残す。`use tree::*` で開いたローカルの列挙型も、
  名前解決が選んだ族を記録し、[レジスタへの変換](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/compile/variants.rs)に使う。
* [標準辞書](../../../lib/std/data/map.yu)の `get`、`insert`、`remove` と
  `from_list` が使う内部の `put` に対し、[実行時](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/ordered.rs)に
  関数と実引数を調べる。標準モジュールの定義であり、順序が捕捉のない厳密な大小比較で、
  キーが小さい整数または文字列のときに限って、同じ木を直接たどる。
  キーの置換、回転の向き、後継の選択と件数を維持した。途中で対象外の値に出会ったら
  元の引数で標準ライブラリを実行する。深さに余裕がない場合、比較に効果があり得る場合、
  デバッガーと観測付きの実行でも元の経路を使う。
* `my visit (hits, total) i = ...` のような束縛では、組の直後に次の引数が来ると、
  以前は組を開いた時点で残りの関数を作っていた。型検査済みの単純な名前だけを束縛し、
  型変換、遅延、権限の指定を伴わない組では続く引数を同じ関数で受ける。
  デフォルト値を評価するレコードなどはその引数を受け取った時点で評価する。

## 辞書

Intel Core i7-12700 の CPU 12 に固定。各処理で予熱 3 回、本測定 9 回。実時間の中央値を ms で示す。
両版とも `syntax,pdf` の release で JIT は無効。各回は同一のプログラムに対して新たに実行を開始した。
[全 516 出力](trees-runs.csv) と [時間の範囲と CPU 時間](trees-summary.csv) では
`Yuami` が変更前、`OtherYuami` が変更後。更新の際に Python の dict、Node の Map と
Rust の BTreeMap は元の辞書の複製を 1 度作り、Yuami、Python の AVL、
OCaml の Map は永続データ構造を使う。作成、置換、削除では昇順の全件の集計も含む。

| 作成を含む操作 | 前 | 後 | Python AVL | Python dict | OCaml | Rust | Node |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,021 件作成 | 24.79 | 6.78 | 6.29 | 0.46 | 0.21 | 0.11 | 0.33 |
| 16,384 件検索 | 148.07 | 16.97 | 28.38 | 2.20 | 1.41 | 0.68 | 0.37 |
| 2,048 件置換 | 73.08 | 15.56 | 21.77 | 1.04 | 0.70 | 0.25 | 0.70 |
| 511 件削除 | 45.37 | 10.50 | 10.41 | 0.78 | 0.35 | 0.18 | 0.63 |

部分適用しておいた `get original` を使うと 146.69 → 24.78 ms。
ローカルに書いた AVL 木と比較関数を使う `indirect` では 300.76 → 117.49 ms。
同じ関数の構築子をすべて修飾した `indirect_qualified` は 127.22 → 115.19 ms。
名前解決後に同じ実行経路に入れるため、表記による差が小さくなった。

最後に組で引数を区切るかだけを変えて[同じ比較](last-runs.csv)を行った。
[集計](last-summary.csv)で `Yuami` が組までを先に受け取る版、`OtherYuami` が変更後。
検索 20.04 → 15.24 ms、作成 6.38 → 6.43 ms。
[日常処理 7 本](tuple-daily.txt)の Python 比は 3.18 → 3.19 倍だった。

## 日常処理

[前回](../2026-12-30-everyday-release/README.md)の 17 本と fold の変形例。
CPU 16 に固定して 12 周を測った。[入力のハッシュと出力](inputs.csv)、
[予熱を含む 7,632 個の測定値](times.csv)、[集計](daily.txt)。
日常処理は各起動で 2 回予熱後 4 回、変形例は 1 回予熱後 3 回の中央値を取り、
それぞれ 12 組の中央値を使った。JIT は変更後の機能有効版で、全処理が機械語になるわけではない。

| 入力 | 前 | 後 | JIT | Python | Node |
| --- | ---: | ---: | ---: | ---: | ---: |
| 単語集計 | 10.461 | 1.695 | 1.793 | 0.102 | 0.648 |
| 二分木 | 10.749 | 8.937 | 9.128 | 1.588 | 0.442 |
| 式の木 | 4.904 | 4.742 | 4.712 | 1.666 | 0.134 |
| レコードの更新 | 3.597 | 3.507 | 3.522 | 2.065 | 0.297 |
| ライフゲーム | 4.260 | 4.615 | 4.451 | 17.031 | 0.672 |
| 幅優先探索 | 1.436 | 1.402 | 1.340 | 0.203 | 0.096 |
| バイト列 | 0.157 | 0.164 | 0.094 | 0.258 | 0.153 |
| 文字列の連結 | 2.175 | 2.176 | 2.235 | 0.600 | 0.293 |
| 多倍長整数 | 2.387 | 2.262 | 2.327 | 0.312 | 0.354 |
| 分数の和 | 1.707 | 1.731 | 1.754 | 0.262 | — |
| 最大公約数 | 6.749 | 6.579 | 4.929 | 2.128 | 0.392 |
| ナップサック | 0.623 | 0.645 | 0.077 | 1.439 | 0.082 |
| 例外風の効果 | 5.358 | 5.301 | 5.676 | 1.385 | 7.132 |
| 生成器 | 3.830 | 3.852 | 3.940 | 0.422 | 0.626 |
| ログ | 0.954 | 1.004 | 0.974 | 0.188 | 0.430 |
| パターンの振り分け | 0.084 | 0.086 | 0.083 | 0.057 | 0.050 |
| 物理計算 | 30.830 | 35.580 | 31.700 | — | — |

Python と比較できる 16 本の時間比の幾何平均は 3.35 → 2.97 倍（JIT 版 2.48 倍）、
Node と比較できる 15 本では 6.59 → 5.79 倍（JIT 版 4.77 倍）だった。
ビルドが並行した。個別に遅く見えるライフゲームやバイト列のほか、小差は解釈に注意を要する。

## 再現

[ソース](versions.sh)の `base` は相互再帰の推論の変更を含み、その直後の別の組版変更を含まない。
`combined` は辞書・構築子・取り込みの変更まで、`plain` は組の引数も含む。
通常版の各ディレクトリで `cargo build --locked --release -p yu-core --features syntax,pdf --lib --bin yuami` を実行する。
`plain` の JIT 版は別の出力先に `syntax,pdf,jit` でビルドする。
以下の `base`、`combined`、`plain`、`jit` はそれぞれの release 出力先の絶対パス。
辞書には 12 月 30 日に提供された比較用ファイル群 `EVIDENCE` と
[対象ファイルのハッシュ](sources.sha256)、日常処理には同日に提供された `V2` を使う。
この記録のあるディレクトリで実行する。

```bash
set -eu
ulimit -s 65536
d=$(mktemp -d)
sha256sum -c <(sed "s|  |  $EVIDENCE/|" sources.sha256)
bash trees.sh "$EVIDENCE" "$d/trees" "$base" "$plain" 12 trees
bash trees.sh "$EVIDENCE" "$d/last" "$combined" "$plain" 12 last
run=../2026-12-30-everyday/daily.py
taskset -c 16 python3 -B "$run" "$V2" 12 all \
  "base=$base/yuami" "plain=$plain/yuami" "jit=$jit/yuami" >"$d/daily.csv"
python3 -B "$run" "$d/daily.csv"
taskset -c 8 python3 -B "$run" "$V2" 12 wordcount,bst,evaltree,bank,life,gen,errors \
  "before=$combined/yuami" "after=$plain/yuami" >"$d/separate.csv"
python3 -B "$run" "$d/separate.csv"
python3 -B cases.py "$d/map"
cp update.yu "$d/map"
for variant in "$plain" "$jit"; do
  bash ../2026-12-29-word-counts/link.sh ../2026-12-30-indexed-sums/check.rs \
    "$variant" "$d/check"
  "$d/check" "$d"/map/*.yu
done
```

[99 例の生成](cases.py)と[文字列の更新](update.yu)の[全結果](maps.tsv)は
Script、通常実行、観測付き実行で一致し、JIT 機能の有無でも一致した。
逆順、同値キー、任意精度整数、ユーザー定義の比較、追加や削除後の元の辞書を含む。
ほかに[取り込みの 10 例](opened.tsv)と[組の引数の 5 例](tuples.tsv)を照合した。

## 取り込み時の検査

並行した変更を含む `dcf323761e` に重ねた。`syntax,pdf` の関連ライブラリは
765 件通過、14 件無視。列・コールバック・型・実行の結合テストは通常版 2,523 件、
JIT 版 2,078 件。CLI は両版各 82 件が通った。両版で同じテスト名のものを含む。
`cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace` と
`yu-core` の既定機能を無効にした検査も通った。
