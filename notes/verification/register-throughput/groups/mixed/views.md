# 表のセルを必要なときに取り出し、同じ添字への加算をまとめる

6 万行から 1,000 店舗の件数・数量・売上を出す処理が、予熱後の実経過時間の中央値で
**492.604 ms から 27.690 ms** に短縮した。実経過時間で **17.79 倍**、CPU 時間で **17.78 倍**。
変更後の実経過時間は R data.table の 1.54 倍、Polars の 2.72 倍、Rust の 3.81 倍だった。

| 処理系 | 実経過時間 (ms) | CPU 時間 (ms) |
| --- | ---: | ---: |
| Yulang 変更前 | 492.604（436.938–500.561） | 492.489（436.922–500.453） |
| Yulang 変更後 | 27.690（22.617–31.421） | 27.697（22.625–31.431） |
| Rust | 7.269（5.837–7.826） | 7.268（5.844–7.834） |
| Polars | 10.188（9.588–12.308） | 10.080（9.498–12.206） |
| R data.table | 18（18–19） | 18（18–19） |

[実測値](views.jsonl)のうち各処理系の予熱 1 回を除く 3 回の中央値（最小–最大）。
速度比は表示用に丸める前の中央値を使用した。毎回ファイルを開いてから全出力をメモリ上に整形するまでを測り、
起動とコンパイル、検算を除いた。両版とも実行器は全試行で `script`。
Rust は既知の正常な形式を前提に処理し、Polars と R には列型を指定した。
Yulang では一般の表として行も取り出せる状態を保つ。

[前回の記録](README.md)とプログラム、入力 CSV（1,361,078 バイト）、期待する出力は同じ。
予熱を含む全 20 回で、初出順に整形した全店舗の出力が Python の整数計算とバイト単位で一致した。
前回の変更後は 1,023.787 ms だったが、今回の比較元は 492.604 ms。
共用環境の負荷などが異なるため、速度比は今回の同一計測内に限る。
個々の変更の寄与、他の入力規模や分布、引用符のある CSV での速度は分離して測っていない。

| 新規 CLI プロセス | 最大常駐メモリ (KiB) | MiB |
| --- | ---: | ---: |
| 変更前 | 125,420 | 122.5 |
| 変更後 | 55,960 | 54.6 |

起動を含む各 1 回の観測で最大常駐メモリは **55.4% 減**。表以外のメモリも含む。
変更後は `perf` で CPU サンプルを 68 件記録した。損失は 0 件だが、
`/proc/schedstat` が読めない警告があり、一つの関数に多くても 3 件と少ない。
次のボトルネックの順位付けには使っていない。

## 何を省いたか

[前回と同じプログラム](table.yu)で店舗名、単価、数量の列を使う。
[公開関数](../../../../../lib/std/stats/table.yu)は表や列を通常のリストとして返す。
行数、列名、数値の妥当性を確かめる順序、キーの初出順、加算順は変えない。

1. [区切りの走査](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/rectangle.rs)で
   引用符がなく全行の幅が等しい場合に、空白を除いた各セルのバイト範囲を記録する。
   空白行、複数文字の区切り、書記素の途中にある一致には、従来の分割と同じ規則を使う。
   全行の幅を確認できた場合にも、見出しの空欄と重複は Yulang 側で検査する。
   それ以外は従来の読み取りに戻す。見出しのない入力も扱う内部関数 `delimited_rows` は変更しない。
2. [スクリプト実行器](../../../../../crates/yu-core/src/recursive/branch/vm/lists/fields.rs)では
   行の長さとセルの並びを別々に保つ。見出しの参照にはその部分だけを使い、
   列は最初の位置、間隔、長さで表す。切り出した表でも現在の幅と範囲を照合してから列を選ぶ。
   文字列キーは初出時だけ保存し、数値は元のテキストを借用して変換する。
   列を保持する間は入力と範囲の配列も残る。一般のリスト操作で全要素が必要になると、その時点で展開する。
   [レジスタ実行器](../../../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/value/rows.rs)も
   範囲を共有し、選んだ行や列を取り出す時点で文字列を作る。
3. [必須の数値列](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/numbers.rs)では
   全セルを変換できれば欠損マスクを確保しない。欠損や変換範囲外の値が見つかれば列の先頭から処理し、
   後続の不正な数値を欠損より先に報告する。丸めの条件は[前回](README.md#実行器の変更と適用範囲)と同じ。
4. [添字を共有する加算](../../../../../crates/yu-core/src/recursive/branch/vm/sum/scatter.rs)では、
   スクリプト実行器が検査済みの命令列から、同じ添字で独立に更新する数値列を識別する。
   各出力を一度作業用に複製し、順番どおりに各行の値を加える。同じ添字を繰り返すときは直前の更新を使う。
   浮動小数点の積と加算を別々に丸める。最後の行は通常のループで実行する。
   範囲外の添字、短い入力、64 ビット整数の桁あふれなどで条件を満たさないときは、
   作業中の変更を公開せずに元の命令を実行する。他の出力を読む式や副作用を含むループには適用しない。

この入力では読み取りに入力バイト数に比例する時間、範囲にセル数分の領域が必要になる。
各列の選択と変換は行数とその列のバイト数に比例し、辞書操作は平均定数回の照合を想定する。
集計式と列数が固定なら集計は行数と店舗数の和に比例し、作業用の出力は店舗数分。
入力全体を保持するため、ファイルサイズに依存しないメモリでの処理は対象外である。

### 核との対応

- [NestedColumns](../../../../../lean/Yulang/NestedColumns.lean) の `boundaries`、`segment` と
  [FieldBoundary](../../../../../lean/Yulang/FieldBoundary.lean) が行と文字列の境界に対応する。
  一定幅なら第 i 行第 j 列の位置は `i * width + j` で、見出しは第 0 行となる。
- 一つの置換は [IndexedUpdate.replace_eq](../../../../../lean/Yulang/IndexedUpdate.lean) と
  [ColumnSum.replace_eq](../../../../../lean/Yulang/ColumnSum.lean)、
  独立した更新の組と末尾の再開は [FilteredColumns](../../../../../lean/Yulang/FilteredColumns.lean) の
  `pair_eq`、`resume_eq` に対応する。[RowExpression](../../../../../lean/Yulang/RowExpression.lean)
  は行の式と命令順序の関係を扱う。
  Rust の命令列の判定、各実行器の表現、浮動小数点演算までの対応は未証明。
  Lean の変更・実行・公理監査は行っていない。

## 再現手順

2026-12-26、共用の WSL2 Linux 6.18.58.1、Core i7-12700 の論理 CPU 8。
rustc 1.100.1、Python 3.14.4、Polars 2.2.0、R 4.5.2、data.table 1.17.0。
release、syntax と mimalloc が有効、JIT が無効。ライブラリの並列数を 1 に制限し、
[前回の比較](README.md#比較する仕事)と同じく各プロセスで連続して 4 回実行した。

比較元は `b4f277931d`。比較先は同じ版に今回の二つの実装コミットを適用したもの。
記録のある版で次を実行すると、比較用のツリーを二つ用意できる。

```sh
work=$(mktemp -d)
git worktree add --detach "$work/before" b4f277931d
git worktree add --detach "$work/after" b4f277931d
src=crates/yu-core/src/recursive/branch/vm/primitive/columns/rectangle.rs
impl=$(git log -1 --format=%H --diff-filter=A -- "$src")
git diff "$impl~2" "$impl" -- crates/yu-core lib/std | git -C "$work/after" apply
for stage in before after; do
  (
    cd "$work/$stage" || exit 1
    export CARGO_TARGET_DIR="$work/target-$stage" CARGO_BUILD_JOBS=2
    cargo build --release --locked -p yu-core --features syntax --lib --bin yulang
    cargo build --release --locked -p yu-syntax --lib
  )
done
before="$work/target-before/release/yulang"
after="$work/target-after/release/yulang"
h=notes/verification/register-throughput/groups/mixed
python -B "$h/compare.py" "$before" "$after" --cpu 8 --rows 60000 --seed 16002 > "$work/samples.jsonl"
```

実測では比較先のビルド先に比較元の依存物を複製して `cargo clean --release -p yu-core` を実行し、
変更したクレートをビルドし直した。計測コードは新旧で共通。
最大常駐メモリは同じ入力を使う CLI の別実行で取得した。変更後のみ CPU サンプルも採取した。

```sh
export YULANG_CACHE=off
python -B - "$h" "$work" <<'PY'
from pathlib import Path
import runpy
import sys
h, work = map(Path, sys.argv[1:])
prepare = runpy.run_path(str(h / "compare.py"))["prepare"]
(work / "expected").write_bytes(prepare(work / "input.csv", 60000, 16002))
PY
/usr/bin/time -o "$work/old.rss" -f '%M' taskset -c 8 "$before" run "$h/table.yu" -- "$work/input.csv" > "$work/old.out"
perf record -o "$work/after.data" -e cpu-clock:u -F 1000 -- \
  /usr/bin/time -o "$work/new.rss" -f '%M' taskset -c 8 "$after" run "$h/table.yu" -- "$work/input.csv" > "$work/new.out"
cmp "$work/old.out" "$work/expected"
cmp "$work/new.out" "$work/expected"
perf report -i "$work/after.data" --stdio --no-children -n
```

計時の対象は比較スクリプトと 5 プロセス、メモリ確認の 2 版（各 `time` と `taskset` 経由の実行）、
変更後の `perf record` と `perf report`。処理系ごとの独立プロセスとメモリの別計測のため、
承認済みの拡大枠で計 12 起動を使用した。比較は約 15 秒、メモリとプロファイルは計約 1 秒。
ビルドと計時を伴わない検査を除く。

## 正しさの検査

- [混在列の検査](verify.py)は 61 件が新旧で一致した。見出しと行幅のエラーの優先順位、
  投影後の変更と元の値、空のリスト、切り出した表、文字列の元の表記を含む。
  端数のある小数と、乗算と加算を融合すると結果が変わる例を実際の売上プログラムでも照合した。
- [整数列の検査](../verify.py)は 49 件、型付きの表と Python の照合は 192 件通過。
  [固定入力と実行例](../../verify.py)も新旧の終了状態、標準出力、標準エラーが一致した。
  固定 610 件の型検査は成功 317、診断あり 293。現行例 60 件は型検査と実行の両方に成功した。
- 単体は 71 件通過、計時用の 1 件は既定で除外。加算の成功回数と通常の VM との一致を検査した。
  添字の範囲外、入力の不足、桁あふれ、他の出力の参照、副作用のあるループも含む。
  結合は 7 ターゲットの 693 件と統計の関連 95 件が通過した。全テストは実行していない。
- 書式、依存関係、ワークスペース、既定の機能を無効にしたコア、Wasm のコンパイル検査を通過した。
  Wasm の実行と速度は未検証。

```sh
python3 -B "$h/verify.py" "$before" "$after"
python3 -B tools/stats/check_dataframe.py "$after"
python3 -B "$h/../verify.py" "$before" "$after"
python3 -B "$h/../../verify.py" "$before" "$after"

cargo test --locked -p yu-core --features syntax --lib -- \
  primitive::columns primitive::fields lists::fields lists::replace value::rows \
  word_tests:: lists::walk lists::equality --test-threads=2
cargo test --locked -p yu-core --features syntax --test cps_runtime --test cli_cps \
  --test script_nested_columns --test script_text --test script_arrays --test script_list_view \
  --test script_lists --no-fail-fast -- --test-threads=2
cargo test --locked -p yu-core --features syntax --test script_stats -- \
  missing_columns streaming_groups csv_ repeated_row_indices factor bioc_storage:: dataframe:: \
  table group rejects_invalid_inputs_before_recycling_or_dropping_observations --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
cargo check --locked -p yu-core --no-default-features
cargo check --locked -p yu-playground --target wasm32-unknown-unknown
```
