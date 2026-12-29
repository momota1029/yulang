# 6 万行の売上集計で読み取りから出力までを短縮

[前回と同じプログラム](table.yu)の実経過時間が、予熱後の中央値で **64.001 ms から 12.260 ms** に短縮した。
この入力での Yulang の所要時間は Polars より **29.0%**、R data.table より **59.1%** 短く、
Rust より **26.8%** 長かった。今回の目標だった 10 ms には最短の試行でも届かなかった。

| 処理系 | 実経過時間 (ms) | CPU 時間 (ms) |
| --- | ---: | ---: |
| Yulang 変更前 | 64.001（30.162–70.289） | 64.011（30.175–65.395） |
| Yulang 変更後 | 12.260（12.003–13.837） | 12.263（12.011–13.841） |
| Rust | 9.672（9.086–9.833） | 9.596（8.876–9.727） |
| Polars | 17.273（16.666–21.330） | 16.576（14.804–17.124） |
| R data.table | 30（30–34） | 29（26–34） |

[実測値](compact.jsonl)のうち、各処理系で予熱 1 回を除いた 3 回の中央値（最小–最大）。
毎回ファイルを開いてから全グループの結果をメモリ上に整形するまでを測った。
起動、コンパイル、検算を除く。Yulang は新旧とも全試行で `script` を使った。
[前回](views.md)と入力 CSV の 1,361,078 バイト、期待する出力の 36,775 バイトはそれぞれ同一。
全 20 試行で、初出順に並べた 1,000 店舗の件数・数量・売上が独立した整数計算とバイト単位で一致した。

共用マシンで表の順に測定した。新旧の中央値の比は実経過時間、CPU 時間とも **5.22 倍**。
ただし変更前は最短と最長で 2 倍以上の開きがあり、[前回の記録](views.md)の変更後 27.690 ms とも差が大きい。
今回は変更後の最長が変更前の最短より短く、改善の方向は明瞭だが、倍率には不確かさがある。
比率は今回の丸める前の中央値から計算した。別の環境、入力のサイズや分布、引用符のある CSV、
起動込みの時間、ピークメモリ、各変更の寄与はこの比較からは分からない。

## 何を減らしたか

[前回の実装](views.md)と同じく、全行で列の個数を検査し、列名や数値エラーの扱いを
[標準ライブラリ](../../../../../lib/std/stats/table.yu)に残す。入力全体とセルの位置はメモリに保持する。
表の処理はこの入力でバイト数とセル数に比例し、辞書は平均定数回の照合を想定する。
集計の式と列数が固定なら、集計に必要な時間は行数と店舗数の和に比例する。

- [読み取り](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/rectangle/ascii.rs)では、
  引用符のない 4 GiB 未満の ASCII 入力で、区切りが CR と LF 以外の 1 バイトなら、
  区切りと LF を 16 バイト単位で一緒に検出する。x86-64 では SSE2 を使い、端数は 1 バイトずつ調べる。
  [FieldBoundary](../../../../../lean/Yulang/FieldBoundary.lean) で考慮する書記素のうち、
  ASCII で複数バイトになるのは CRLF だけで、行末の CR は空白と同じく取り除く。
  区切りのある行は全項目が空でも残す。ほかの文字列や大きい入力は従来の処理に戻る。
- [表の位置情報](../../../../../crates/yu-core/src/recursive/branch/vm/lists/fields.rs)は
  上記の条件を満たす場合、始点と終点をそれぞれ 32 ビットで保持する。64 ビット環境で
  1 セル 16 バイトから 8 バイトになる。最初の 4 KiB で実際に出力したセル数から追加領域を見積もり、
  予約を最大 2²⁰ セルに制限する。見積もりが過大なら最後に縮める。
  表を作ったときと同一の行幅リストに限り、列ごとの全幅検査を省く。弱参照で識別し、
  セルを切り出したときはその情報を引き継がない。
  [NestedColumns](../../../../../lean/Yulang/NestedColumns.lean) の行境界、列の位置は変えない。
- [十進変換](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/numbers.rs)は
  [符号を含む 8 バイト以内の整数と小数](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/numbers/short.rs)で、
  1 バイトずつの範囲検査を一つの 64 ビット整数上でまとめて行う。小数点を除き、
  隣の桁と組み合わせて 2 桁ずつ、次に 4 桁ずつ、最後に最大 8 桁の仮数に直す。
  仮数と 10 のべきはどちらも正確に binary64 に入る。除算を 1 回だけ行い、最後に符号を付ける。
  指数表記、欠損、範囲外の入力は従来の変換で扱う。
- [キーの番号付け](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/levels.rs)では
  12,288 行以上の列で 16 バイト以下の名前に 4,096 個の固定枠を使う。最初に枠を使った文字列を保持し、
  一致は長さと名前全体で判定する。8〜16 バイトの名前は両端 8 バイトの比較で全体を覆える。衝突した別の名前と長い名前は従来の辞書で扱う。
  追加領域はこの環境で 96 KiB。重複が少ない列では照合が余計になる場合がある。
  [BiocFiles.level_codes](../../../../../lean/Yulang/BiocFiles.lean) と同じく、番号は初出順に振る。
- [添字ごとの加算](../../../../../crates/yu-core/src/recursive/branch/vm/sum/scatter.rs)では、
  定数、列の読み取り、2 列の積のいずれかなら、行の走査前に型と入力列を確定する。
  [RowExpression](../../../../../lean/Yulang/RowExpression.lean) と
  [FilteredColumns](../../../../../lean/Yulang/FilteredColumns.lean) に対応する式と更新の順序を保つ。
  積と和を融合せず、整数の桁あふれなどがあれば作業用の結果を破棄して通常のループを実行する。
- [小数の表示](../../../../../crates/yu-core/src/recursive/branch/numbers.rs)では
  [Number.showFloat](../../../../../lean/Fresh/Number.lean) の正確な十進表記に必要な桁数を先に決める。
  既約な分母が 2ᵏ で k が正なら、奇数の分子を 5ᵏ 倍した末尾は 5 なので小数部はちょうど k 桁になる。
  整数値と正負のゼロは小数部を 1 桁残す。最小の正の非正規化数では従来どおり 1,074 桁必要になる。
  [文字列の連結](../../../../../crates/yu-core/src/recursive/branch/vm/text.rs)は
  [UnionFlow の表示と連結](../../../../../lean/Fresh/UnionSafe.lean)だけで構成される式を検査し、
  リテラルと変数の値を順に一つのバッファへ書き出す。ほかの命令やタグ付きの値は通常の実行器に任せる。

これらは核との対応の説明であり、Rust の判定や実行器の等価性は未証明。Lean の変更、実行、公理監査は行っていない。

## 計測の再現

2026-12-26、WSL2 Linux 6.18.58.1、Core i7-12700 の論理 CPU 8。
rustc 1.100.1、Python 3.14.4、Polars 2.2.0、R 4.5.2、data.table 1.17.0。
Yulang は release、syntax と mimalloc が有効、JIT は無効。
[比較スクリプト](compare.py)が各ライブラリの並列数を 1 に制限する。
[前回と同じ生成方法と処理内容](README.md#比較する仕事)を使った。
Rust は正しい入力形式を前提とし、Polars と R は列型を指定した。

比較元は `7e40107465`。公開前に先端に載せ直したため、同じ比較元に実装 8 コミットと検査用スクリプトの差分だけを適用する。
実測では変更前のビルドから依存物を複製し、`cargo clean --release -p yu-core` でコアを再ビルドした。

```sh
h=notes/verification/register-throughput/groups/mixed
work=$(mktemp -d)
git worktree add --detach "$work/before" 7e40107465
git worktree add --detach "$work/after" 7e40107465
record=$(git log -1 --format=%H --diff-filter=A -- "$h/compact.jsonl")
git diff "$record~10" "$record^" -- crates/yu-core/src "$h/verify.py" | git -C "$work/after" apply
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
python -B "$h/compare.py" "$before" "$after" --cpu 8 --rows 60000 --seed 16002 > "$work/samples.jsonl"
```

## CPU サンプル

読み込み後の処理を調べるため、[計測用のコード](resident.rs)の `--check` での実行回数だけを
1 回から 64 回に増やし、各回で計時せず出力全体を照合した。プロセス開始時の処理もサンプルに含む。
変更前の調査には前回の実装と同じビルドを使った。今回の比較元までの変更は `notes/` のみ。
4,598 サンプル中、表の走査に 543、バイト検索に 483、十進変換に 498、値の表示に 342 件あった。
変更 6 件を入れた中間版では 2,758 件中、十進変換と必須列の関数に 472 件と 180 件、
行幅の再検査に 74 件があった。この結果から最後の 2 件で桁の一括変換と幅の再利用などを追加した。
どちらの調査でも損失 0 件、`/proc/schedstat` を読めない警告があった。
これらは関数自身に帰属したサンプルで、各変更による時間短縮量を表してはいない。

```sh
git worktree add --detach "$work/mid" 7e40107465
git diff "$record~10" "$record~4" -- crates/yu-core/src | git -C "$work/mid" apply
(
  cd "$work/mid" || exit 1
  export CARGO_TARGET_DIR="$work/target-mid" CARGO_BUILD_JOBS=2
  cargo build --release --locked -p yu-core --features syntax --lib --bin yulang
  cargo build --release --locked -p yu-syntax --lib
)
python -B - "$h" "$work" <<'PY'
from pathlib import Path
import runpy, sys
h, work = map(Path, sys.argv[1:])
m = runpy.run_path(str(h / "compare.py"))
(work / "expected").write_bytes(m["prepare"](work / "input.csv", 60000, 16002))
src = (h / "resident.rs").read_text().replace("if check { 1 } else { 4 }", "64")
src = src.replace("../../../../../crates/", str(Path.cwd() / "crates") + "/")
src = src.replace('"table.yu"', '"' + str(h.resolve() / "table.yu") + '"')
(work / "sample.rs").write_text(src)
for stage in ("before", "mid"):
    m["build"](work / ("target-" + stage) / "release", work / ("run-" + stage), work / "sample.rs")
PY
for stage in before mid; do
  YULANG_CACHE=off perf record -o "$work/$stage.data" -e cpu-clock:u -F 3000 -- \
    taskset -c 8 "$work/run-$stage" "$stage" "$work/input.csv" "$work/expected" --check
  perf report -i "$work/$stage.data" --stdio --no-children -n
done
```

時間と CPU サンプルの取得は、承認済みの拡大枠で計 12 起動。
短い実行の内訳を調べるための調査が 2 版それぞれ `perf record`、`taskset` 経由の実行、
`perf report` の 3 起動で各約 2 秒。処理系を分けるための比較は親と 5 つの子で計 6 起動、約 26 秒。
合計約 30 秒。事前のビルドと計時を伴わない検査は除く。

## 正しさの検査

以下は計測した版での結果。

- [売上と混在列](verify.py)は 62 件を新旧の CLI で照合。丸め、欠損、引用符、Unicode、列の更新、
  不正な表の診断を含む。追加したケースは 5,002 種類のキーを順方向、逆方向、順方向で並べた 15,006 行。
  各行の間に空白だけの行を置き、CRLF を使い、末尾の改行を省いた。
  全グループの初出順と、丸めた後の小数の全桁を Python の計算とも照合した。
- [整数列](../verify.py)は 49 件が一致し、型付きの表と Python の比較は 192 件が通過。
  [固定入力と実行例](../../verify.py)では、終了状態と標準出力・標準エラーが新旧で一致した。
  固定 610 件の型検査は成功 317、診断あり 293。現行例 60 件は型検査と実行に成功した。
- 単体は 88 件通過、計時用 1 件は既定で除外。全 ASCII 区切りのビット位置、ブロックの末尾、
  空行が多い場合の容量、短い数値の各位置に全 ASCII 文字を入れた 30,720 通りの検査、表示 204 通り、通常の VM との一致を含む。
  結合は 7 ターゲットの 693 件と統計の関連 95 件が通過した。
- 書式、依存関係、ワークスペース、既定機能を無効にしたコア、Wasm のコンパイル検査が通過した。
  全テスト、4 GiB 以上の実ファイル、Wasm の実行や速度は未検証。

```sh
cd "$work/after" || exit 1
export YULANG_CACHE=off
python3 -B "$h/verify.py" "$before" "$after"
python3 -B tools/stats/check_dataframe.py "$after"
python3 -B "$h/../verify.py" "$before" "$after"
python3 -B "$h/../../verify.py" "$before" "$after"
cargo test --locked -p yu-core --features syntax --lib -- \
  primitive::columns primitive::fields lists::fields lists::replace value::rows \
  word_tests:: binary64_display branch::vm::tests:: lists::walk lists::equality --test-threads=2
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

### 公開前の再検査

`8472db63e6` に載せ直した時点で、計測した版と `crates/yu-core/src/` の内容は同一。
並行して [DataFrame の前後比較](../../../2026-12-26-dataframe-offsets.md)が入ったため、
書式、依存関係、ワークスペースの検査に加えて、統計の関連 25 件と Python との比較 512 件を通した。
この版でも 6 万行の出力は全バイトが一致した。ここでは計時していない。
次は記録を含む版のルートで実行する。入力と期待出力には上の調査で生成したものを使う。

```sh
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 CARGO_BUILD_JOBS=2
export CARGO_TARGET_DIR="$work/tip"
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
cargo test --locked -p yu-core --features syntax --test script_stats -- \
  missing_columns streaming_groups csv_ repeated_row_indices factor dataframe::offsets:: \
  dataframe::examples:: interleaved_group_offsets ungrouped_offsets --test-threads=2
tip="$CARGO_TARGET_DIR/debug/yulang"
export YULANG_CACHE=off
python3 -B tools/stats/check_dataframe.py "$tip"
"$tip" run "$h/table.yu" -- "$work/input.csv" > "$work/tip-output.txt"
cmp "$work/expected" "$work/tip-output.txt"
```
