# 型付きの表と列演算の検証（2026-12-26）

[使い方](../../examples/stats/dataframe.md) ／ [店舗別の予測](../../examples/stats/dataframe.yu) ／ [計測用スクリプト](../../tools/script-time/dataframe.py)

## 検証対象

`853f7dfa5f` を基点に開発し、初版を `dfaba89b1e` で取り込んだ。初版の関数 70 個に系列の変換と選択 10 個を加えた。
型付きの表、グループ、結合、縦横の変換、モデル行列、件数・分類応答の 6 モジュールで、
関数 80、列型を表す定数 4、構造体 9、role 5 が対象である。
同じ計算をメソッドで呼ぶ場合は重複して数えない。パーサー、型規則、VM の命令は変更していない。

- 数値と真偽値は読み込み時に検査し、値と観測位置を別の `array` に持つ。列番号から型付きの系列を取り出す時に型を検査する。
  取り出した系列の `filled` は、欠損がない場合も要素型の異なる引数を型検査で拒否する。
- 1 列の変換は観測位置を保ち、2 列の計算では両方を観測した行だけを使う。`coalesce` は左の観測値を優先する。
  `if_else` は条件または選択した側の値が欠損なら欠損を返す。列の対応は位置による。
- グループ化には欠損も一つの成分として参加する。結合はすべてのキーが観測された行に限定する。
  2⁵³ と 2⁵³+1 は異なる整数キーで、浮動小数点数の +0 と −0 は同じキーになる。
- 補完値とカテゴリの水準を学習表から求める。評価表の列順を変えても、列名と行番号を使って入力と予測を対応させる。
  観測時間つきの予測で返すのは、指定した時間に対する件数である。
- 入力で欠損を表す空欄と `NA` は、メモリ上の文字列列では観測値にもなり得る。
  その観測値を失う書き出しは拒否する。引用した文字列中の空白、引用符、改行は保存する。

## 再現

Linux x86-64、Rust 1.100.1、Lean 4.35.0。コマンドはリポジトリのルートから実行する。
ビルド先と比較用のファイルは作業ごとに分けた。

```sh
out=$(mktemp -d)
export CARGO_TARGET_DIR="$out/target" CARGO_BUILD_JOBS=1 YULANG_CACHE=off
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
bin="$CARGO_TARGET_DIR/release/yulang"
CARGO_INCREMENTAL=0 cargo build --locked --release -p yu-core --features syntax --bin yulang --lib
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo test --locked -p yu-core --features syntax,pdf --test script_stats -- \
    dataframe:: preparation:: model_data:: responses:: methods:: features:: \
    streaming_groups_use_first_appearance_and_exact_keys \
    repeated_row_indices_and_factor_levels_apply_to_new_observations \
    stable_order_and_interpolation_preserve_input_and_ties \
    stable_merges_preserve_ties_across_complete_and_partial_runs \
    pairs:: missing_columns_stay_aligned_including_final_empty_fields \
    csv_keeps_quoted_separators_line_breaks_and_escaped_quotes \
    bioc_storage::selecting_an_entire_fallback_column_does_not_copy_both_arrays_per_row \
    --test-threads=1
cargo test --locked -p yu-core --features syntax,pdf --test script_modules -- \
    grouped_star implicit_paths_remain_available imports_use_the_same_lexical_module \
    a_local_glob_does_not_install_bundled_helpers prelude_constructors_participate \
    named_imports_keep_export_positions imported_named_struct_constructor band:: --test-threads=1
cargo test --locked -p yu-core --features syntax,pdf --test cli_cps -- \
    linked::bundled_ linked::an_unread_linked_alias linked::a_live_linked_alias \
    linked::an_unapplied_numeric_alias linked::declarations_reexports \
    linked::statistics_module_keeps_numeric linked::a_default_method_resolves \
    linked::unopened_helpers --test-threads=1
"$bin" run examples/stats/dataframe.yu
python3 -B tools/stats/check_guide.py "$bin" --write-yu "$out/guide"
python3 -B tools/stats/check_methods.py "$bin" --write-yu "$out/methods"
```

整形・依存関係・ワークスペース検査は通過した。対象を選んだ `script_stats` の 81 件が通過した。
[DataFrame の回帰検査](../../crates/yu-core/tests/script_stats/dataframe.rs) 41 件のうち、
[系列と名前の選択](../../crates/yu-core/tests/script_stats/dataframe/series.rs)に関する検査が 13 件ある。
ほかの 40 件には配列のコピー数の検査も含む。全ワークスペースの全テストは対象に含めていない。

系列の検査では、条件と左右の値に真・偽・欠損を割り当てる 27 通りを Rust の `Option` で計算した。
整数と小数から派生列を作る検査では、コールバックの出力から呼び出し回数、順序、実測の 0 の扱いを確認した。
値の配列が 2 要素、マスクが 1 要素の系列を手で作ると、初版では `options` は 1 要素、`required` は 2 要素を返した。
修正後は系列の読み取り・変換時に長さを検査し、不一致を利用者の関数を呼ぶ前に報告する。

[統計ガイドの検査](../../tools/stats/check_guide.py)で既存の 143 例を実行した。
ガイドが開く 82 モジュールから公開値 1,200 個をまとめて束縛し、
型・role 148 個を含めて公開名の重複とガイドへの記載漏れを検査した。
別に定義元の 84 モジュールから公開値をすべて別名で指定し、構造体 69 個も名前で取り込んだ。
両方の検査で全公開値を束縛し、平均と中央値の出力を確かめた。
`std::stats::methods` の統計メソッド 807 個と対応する関数の出力も一致した。系列のメソッドは上の回帰検査で扱う。
店舗別の予測の例では、学習に使う行は 0 から 7、予測列は `[just 11.0, nil, just 4.0, nil]` になった。

### 特徴変換をつなぐメソッド

基点の `853f7dfa5f` と修正前の両方で [特徴変換の例](../../examples/stats/features.md)を単独で実行すると、
`train.fit_pipeline z_scaler (pca_transform 2)` が `Ambiguous("Eq")` で止まった。
関数を直接呼んだ場合と、前後の処理を別々に学習した場合には実行できた。
`chain_steps` の中間列数は [feature_map](../../lib/std/stats/features.yu) と行の検証が受け取る整数である。
その型を内部で明示し、両方向の変換で共有した。利用者の例と型推論規則は変更していない。
[追加した検査](../../crates/yu-core/tests/script_stats/features.rs)は、ほかの呼び出しのない条件で
NumPy の特異値分解による二次元への射影を元の座標に戻した値と比較する。
核では [Features.chain](../../lean/Yulang/StatisticsFeatures.lean) が扱う二段の写像の合成に変更はない。

## 名前を指定した取り込み

[仕様 第 2.4 節](../../spec/02-declarations.md)に従い、
[組み込みモジュールの探索](../../crates/yu-core/src/effect/nominal/syntax/modules/bundled.rs)ではパスから依存先を決める。
初版は `*` を含む取り込みだけを探索の対象にしたため、既存の `mean` も単独指定では
`Unsupported(UseTree)` になった。選択、別名、非公開名の検査は既存の名前解決を通す。
探索時に名前指定の標準パスも組み込みモジュール一覧と照合する。同じモジュールの宣言は共有する。
上の `script_modules` 12 件と `cli_cps` 9 件で、ローカルな `std` の優先、別名の衝突、
非公開の宣言、再公開、実行経路間の一致などを確認した。

[核の `SiblingModules.Header.add`](../../lean/Yulang/SiblingModules.lean) では
`named` と `glob` が同じディレクトリから宣言元を引く。名前を指定するときは可視性と衝突を調べ、
選んだ名前だけを登録する。Rust の依存先の探索と核との対応を証明したものではない。

`role` は別の表に登録する。`FrameGrouping` を `use` の項目として直接選ぶと
`Unknown("FrameGrouping")` になる。モジュールの `group_frame` を指定した場合と
`*` を指定した場合には、どちらも `d.grouped` で同じ件数を得た。
[仕様 第 6.2 節](../../spec/06-roles.md) の `impl` の候補になる条件は変更していない。

## 外部実装と照合した範囲

Python 3.14.4、NumPy 2.3.5、SciPy 1.18.1、pandas 3.1.2、scikit-learn 1.10.0、R 4.5.2。
[比較器](../../tools/stats/compare.py)のうち表に関係する部分だけを実行した。1 項目はスカラー、配列または行列の式一つで、
個々の要素を別々に数えない。[表の比較器](../../tools/stats/check_dataframe.py)ではキーごとの出力と CSV のレコードを数える。

```sh
PYTHONPATH=tools/stats python3 - "$bin" "$out" <<'PY'
from pathlib import Path
import sys
from compare import (Suite, verify_dataframe, summaries, grouped, masked_pairs, features,
                     frame_matrices, discrete_frames, label_frames, imputation,
                     pandas_pairs, r_model_frame, r_discrete_frames, r_pairs,
                     tables, r_csv_responses)

binary, out = map(Path, sys.argv[1:])
for group, checks in [
    ("oracle", [summaries, grouped, frame_matrices, discrete_frames, label_frames, masked_pairs]),
    ("r", [r_model_frame, r_discrete_frames, r_pairs]),
    ("sk", [imputation, pandas_pairs]),
    ("features", [features]),
]:
    s = Suite(binary.resolve(), out / group)
    if group == "oracle":
        s.count = verify_dataframe(s.binary, out / group)
    for check in checks:
        check(s)
    print(group, s.count, flush=True)
s = Suite(binary.resolve())
tables(s)
r_csv_responses(s)
print("CSV", s.count)
PY
```

- 最初の `oracle` は 530 項目。表の検査 192、列の要約 101、群ごとの処理 14、モデル行列 67、
  件数・試行数・観測時間 45、分類ラベル 15、列の組ごとの処理 96 を含む。
- 38 行の表から派生列 6 本を作り、値と観測位置を別々に 12 項目で照合した。
  参照値は Python で 1 行ずつ計算した。真偽値と整数を型で区別し、小数は符号付きゼロまで一致を求めた。
- Python の二重ループと初出順の辞書で、7 通りのキーの順序、欠損、重複を含む集計と結合の 154 項目を検査した。
  Python で作った CSV を縦持ち・横持ちに変換し、TSV を `csv.reader` で読み直した 26 レコードも検査した。
  浮動小数点数は `float.hex()` を比較し、符号付きゼロ、非正規化数、大きな値まで含めた。
- R の 44 項目は型付きの表と従来の表で各 22 項目。`lm` の交互作用と逐次検定、
  観測時間をオフセットにした Poisson 回帰と二項プロビット回帰、`airquality` の各列対の共分散・相関、観測数、推定可否を照合した。
- pandas と scikit-learn は 51 項目。列ごとの平均・中央値による補完、列順の入れ替え、
  3 分割交差検証での学習行だけを使った補完と回帰、予測値と誤差、各列対で使える行を選んだ相関を照合した。
- 別に、pandas から出力した CSV で従来の表の操作 7 項目、R がファイルに書いたデータで
  二項回帰、列と行を逆順にした表の予測、Poisson 回帰の 18 項目を照合した。
  後者は `delimited` と `delimited_frame` で同じ CSV を読み、各 9 項目を同じ参照値と比較した。
- 特徴変換は scikit-learn などの 28 項目。標準化と PCA の合成、逆変換、多項式基底、区間の境界を含む。

上のコマンドで `oracle 530`、`r 44`、`sk 51`、`features 28`、`CSV 25` の計 678 項目が一致した。
従来の表と既存の統計関数の比較を含む。許容誤差は各比較コードの指定に従う。

## CLI と Playground

Node.js 26.14.0、wasm-bindgen 0.2.130。Playground のビルドと同じスタックサイズに設定した。
[照合スクリプト](../../tools/stats/compare-wasm.mjs)は各プログラムで CLI の標準出力を取得し、Playground の
`run`、`rerun` の両方でエラーがなく、出力がそのまま一致することを求める。

```sh
python3 - "$out/typed" <<'PY'
import re
import sys
from pathlib import Path

dest = Path(sys.argv[1])
dest.mkdir(parents=True, exist_ok=True)
guide = Path("examples/stats/dataframe.md").read_text(encoding="utf-8")
snips = re.findall(r"```yulang\n(.*?)```", guide, re.DOTALL)
for i, snippet in enumerate(snips, 1):
    (dest / f"dataframe_guide_{i:02}.yu").write_text(snippet, encoding="utf-8")
print(len(snips), "guide scripts")
PY
(
    export CARGO_TARGET_DIR="$out/wasm-target" CARGO_INCREMENTAL=0
    cargo rustc --locked -p yu-playground --target wasm32-unknown-unknown --lib --release -- \
        -C link-arg=-z -C link-arg=stack-size=16777216
    wasm-bindgen --target web --out-dir "$out/pkg" \
        "$CARGO_TARGET_DIR/wasm32-unknown-unknown/release/yu_playground.wasm"
)
printf '%s\n' '{"type":"module"}' > "$out/pkg/package.json"
node tools/stats/compare-wasm.mjs "$bin" "$out/pkg" examples/stats/dataframe.yu \
    "$out/typed"/*.yu "$out/oracle"/*.yu "$out/r"/*.yu "$out/sk"/*.yu "$out/features"/*.yu \
    "$out/guide/stats_guide_067.yu" "$out/guide/stats_guide_068.yu" \
    "$out/methods/stats_methods_007_000.yu" "$out/guide/stats_public_api.yu" \
    "$out/guide/stats_named_api.yu"
```

店舗別の例 1 本、型付きの表のガイド 10 本、比較用プログラム 37 本、特徴変換のガイド 2 本、
関連メソッド 1 本、公開値の一括束縛 2 本の計 53 本で双方の実行が一致した。
生成ファイルの番号はこの検証時点のもの。ローカルファイルを読む検査は CLI で実行した。

## Lean の対象と前提

[列とマスクのモデル](../../lean/Yulang/StatisticsDataFrame.lean)は検査済みの添字を使う。
[公理監査](../../lean/Audit.lean)に 20 個の定理を登録した。

- 行の抽出と合成、キーの細分、群の所属、結合時の行の対応と並び、右側だけに現れたキーの取得を扱う。
- 位置ごとの写像と二項演算、行の並べ替えと二項演算の交換、条件による選択、欠損の補完順を扱う。
  定理が比較するのは観測値または欠損を表す `cell` である。関数は数学的な写像として与え、実行時の効果の順序は回帰検査で確認した。
- 縦持ちからのセルの復元、応答と説明変数のマスクの適用、学習行以外の値からの補完値の独立性、
  補完と行の並べ替え、書き出し時の欠損表現を扱う。
- `members` はキーの同値と番号の同値が一致すること、`read_exported` は観測値が符号化後に同じ値に復号されることを仮定する。
  実装におけるハッシュの正しさ、添字の範囲検査、十進変換、推定量の数値誤差、Rust と全ソースの対応までは対象に含めない。

```sh
(
    cd lean
    lake build --wfail &&
    lake env lean --trust=0 Audit.lean &&
    for ex in $(awk '$1=="lake" && $5=="--run" {print $6}' ../.github/workflows/lean.yml)
    do
        lake env lean --trust=0 --run "$ex" || exit 1
    done
)
```

抽象モデルの列の型は任意で、推定に使う関数も引数としている。
型付き DataFrame の各定理を単独でも `--trust=0` と警告のエラー化を付けて確認した。
依存する公理は `propext`、`Quot.sound`、`Classical.choice` の範囲内である。

## 計算量と測定の判断

- 表は列と観測マスクを保持する。読み込みは既存の `delimited` を経由するため、変換中には文字列の表と型付きの列が共存する。
  `format_frame` は文字列の表を丸ごと作らず、行単位で引用して、最後に出力用テキストを結合する。どちらも入力・出力全体をメモリに収める必要がある。
- 1 列の変換と 2 列の計算・選択は、利用者の関数を除けば行数に対して線形に処理する。1 列の変換は元のマスクを共有する。
  [配列のコピー数の検査](../../crates/yu-core/tests/script_stats/bioc_storage.rs)では 256 行すべてが右の列に切り替わる場合も、
  入力の作成、2 通りの選択、加算、結果の取り出しを合わせてコピーした要素数が 8,192 未満だった。
- 行数を n、キー数を k とする。整数・真偽値・文字列のキーは、各列を左から順に、それ以前のキーの番号とともに索引化する。
  各列の衝突を 4n 回までに抑え、超えたら安定ソートで初出順の番号を復元する。浮動小数点キーは最初に安定ソートで同値を番号付けする。
  要素比較を 1 回と数えると最大 O(k n log n) の比較を行う。長い文字列と多倍長整数の処理時間は値の長さにも依存する。
  群ごとの行番号は `frame_groups` に保持し、列を追加で集計するたびにキーを作り直す必要はない。
- 結合は両表のキーを一緒に番号付けし、右側の行番号を逆順に挿入する。通常の結合は一致数を調べてから左右の行番号の配列を確保する。
  多対多の結合では結果の行数が左右の行数の積に達し得る。`join_semi` と `join_anti` は存在だけを記録し、一致した組を列挙しない。
- 同じ表から複数のモデル用標本を作る場面で、読み込み時の一括変換を勧めるかを調べた。
  2,048 行、説明変数 2 列、応答 4 列で、各列の 31 行ごとに異なる位置に欠損を置く。
  従来の `model_frame` は 3 列を 4 回変換する。`delimited_frame` は 6 列を一度変換して `frame_sample` で使い回す。
  数値変換回数の差だけでは、CSV の読み込みや設計行列の構築を含めた差は分からない。

## 4 標本の計測

Linux（WSL2）、Core i7-12700 の論理 CPU 8、同じ `syntax` 有効の release 版で実行した。
この計測は初版の開発中、CSV 出力の追加後に実行した。後の系列演算や `chain_steps` は計測経路に含まない。
[実行側](../../tools/script-time/fields.rs)はコンパイルを済ませ、実行ごとにファイルを開く。
CSV 読み込み、変換、行選択、設計行列作成、検算する値の出力を含めた。推定、期待値との比較は時間に含めない。

```sh
python3 -B tools/script-time/dataframe.py "$CARGO_TARGET_DIR/release" --cpu 8
```

| 処理 | 予熱 (ms) | 1 回目 | 2 回目 | 3 回目 | 中央値 (ms) | 範囲 (ms) | 最大常駐量 (KiB) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 従来の表 | 967.94 | 991.42 | 1,077.16 | 724.44 | 991.42 | 724.44–1,077.16 | 36,824 |
| 型付きの表 | 593.35 | 757.14 | 1,243.84 | 805.53 | 805.53 | 757.14–1,243.84 | 40,392 |

計測器を 1 回起動し、方式ごとに 1 プロセスを保持した。予熱各 1 回と交互の 3 組で計 8 回の VM 実行。
ワーカーの起動から終了まで 8.37 秒、計測器のビルドを含む全体で 12.77 秒。最大常駐量にはスクリプトのコンパイルも含む。

4 標本はそれぞれ 1,849 行で、件数・応答の合計・説明変数の線形結合の合計を毎回 Python と照合した。
欠損を除いて数値変換が必要なセルは、入力と呼び出し回数から数えると従来の 23,780 個に対し型付きは 11,891 個。
経過時間の中央値は型付きの方が小さかったが、2 回目と 3 回目は従来の方が短かった。
共有環境でのこの 3 組から安定した速度差は判断できない。
列を繰り返し使う場合に変換を減らせる一方、必要な列が少ない横に広い表、単発の変換、結合や集計のみの性能は未測定。
