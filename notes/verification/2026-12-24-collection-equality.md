# リスト内の構築子とリスト・選択値の等値比較（2026-12-24）

[前回の欠損列の検査](2026-12-24-optional-columns.md)で
`Unsupported(IdentifierPattern)` になった分岐と
`Branch(Inconsistent)` になった比較を同じプログラムで確認した。
検査した実装は `f1c1711bed` に `1404049135` から `3587953c32` までを加えたもの。

```yulang
my read_value = std::text::str::to_int
my xs = ["","1","2"].map read_value
case xs:
    [nil,just a,just b] -> say: (a,b,xs == [nil,just 1,just 2])
    _ -> say false
```

出力は `(1, 2, true)`。`my xs = [nil,just 1,just 2]` から始めても
`[nil,just a,just b]` で `a` と `b` にそれぞれ `1` と `2` が入り、
`xs == xs` と `xs.eq [nil,just 1,just 2]` はどちらも `true` になった。

文字列変換の関数は [標準ライブラリ](../../lib/std/text/str.yu)の名前で参照した。
[§6.4](../../spec/06-roles.md) の解決規則は従来どおりである。
独立した定義 `my read_value s = s.to_int` は受け手の型が未定のためフィールドの参照になり、
`read_value {to_int:123}` は `123` を返す。文字列のメソッドを呼ぶ書き方なら
`my read_value (s:str) = s.to_int` が使える。

## 分岐と比較の境界

- [リストパターンの検査](../../crates/yu-core/tests/script_nested_columns/constructors.rs)では、
  先頭と末尾からの位置、長さ、構築子の引数を照合する。`opt::just` などの修飾名、
  `as`、`..`、選択肢、ガードを含めた。長さの条件を満たさない分岐、別の位置の検査、
  ガード付きの分岐を使って残りの可能性を消すと、網羅性の検査を誤る。
  `[]`、`[nil]`、`[just []]`、`[just [17]]` はそれぞれ区別できる。
- [§6.2](../../spec/06-roles.md) の決定に従い、`Eq T` があれば `Eq (list T)` と
  `Eq (opt T)` を供給する。`==` と `.eq` は要素の同じ辞書を使う。
  [列の比較](../../crates/yu-core/src/effect/nominal/syntax/script/lists/equality.rs)では
  各段の行長を先に調べる。`[[1],[2,3]]` と `[[1,2],[3]]` や、
  `[nil,just 1]` と `[just 1,nil]` は値の列が一致しても等しくない。
  `NaN` を含む列は自分自身との比較でも `false` になる。
- [既存テストの変更](../../crates/yu-core/tests/script_rows/equality_impl.rs)では
  `list str` に標準の比較があることを反映した。従来の `impl Eq (list str)` は
  標準の候補と重なるため `Ambiguous("Eq")` になる。後から定義した実装を参照する検査には
  `key` だけを使う `impl Eq item` と `list item` を使い、辞書の欠落を検査する例には
  `Eq` のない要素型 `raw` を使った。
- [型を決める情報の検査](../../crates/yu-core/tests/script_rows/list_equality.rs)では、
  `nil == nil`、`[] == []`、`[nil].eq [nil]` は要素の辞書が決まらず `Ambiguous("Eq")` になる。
  `my x:opt int = nil` なら `x == nil` は `true` になる。
  `my xs:list (opt (list int)) = [nil]+[nil]` のように型を明示すれば、
  実際の要素を一つも持たない内側の列でも形を補える。
- [§4.7](../../spec/04-types.md) の値制限により、`my x = []` は使用ごとに具体化できる。
  `[nil]`、`[nil]+[nil]`、`[]+[]` の要素型は使用間で共有する。
  同じ `x = [nil]` を `[just [1]]` と `[just 2]` の両方と比較する例は、
  別名を経ても `Branch(Inconsistent)` で拒否する。比較を要求しない連結の検査も残した。

## Lean で検査した範囲

[CollectionEquality](../../lean/Yulang/CollectionEquality.lean) は要素の比較を
`α → α → Bool` として受け取り、反射性などを仮定しない。`optional_iff` と `list_iff` は
選択値と並びが等しい条件を表す。`packed_iff` と `ragged_iff` は
要素ごとの比較と、各行の長さと詰めた値の列を別々に比較する方法の同値性を示す。
[ListCases.projected_coverage](../../lean/Yulang/ListCases.lean) は、
長さの条件を満たし同じ位置を検査する空でない分岐集合が、
その位置の値をすべて覆うときに使う補題である。
[公理監査](../../lean/Audit.lean)で追加した 5 補題の依存は
`propext`、`Classical.choice`、`Quot.sound` の範囲に収まった。
Rust の推論・分岐の生成・仮想機械の全体と Lean の対応は未証明である。

## 検査手順

Linux x86-64、rustc 1.100.1 を使用した。以下のコマンドはリポジトリのルートから実行する。
手元の Cargo の依存は取得済みで、作業用の `CARGO_TARGET_DIR` を別に用意した。

```bash
export CARGO_BUILD_JOBS=1 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
export YULANG_CACHE=off OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 LEAN_NUM_THREADS=2
out=${CARGO_TARGET_DIR:-target}
cargo build --locked --offline -p yu-core --features syntax,pdf --bin yulang
cli="$out/debug/yulang"
args=(--locked --offline -p yu-core --features syntax,pdf)
cargo test "${args[@]}" --no-fail-fast \
    --test script_rows --test script_nested_columns --test cps_runtime --test cli_cps -- \
    list_equality:: equality_impl:: constructors:: members:: patterns:: cache:: --test-threads=2
suites=(
    attached_impl case_functions case_instances case_runtime
    cli_cps cps_runtime editor_members enum_syntax
    field_syntax fold list_builder list_program
    role_demand script_aliases script_ambient script_apply
    script_arrays script_bind script_blocks script_casts
    script_choice script_errors script_escape script_families
    script_file_chunks script_float_rows script_handler_state script_handlers
    script_imports script_incremental script_layout script_lazy
    script_list_ports script_list_view script_lists script_methods
    script_modules script_nested_columns script_operation_callbacks script_packets
    script_partial_annotations script_patterns script_poly script_ranked_fields
    script_reexports script_reference_annotations script_rows script_shape_diagnostics
    script_stored_arrows script_tail script_text script_weak
    union_methods union_roles
)
tests=()
for suite in "${suites[@]}"
do
    tests+=(--test "$suite")
done
cargo test "${args[@]}" --no-fail-fast "${tests[@]}" -- --test-threads=2
cargo test "${args[@]}" --test script_stats -- \
    missing_columns_stay_aligned complete_pairs_preserve_array_snapshots \
    csv_keeps_quoted streaming_groups_use_first_appearance \
    table_and_mask_shape_errors missing_labels_are_not_levels \
    stable_order_and_interpolation --test-threads=1
cargo test "${args[@]}" --lib -- \
    recursive::branch::vm::lists:: script::centers:: script::lists:: \
    script::patterns:: script::rows::graph:: script::rows::stored:: \
    script::cps::program::image:: script::fold:: --test-threads=2
cargo fmt --check
CARGO_NET_OFFLINE=true cargo xtask check-graph
cargo check --workspace --locked --offline
cargo clippy "${args[@]}" --lib --no-deps --message-format short
(
    cd lean
    lake build --wfail
    lake env lean --trust=0 Audit.lean
    for ex in $(awk '$1=="lake" && $5=="--run" {print $6}' ../.github/workflows/lean.yml)
    do
        lake env lean --trust=0 --run "$ex"
    done
)
```

- 最初の 125 件は 54 組の統合テストにも含まれる。54 組では 2,125 件が成功し、
  計測用の `script_incremental` の `paired_edits` 1 件は既定の無効指定に従った。
  このほか `script_stats` の 7 件、ライブラリ単体テストの 103 件が成功した。
  ワークスペースの全テストと速度の測定は行っていない。
- 書式、依存グラフ、ワークスペースの型検査は成功。Clippy は 75 件の警告を出した。
  変更ファイルにあるものは 4 件で、今回追加・修正した行を指す警告はなかった。
- Lean は 2,707 ジョブのビルド、公理監査、[CI](../../.github/workflows/lean.yml) の
  24 本の実行例がすべて成功した。

## CLI と Playground の照合

[比較用スクリプト](2026-12-24-collection-equality.py)の `--emit` には新しいディレクトリを指定する。
CLI の通常実行と `--print-roots` で検査する。比較する二つの値はどちらの順でも使う。
出力の期待値には手で分類した値の組を使い、`NaN` を含む行はどの相手とも等しくないとした。
標準ライブラリの例は [compare-wasm.mjs](../../tools/stats/compare-wasm.mjs) の
既定の選択に合わせて、ローカルファイルを必要とする 3 本を除いた。
手元では wasm-bindgen 0.2.130、Node.js 26.14.0 を使用した。

```bash
python3 -B notes/verification/2026-12-24-collection-equality.py "$cli" --emit "$out/comparisons"
cargo rustc --locked --offline -p yu-playground --target wasm32-unknown-unknown --lib --release -- \
    -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target web --out-dir "$out/pkg" \
    "$out/wasm32-unknown-unknown/release/yu_playground.wasm"
node tools/stats/compare-wasm.mjs "$cli" "$out/pkg" "$out/comparisons/"*.yu
node tools/stats/compare-wasm.mjs "$cli" "$out/pkg"
```

- `list (opt (list int))`、`list (opt str)`、`opt (list bool)`、
  `opt (opt str)`、`list (opt float)`、利用者の `Eq` を持つ `list (opt leaf)` の 6 種類で、
  `==` と `.eq` をそれぞれ 346 組照合した。さらに `fold []`、`fold nil` を使う
  4 本で欠損、空の行、比較の左右で結果が変わる実装を検査した。
  要素型の共有を試す 96 例は 48 例が成功し、48 例が想定した型エラーになった。
- `--emit` の出力は上の 12 本の比較と 4 本の `fold` の例である。統計の例 55 本は
  手元では 5 本ずつに分けた。これらと手元の派生例 180 本の計 251 本で、
  Playground の `run`、`rerun` の両方の標準出力が CLI と一致した。
- 別途、`f63b78db36` から `f1c1711bed` までの変更を取り込む前後で、
  同じ 479 例を CLI と `--print-roots` で確認した。成功した 314 例と診断の出た
  165 例について、両版で終了コード、標準出力、標準エラー出力が一致した。
  手元の派生例とこの 479 例は追加調査用で、上のコマンドで生成される件数には含めない。

## 変更前と同じ診断になった例

別の作業ツリーで `f1c1711bed` の CLI を同じ設定でビルドし、対象の実装と比較した。
上の分岐と `xs == xs` はそれぞれ別に実行して、変更前の二つの診断も再現した。
次の二例はどちらの版も `InconsistentTypes` になった。

```yulang
enum e derives Eq:
    empty
    some int
say: [e::empty,e::some 1].fold 0: \acc x -> acc+1
```

この例は `.fold` で止まる。同じ型で `my a = [e::empty,e::some 1]` とすると、
今回の実装で `a == a` は `true` になる。独自の列挙型の格納と走査の一般化は扱っていない。

```yulang
struct leaf {key:int}
impl Eq leaf:
    our x.eq y = x.key < y.key
my a = leaf {key:1}
my b = leaf {key:2}
say: a == b
```

この例は `impl` の本体の `x.key < y.key` で止まる。要素それ自体の比較でも再現した。
上の比較用スクリプトの `fold-ordered.yu` は `x.key == 1 and y.key == 2` を使い、
共有した値との比較が省かれず、左右の引数が入れ替わらないことを検査する。
