# 差分編集で開く文の削減と依存グラフの引き継ぎ（2026-12-27）

1,024 関数の文書への独立な単項関数の挿入は、先頭で中央値 0.429 ms から **0.368 ms** に短縮した。
中央と先頭の 2 回の合計は 0.997 ms から 0.870 ms（12.7% 減）で、12 組中 11 組で短くなった。
各回の公開型の取得まで含めると合計は 1.023 ms から 0.937 ms（8.4% 減）。
初回に文書を開く時間に明確な差は見られなかった。

## 文の位置と再利用条件

[前回の計測](../2026-12-27-header-positions/README.md#命令数の内訳)を受けて、
[平坦な文書での局所解析](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/local.rs)が
新しい名前の挿入を確認した場合を調べた。以前は宣言の本体を開かなくても、
現在の位置と親を持つ Rowan のノードをすべての文について作り、リンク用にも一覧を複製していた。

- [文の位置表](../../../crates/yu-core/src/effect/nominal/syntax/modules/statements.rs)を
  再帰関数のライブラリ、名前解決、見出しの照合、式の処理で共有する。
  この経路の文書は文と LF が交互に現れ、末尾の LF は省略できる。
  文番号 `i` と子番号 `2*i` の対応を使い、現在の構文木で各文のバイト範囲を求める。
  範囲からの検索は初回だけで、その文のノードを同じコンパイル中に再利用する。
  文書全体を必要とする処理に戻った場合は、先頭から一度たどって連続した一覧を用意する。
- [ライブラリの拡張](../../../crates/yu-core/src/effect/nominal/syntax/branch/recursion/objects/extend.rs)は
  既存の見出しと右辺を位置のない構文木で照合する。読み出す本体の位置は現在の文書で決まる。
  [見出し処理](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/deferred.rs)では
  保存した宣言・推論の入力と現在の文の同一性、依存先の順序と型の同一性を引き続き検査する。
  公開名は保存した見出しから文書順に取り出し、名前からの参照は現在の位置と内部キーで解決する。
- 全件の照合が成立し、挿入した関数も独立している場合、通常の推論器で追加分を解き、
  **コンパイル全体の成功後**に既存の依存グラフと処理順を引き継ぐ。
  共有中の配列は `Rc::make_mut` で複製する。成分ごとの表は既存のキーを保ち、
  挿入点から先の内容を一つずつ送る。追加分の結果を保存できない場合はその位置を空ける。
  前方参照を含め、依存先の番号も更新する。末尾への追加では既存の番号は変わらない。
  処理順には[従来の深さ優先探索の規則](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/order.rs)を使う。
- 循環や追加分からの依存があれば通常の推論経路を使う。失敗時は名前表の挿入を取り消す。
  [宣言の可視性](../../../spec/02-declarations.md)と[公開型の表示](../../../spec/07-display.md)は変更していない。
  [設計文書](../../design/2026-12-22-library-checkpoints.md)は Draft。
  [差分計算の核](../../../lean/Yulang/Incremental.lean)の `exact` と `Code.image_exact` は
  解決済みの入力を扱う。今回の位置と入力の対応は Rust のテストで検査した。

位置表には文の数に比例する領域が必要で、作成時に各文の長さを読む。
位置付きノードを個別に開くときは Rowan の範囲検索が入る。
構文、依存先、公開名の照合や移動には依然として文書やグラフの大きさに比例する処理が残る。

## 測定方法

基点 `0f37e2a792` と、`fa1c5307ed`、`b0c9124749` を加えた版を比較した。
WSL2 Linux x86_64、Core i7-12700、rustc 1.100.1、glibc 2.43、Valgrind 3.26.0。
`CARGO_BUILD_JOBS=2`、`YULANG_CACHE=off` で `yu-core` の `syntax` を有効にした。

[通常の測定](../2026-12-27-flat-name-index/open.rs)では `leaf` と、それを呼ぶ 1,023 関数、
`say (f1022 0)` を含む文書を `inspect_script` で開く。次に `inspect_edit` で
`f512` の前に `our extra y = false`、続いて先頭に `our another y = true` を挿入する。
各回の推論は新規 1 件、再利用 1,024 件、次は 1,025 件。最後に文書内容と出力も検査する。
[公開型を取得する測定](../2026-12-27-shared-object-keys/consume.rs)は各編集の直後に
`Script::schemes()` を呼び、全件をスライスとして取り出す費用も含む。
どちらも中央の編集は表示用の型一覧を保持した状態で計時を終え、先頭の編集はその破棄を含む。
中央と先頭で条件が異なるため、それぞれ同じ区間の変更前後を比較する。

CPU 8 に固定し、変更前後を交互に実行した。先に実行する版を入れ替えて 2 系列、
各系列で予熱 1 回と本測定 3 回。最初の 6 組では通常の中央の編集に 4.5% の差しかなく、
先頭の編集で変更前の 1 回が 1.393 ms だった。そこで同じ 2 系列をもう一度測定した。
外れ値も含めて 12 組を集計した。各組の短縮率の中央値は通常の中央で 11.2%、先頭で 18.4% だった。
各測定開始前には `/proc/stat` で CPU 8 と 9 の各使用率が 15% 以下、全体が 5.2 コア相当未満の状態が
4 秒続くのを確認した。測定中のシステム負荷は一定ではなく、通常の 2 回の合計は最初の 6 組で
1.083 → 0.951 ms、残る 6 組で 0.961 → 0.838 ms だった。
表は中央値（最小–最大）と、同じ組で減少した回数を示す。
合計は各回で加算してから中央値を求めた。増減率は丸める前の値で計算した。
Callgrind の命令数とメモリ確保は経過時間から分離し、各版・各条件で予熱 1 回と本測定 3 回を行った。

## 通常の測定

経過時間（ms）

| 区間 | 変更前 | 変更後 | 増減 | 減少した組 |
| --- | ---: | ---: | ---: | ---: |
| 初回 | 11.334（10.894–12.751） | 11.363（10.811–14.154） | +0.3% | 7/12 |
| 中央の編集 | 0.588（0.488–0.693） | 0.489（0.446–0.685） | -16.8% | 10/12 |
| 先頭の編集 | 0.429（0.402–1.393） | 0.368（0.324–0.405） | -14.2% | 12/12 |
| 編集 2 回の合計 | 0.997（0.910–2.086） | 0.870（0.771–1.063） | -12.7% | 11/12 |
| 初回からの合計 | 12.323（11.867–14.398） | 12.201（11.696–15.216） | -1.0% | 8/12 |

命令数（百万命令）

| 区間 | 変更前 | 変更後 | 増減 | 減少した組 |
| --- | ---: | ---: | ---: | ---: |
| 初回 | 131.073（130.945–131.125） | 130.945（130.879–130.998） | -0.1% | 3/3 |
| 中央の編集 | 3.426（3.426–3.428） | 2.630（2.630–2.630） | -23.2% | 3/3 |
| 先頭の編集 | 3.832（3.830–3.834） | 2.981（2.980–2.983） | -22.2% | 3/3 |
| 編集 2 回の合計 | 7.258（7.258–7.259） | 5.610（5.610–5.613） | -22.7% | 3/3 |
| 初回からの合計 | 138.331（138.204–138.383） | 136.558（136.489–136.609） | -1.3% | 3/3 |

## 公開型の取得を含む測定

経過時間（ms）

| 区間 | 変更前 | 変更後 | 増減 | 減少した組 |
| --- | ---: | ---: | ---: | ---: |
| 初回 | 11.770（9.886–13.292） | 11.639（9.981–13.785） | -1.1% | 6/12 |
| 中央の編集 | 0.586（0.496–0.817） | 0.539（0.401–0.717） | -8.0% | 10/12 |
| 先頭の編集 | 0.436（0.394–0.652） | 0.403（0.326–0.463） | -7.4% | 10/12 |
| 編集 2 回の合計 | 1.023（0.890–1.469） | 0.937（0.727–1.180） | -8.4% | 10/12 |
| 初回からの合計 | 12.799（10.841–14.658） | 12.650（10.930–14.902） | -1.2% | 7/12 |

命令数（百万命令）

| 区間 | 変更前 | 変更後 | 増減 | 減少した組 |
| --- | ---: | ---: | ---: | ---: |
| 初回 | 131.076（130.970–131.086） | 130.978（130.879–130.993） | -0.1% | 3/3 |
| 中央の編集 | 3.723（3.723–3.725） | 2.919（2.919–2.919） | -21.6% | 3/3 |
| 先頭の編集 | 4.127（4.126–4.127） | 3.276（3.275–3.276） | -20.6% | 3/3 |
| 編集 2 回の合計 | 7.850（7.850–7.851） | 6.194（6.193–6.195） | -21.1% | 3/3 |
| 初回からの合計 | 138.926（138.820–138.937） | 137.173（137.072–137.188） | -1.3% | 3/3 |

## メモリ確保

| 条件 | 区間 | 確保・再確保の回数 | 増減 | 要求バイト数 | 増減 | 解放回数 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 通常 | 初回 | 189,931 → 189,931 | 0.00% | 13,864,882 → 13,873,074 | +0.06% | 146,763 → 146,763 |
| 通常 | 中央 | 3,795 → 2,769 | -27.04% | 749,303 → 698,183 | -6.82% | 1,662 → 634 |
| 通常 | 先頭 | 3,703 → 2,674 | -27.79% | 646,960 → 497,424 | -23.11% | 3,637 → 2,608 |
| 型取得込み | 初回 | 189,931 → 189,931 | 0.00% | 13,864,882 → 13,873,074 | +0.06% | 146,763 → 146,763 |
| 型取得込み | 中央 | 4,821 → 3,795 | -21.28% | 786,117 → 734,997 | -6.50% | 1,665 → 637 |
| 型取得込み | 先頭 | 4,730 → 3,701 | -21.75% | 683,813 → 534,277 | -21.87% | 3,640 → 2,611 |

回数は `malloc`、`calloc`、`realloc` の合計。要求バイト数はこれらの要求量の合計で、
ピーク使用量とは異なる。各版・各条件で 3 回とも同じ値になった。

## 残る費用

通常の条件の本測定 1 回目を `callgrind_annotate --inclusive=yes --threshold=100 --auto=no` で調べた。
各行は呼び出し先を含む命令数で、区間全体と重複する。

| 処理 | 中央の変更前 | 中央の変更後 | 先頭の変更前 | 先頭の変更後 |
| --- | ---: | ---: | ---: | ---: |
| 区間全体 | 3,425,778 | 2,629,664 | 3,833,524 | 2,979,859 |
| Rowan のカーソル生成 `NodeData::new` | 274,782 | 21,548 | 273,477 | 19,609 |
| Rowan のカーソル解放 `cursor::free` | 245,406 | 45,668 | 238,625 | 38,745 |
| 文の位置表 `Flat::new` | — | 21,949 | — | 21,981 |
| 見出し処理と推論 `linked_headers` | 503,084 | 292,654 | 519,888 | 295,559 |
| 公開型の出力 `exports::finish` | 418,599 | 440,211 | 421,598 | 443,046 |

グラフの更新は見出し処理から成功時の確定処理に移ったため、見出し処理の差がすべて削減量になるわけではない。
公開型の出力は変更後の中央で約 17%、先頭で約 15% を占め、命令数は両方で約 5% 増えた。
通常の測定でも表示用に全公開名と型の文字列を返す。公開型の取得が必要な場合には別途スライス用の文字列も作る。
初回の要求量は両条件で 8,192 バイト増えた。

## 検査

- [回帰テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/edges.rs)では、
  1,024 関数の末尾に LF がある文書に公開関数と非公開関数を順に挿入した。
  位置表から開いた文は各回 4 件（追加した関数、`say`、`f1022`、`leaf`）。
  この件数は位置表での取得だけを数え、パーサーや診断が扱う他のノードを含まない。
  表示用の型、公開名と型、生成コード、実行結果、依存先と成分順を一括コンパイルと比較した。
  再利用対象に他の読み手がいる場合と、追加した行を保存できない場合も検査した。
- [宣言順の全置換](permutations.rs)では、前方・後方・重複参照と非公開関数を含む
  5 関数を 120 通りに並べ、出力式を含む 8 文の境界 9 か所を調べた。
  各位置で、失敗する挿入の診断と旧版の保持、成功する挿入、整数の置換の順に検査した。
  挿入時に延べ 5,400 件の推論結果を再利用した。編集セッションを破棄した後、
  計 2,160 件の表示用の型、公開名と型、実行結果を一括コンパイルと照合した。
- [桁の境界](../2026-12-27-header-positions/boundary.rs)を含む前回の 12 本に上記の全置換を加え、
  デバッグ版とリリース版で実行した。前回の[検査](../2026-12-27-header-positions/README.md#検査)と
  同数の照合が通った。うち作業用の 4 本はリポジトリに含まれない。
- 対象テストは 435 件成功、失敗 0 件、無視 14 件。書式、依存関係、ワークスペースの検査が通った。
  全テストと Lean の検査は実行していない。既存の `tex_symbols.rs` の `letter` に未使用の警告が残る。

## 再現

[前回と同じ測定手順](../2026-12-27-header-positions/README.md#再現)で、上記の 2 版を
別の作業ディレクトリとビルド先で `cargo build --locked --release -p yu-core --features syntax --lib` によりビルドした。
[通常の試料](open.txt)、[型取得込みの試料](consume.txt)、[メモリ確保の試料](allocations.txt)の各列も前回と同じ。
計時は各条件で `python3 "$out/open.py" "$p" time` を 2 回実行し、2 回目の系列を 3、4 とした。
経過時間用 8、Callgrind 用 4、確保量用 4 の計 16 プロセスで、計測コマンドの経過時間の合計は 21.076 秒。
実装差と計測のばらつきを分け、公開型の取得に費用が移っていないか確かめるため、事前に許可された拡張枠を使った。
`permutations.rs` は前回の `boundary.rs` と同じフラグでビルドする。
対象テストとワークスペースの検査は次のコマンドを使った。

```bash
set -eu
export CARGO_BUILD_JOBS=2 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 YULANG_CACHE=off
timeout 1400 cargo test --locked -p yu-core --features syntax --lib -- \
    'rows::incremental::' 'syntax::modules::' 'rows::frontier::' \
    'rows::retry::' 'branch::recursion::objects::' 'bindings::parameter_shape::' \
    'repl::tests::' 'recursive::graph::tests::' 'script::editor::session::' \
    'syntax::surface::' 'rows::stored::dictionaries::replay::' 'rows::graph::certificate::context::image::' 'rows::graph::certificate::multiplicity::guards::' 'rows::graph::certificate::state::' --test-threads=1
timeout 1200 cargo test --locked -p yu-core --features syntax --test script_incremental --test cli_repl --test scalar_syntax --test recursive_case --test script_reexports --test script_aliases -- --test-threads=1
timeout 1200 cargo test --locked -p yu-core --features syntax --test script_rows -- \
    'callback_parents::' 'annotations::' 'lexical::' \
    'stored_arrows::' 'stored::' 'exports::' \
    'ordered::' 'modules::' 'symbols::' 'higher_kind' --test-threads=1
timeout 1000 cargo test --locked -p yu-core --features syntax --test script_modules -- \
    'lexical_parents_and_qualified_exports_are_distinct' 'linked_curried_scalar_results_are_checked_after_shadowing' 'private_product_bindings' \
    'a_module_function_reads_both_fields' 'flat_scalar_range_alias' 'qualified' \
    'reexport' 'band::' 'constructor' 'implicit' --test-threads=1
timeout 1200 cargo test --locked -p yu-core --features syntax --test script_order --test script_poly -- --test-threads=1
timeout 1000 cargo test --locked -p yu-core --features syntax --test script_weak --test script_stored_arrows --test script_imports -- --test-threads=1
timeout 900 cargo test --locked -p yu-core --features syntax --test yumark_chapters -- \
    'typeset_can_define_renderers' 'missing_yumark_body_in_a_chapter' 'chapter_routes_are_equivalent' \
    'missing_send_and_cycles' 'render_sites_and_formula_literals' 'each_revision_relinks_paths' 'article_accepts_new_paragraphs' --test-threads=1
cargo fmt --check
cargo xtask check-graph
timeout 1200 cargo check --workspace --locked
```
