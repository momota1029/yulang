# 統計と組版の見出し検査（2026-12-30）

[設計と前提](../../design/2026-12-22-inference-cost.md)。
`3352459dd0` に対する変更。判定対象は同一スレッドで利用側の式を書き換えるときの
コンパイルである。標準ライブラリの構文木は従来どおり両側で共有する。

## 検査を省く単位

`linked_headers` で最初に集めた同梱関数の見出しと呼び出し位置の判定を、
宣言順を保って一組で扱う。再帰する成分の一部だけを取り出すことはない。
参照キーの一部を取り除く必要があれば再利用を見送る。未解決の宣言については
初期化をまたいで待つ相手を現在の定義に結び直す。利用側の値は初期化からやり直す。

一致判定には読み込んだ標準ファイルの順、入口の宣言、関数の位置、判定表にある
呼び出し辺の検査がある。成功時に同梱側の判定表をコピーするため、時間も保持量も
定数にはならない。別プロセスの起動時や、外部ファイルと組み合わせた入力では
この省略は行わない。配布時に同梱コードを検査する経路は別にある。

## 変更した入力の比較

Linux x86_64、WSL2、Intel Core i7-12700、rustc 1.100.1。
未最適化のテストビルドを使用する。比較する二経路は同じバイナリに含まれる。
`DISABLED` はテスト専用で、今回の射影と復元だけを止める。
一組ごとに実行順を反転し、両側で同じ変更後の入力を検査する。
最初の一組をウォームアップとし、続く三組を集計する。

- `queue` は [待ち行列の例](../../../examples/stats/queue_lengths.yu) の
  最初の到着人数を 2, 3, 4, 5 と変え、標準の `compile_script` を呼ぶ。
- `ams` は [試験用の原稿](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/checkpoint/bundled/tests.rs)
  の冒頭の `say` と本文の版番号をともに 91, 92, 93, 94 と変える。
  各回に新しい `ManuscriptSession` を用い、本文の差し替えだけで済んだ場合は失敗とする。

計測は構文解析、リンク、推論、実行用コードの準備を含む。プログラムの実行、
ページ生成、フォント読み込みは含まない。初回の記録費用と別プロセスでの
コンパイル時間はこの比較から見積もれない。

```sh
export CARGO_PROFILE_TEST_DEBUG=0 CARGO_PROFILE_DEV_DEBUG=0 YUAMI_CACHE=off
cargo test --locked -p yu-core --features syntax,pdf --lib -- rows::checkpoint::bundled::tests::measure_changed_clients --ignored --test-threads=1 --nocapture
```

[全サンプル](paired.tsv) の組番号 0 がウォームアップで、時間の単位はマイクロ秒。
下表の時間は秒。中央値と最小値から最大値までの範囲を示す。
計測用テストの起動は 1 回、テスト本体は 88.22 秒、コマンド全体は約 89 秒。

| 入力 | 省略なし | 省略あり | 中央値の短縮率 | 再利用した関数（うち再帰） |
| --- | ---: | ---: | ---: | ---: |
| 待ち行列 | 3.31（3.26–3.33） | 1.45（1.41–1.62） | 56% | 378（13） |
| AMS 原稿 | 8.52（8.36–11.15） | 6.68（6.41–7.03） | 22% | 324（4） |

両入力とも、同じ組の中で 3 回すべて短くなったため、この経路を残す。
他の作業も動くホストであり、特に原稿の 3 組目は省略なしの時間が長かった。
最適化ビルドやほかの原稿での短縮率は未測定。

## 配布物の構造型

`.yuf` は外部由来の宣言を利用側で検査した後に作るローカルの記録である。
形式を YUFN04 に更新した。積と列の型変数、型区間、配置、型注釈の根拠を
復元できるため、従来は記録対象外の例に使っていた `(x,x)` について、
呼び出しを経た復元とクライアントを変えた実行を確認する。未対応の宣言から
呼び出し元への波及は除算で、保存できる宣言のない例は局所束縛を挟んだ同じ組で
検査する。言語の出力やエラーの期待値は変えていない。

`{z:x,y:1}` のラベルと `:` による呼び出しは同じ種類の構文ノードになる。
項目を持つレコードの直下だけを区別した。添字や項目の選択など、呼び出し位置の
判定に追加の情報を要する場合は、型だけ復元できても通常検査を行う。

## 検証

```sh
cargo test --locked -p yu-core --features syntax,pdf --lib -- rows::checkpoint:: rows::portable:: rows::imported:: cache::functions:: rows::retry:: text::interfaces::tests:: representations::portable:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test cli_realms --test script_order -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_stats --test cli_pdf --test cli_cps -- windows::fixed_length_scans weights::discrete_median bioc_dmm::empty_observation bioc_pca_graphics::a_panel stationarity::adf_compares bioc_minibatch::classify a_tex_destination_selects_structured_export_without_pdf_fonts cache::local_print_edits_check_the_whole_plan_and_preserve_the_new_sites cache::printing_new_headings_and_display_math_reuses_only_literal_inputs --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo check --locked -p yu-core --lib --target wasm32-unknown-unknown --features syntax
bash -n scripts/release-smoke.sh
for sample in yumark_statistics/sunlight yumark_article/en; do
  YUAMI_CACHE=off "$CARGO_TARGET_DIR/debug/yuami" check "$PWD/examples/$sample/main.yu"
done
```

Lean の対象検査は `lean/` で行った。

```sh
lake build --wfail Yulang.ModuleInterfaceCache
{ echo 'import Yulang.ModuleInterfaceCache'; grep '^#print axioms Yulang.ModuleInterfaceCache\.' Audit.lean; } | lake env lean --trust=0 --stdin
```

新たな `CheckedPrefix.Bundled.step` と `run_exact` の公理は
`propext` と `Quot.sound`。文脈の一致、射影、再開の正しさを仮定する。
Rust と Lean の対応、保存形式の正しさ、Lean 全体の公理監査は含まない。

対象の単体試験 45 件、配布の CLI 66 件、初期化順など 29 件、
組版の CLI 3 件、統計の抜粋 6 件が通った。統計の残り 653 件は実行していない。
同じ単体試験バイナリを直接起動し、以下のフィルターでエディタ試験 6 件も通った。

```sh
cargo test --locked -p yu-core --features syntax,pdf --lib -- check_computed_slots_again edited_functions_reuse_only saving_after_a_body_edit the_same_rule_applies_to_bundled qualified_programs_follow an_edited_initializer_does_not_change --test-threads=1
```

整形・依存グラフ・ワークスペース・Wasm の検査に成功。組版側に既存の
`Priced` と `letter` の未使用警告が残る。配布時の検査は開発用
バイナリで両方の `main.yu` を確認した。配布アーカイブの作成と各 OS の
リリース処理全体は実行していない。
