# 配布用 CLI での同梱関数の型検査（2026-12-30）

[設計](../../design/2026-12-22-inference-cost.md)。
[前回](../2026-12-30-bundled-prefix/README.md)の同一スレッドでの再利用と区別し、
今回の比較では一つの入力につきプロセスを一つ起動する。

## 何を省くか

標準モジュールを普通に検査するコンパイラで、初期化前に解けた関数の型、
保留した依存と呼び出しの判定を生成する。再帰する関数を含む。
型情報は宣言の並び、構文上の位置、既に読み込んだ標準関数に依存する。
読み込み時には一致する一組の記録だけを復号し、構文位置と参照先を引き直す。
入力の解析、リンク、未確定の宣言の再検査、利用側の検査と実行準備は残る。
初期化の結果、原稿の本文、実行結果は記録に入らない。

現在の対象は生成器に挙げた標準モジュールの組み合わせ。
選択した公開名や利用側の関数本体が異なっても、解決先と検査条件が一致すれば使える。
独自の型・変換、子ファイルや章を伴うなど独立性を確認できない入力は通常の検査を通す。
特に配布の動作確認用の二つの原稿には子ファイルがある。両方の検査成功は、
その原稿で見出しの再利用が起きたことを意味しない。

## 再現手順

Linux x86_64、Intel Core i7-12700、rustc 1.100.1。比較用の二つの実行ファイルは同一ソース、同一の release 設定、
同一の機能構成で作る。最初のビルドでは記録を埋め込まない。
同梱側を検査した生成器を手元で実行するため、ネイティブのビルド環境が要る。

```sh
unset YUAMI_STANDARD_HEADERS
export CARGO_TARGET_DIR="$(mktemp -d)"
cargo build --release --locked -p yu-core --features syntax,pdf --bin yuami --example standard_headers
cp "$CARGO_TARGET_DIR/release/yuami" "$CARGO_TARGET_DIR/before"
bash scripts/release/build-checked.sh
python3 notes/verification/2026-12-30-embedded-headers/compare.py \
  "$CARGO_TARGET_DIR/before" "$CARGO_TARGET_DIR/release/yuami"
```

[統計と組版を併用する原稿](report.yu) で、標準側の関数 692 件のうち
432 件が初期化前に解ける。判定対象は CLI の起動から `check` 終了まで。
ファイルシステムを暖めるための一組に続き、実行順を交互に変えて三組を計測する。
実行キャッシュを無効にし、毎回正常終了と標準出力・標準エラー出力が空であることを照合する。
ページ生成、フォントの読み込み、PDF への出力は計測に含めない。

### 初回起動時の測定結果

`59560015d0` に今回の変更を加えた Linux x86_64 の release ビルドで測定した。
入力は 204 バイトの単一ファイル。ウォームアップを含め、[8 回の起動](paired.tsv)
にかかった時間の合計は 2.183 秒。先頭の一組を除いた各 3 回の結果を示す。

| 標準モジュールの検査 | 中央値 (ms) | 最小 (ms) | 最大 (ms) |
| --- | ---: | ---: | ---: |
| 初回に全件検査 | 293.751 | 287.543 | 322.423 |
| 埋め込み済みの情報を利用 | 243.786 | 241.646 | 244.498 |

この原稿では三組とも短縮し、中央値の差は 49.965 ms（17.0%）だった。
記録の探索では最大 28 件のキーを順に比較し、一致した記録だけを復号する。
照合と復元の費用を含めても、解決済みの関数を再検査する費用を下回った。
統計と組版を単独で使う場合の時間、ファイルシステムも冷えた状態や
子ファイルのある原稿での時間は、この比較からは分からない。

型情報の本体は 8,663,952 バイト。埋め込み前後で実行ファイルは
57,343,968 バイトから 66,508,520 バイトに増えた（差は約 8.74 MiB）。
二段目のビルドとファイルサイズの増加が配布側の負担になる。
本体が埋め込み後のファイルだけに含まれることをバイト列で確認した。
異なる生成時のハッシュ表の列挙順まで同一にする保証はない。

## 再利用の確認

出力が一致しても、記録を使わずに全件を検査した可能性がある。
そこで `prechecked_distribution_reads_real_clients_from_an_empty_cache` は、
通常のライブラリビルドで生成した記録をテスト実行ファイルに埋め込み、
各入力で直前の検査結果を破棄した後、復元と呼出先の検査が完了してから
何件の見出しを取り込んだかを調べる。テスト用の型情報から生成した記録は使わない。

開発中、待ち行列の例ではモジュール 13 個、見出し 771 件、呼出し 501 件が
一致しても再利用できなかった。異なる標準ファイルの `zip_float c other f` と
`rolling_mean w.width w.values` が同じバイト位置 5373 から始まり、メソッドを
開始位置だけで整列すると二つの順序がハッシュ表の列挙順に依存していた。
保留先を見出し番号から引き直すため、順番の違いを無視できない。
同じ開始位置のメソッドは構造体の宣言位置で整列するように変えた。

次の手順では dev ビルドを使う。同じ機能を指定して初段と二段目を作り、
ビルド時の一時ファイルを単体試験のために残す。以下の `YUAMI_STANDARD_HEADERS` は
今回の生成先であり、利用者の原稿を実行する時の設定ではない。

```sh
export CARGO_PROFILE_TEST_DEBUG=0 CARGO_PROFILE_DEV_DEBUG=0
export YUAMI_STANDARD_HEADERS="$CARGO_TARGET_DIR/standard.headers"
YUAMI_BUILD_PROFILE=dev bash scripts/release/build-checked.sh
cargo test --locked -p yu-core --features syntax,pdf --lib -- --ignored prechecked_distribution_reads_real_clients_from_an_empty_cache --test-threads=1
cargo test --locked -p yu-core --features syntax,pdf --lib -- rows::checkpoint:: rows::portable:: rows::imported:: rows::retry:: text::interfaces::tests:: representations:: rows::bundled_scheme:: check_computed_slots_again_after_a_header_hit --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_stats --test cli_cps --test cli_pdf -- windows::fixed_length_scans weights::discrete_median bioc_dmm::empty_observation bioc_pca_graphics::a_panel stationarity::adf_compares bioc_minibatch::classify bioc_affinity::apply_damping a_tex_destination_selects_structured_export_without_pdf_fonts cache::local_print_edits_check_the_whole_plan_and_preserve_the_new_sites cache::printing_new_headings_and_display_math_reuses_only_literal_inputs cache::a_warning_is_repeated_by_every_run --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_order -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test cli_realms -- interfaces:: cache:: --test-threads=2
cargo build --locked -p yu-core -p yulang-lsp -p yulang-dap -p yumark-app --features yu-core/syntax,yu-core/pdf --bin yuami --bin yuami-lsp --bin yuami-dap --bin yumark-app --example math_pdf
unset YUAMI_STANDARD_HEADERS
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo check --locked -p yu-core --target wasm32-unknown-unknown --lib --features syntax
cargo check --locked -p yu-core --lib --features syntax
```

## 対象試験の結果

- 空のプロセス内キャッシュに対する復元を検査する 1 件を、異なる二つのプロセスで実行した。
  待ち行列、時系列、AMS 原稿、式を含む AMS 原稿、統計と組版の併用について、
  検査と実行準備の双方で記録が利用された。各試行では直前の入力の記録を破棄した。
- 関連する単体試験 65 件、CLI 4 件、統計 7 件、宣言順と初期化の試験 29 件が成功した。
  外部配布物の検証とキャッシュの試験 20 件も成功した。統計の全件試験は実施していない。
- dev と release のそれぞれで埋め込みの有無を変え、`YUAMI_CACHE=off` のもと、
  12 例の終了状態、標準出力、標準エラー出力、出力ファイルを照合した。
  `examples/stats/queue_lengths.yu`、`examples/stats/stationarity.yu`、
  `examples/bioc/pcatools.yu` の実行結果、異なる引数のエラー、
  問題のある呼出しの位置、通常の原稿、数式入りと統計入りの原稿からの TeX 出力も一致した。
  `examples/yumark_article/en/main.yu` と `examples/yumark_statistics/sunlight/main.yu`
  の通常検査にも両方の実行ファイルで成功した。
- 開発用の CLI とエディタのサーバー、アプリ、組版の例をまとめたビルドに成功した。
  `yuami` と `yuami-lsp` のそれぞれに、生成した記録本体が含まれることをバイト列で確認した。
  `math_pdf` の例には未使用警告が 6 件ある。
- ビルド機能の不一致と途中で切れた生成物をビルド時に拒否した。配布のアーカイブ作成、
  Linux 以外でのビルドは未実施。整形、依存グラフ、ワークスペース、Wasm、
  `syntax` 単独の検査に成功した。既存の `Priced` と `letter` の未使用警告が残る。

## Lean

`lean/` で対象モジュールをビルドし、宣言の公理依存を検査した。

```sh
lake build --wfail Yulang.ModuleInterfaceCache
{ echo 'import Yulang.ModuleInterfaceCache'; grep '^#print axioms Yulang.ModuleInterfaceCache\.' Audit.lean; } | lake env lean --trust=0 --stdin
```

`CheckedPrefix.Bundled.embedded_exact` の公理依存は空、
`cold_run_exact` の依存は `Quot.sound`。いずれも `Sound` と `Trusted`
を仮定している。Rust での文脈の一致判定、保存と復元がこれらの仮定を満たす
ことの証明、Lean 全体のビルドと公理監査は含まない。
