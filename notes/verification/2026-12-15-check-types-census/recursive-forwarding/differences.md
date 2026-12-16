# Y2 原文の差分（2026-12-16）

[原文測定](raw.csv) のうち runtime は契約不一致 32 件、examples は標準出力の
不一致または未取得 9 件。表の名前は拡張子 `.yu` を省いた。
仕様上の差や時刻差でも一致した件数に繰り入れない。出力全文と診断は CSV にある。

## runtime

正常終了した 19 件の差は [§7.6](../../../../spec/07-display.md) の構成子表記による。

| ファイル | 主な差 |
|---|---|
| config_load_native | ポートなどの文字列を `opt::just "8080"` と表示 |
| config_parse_basic | 設定項目の検索結果の `just` と引数の間に空白 |
| derive_debug_structural | 複数引数の空白区切りと record 引数の括弧内の空白 |
| error_auto_up_annotation | 自動変換した `err`、`fs`、`not_found` の括弧 |
| error_display | `.show` の引数区切りと内側の文字列の引用 |
| error_display_from_wrap | `from` の外側の `fs` も表示しパスを引用 |
| error_from_wrap | `err`、`fs`、`not_found` の括弧 |
| error_up_wrap | 明示変換したエラーの三重の構成子の括弧 |
| error_wrap_fail | `result::ok 7` と `result::err(small_err::nope 3)` |
| file_native_protocol_load_store_meta | `ok` の文字列・unit 引数の空白区切り |
| file_text_with_native_rollback_on_error | 引数なしの `edit_err::abort` の手前の空白 |
| file_text_with_rollback_on_error | 同じエラーを mock でも空白区切りで表示 |
| instant_duration_debug | 標準の `.debug` が `opt::just` を修飾して中の struct を括る |
| list_first_last | 先頭・末尾の `just` と値の間に空白 |
| nondet_once_triple | `just` の引数のタプルを二重に括らない |
| result_api | `ok` と `err` の引数の空白区切り |
| result_propagation | 伝播した `err` の文字列引数の空白区切り |
| str_api_v1 | 整数変換などの `just` の引数の空白区切り |
| str_method_local_binding | 局所束縛から読んだポート番号の `just` の引数の空白区切り |

正常例として要求され、原文では拒否される 9 件。参照の定義は
[§4.6](../../../../spec/04-types.md)、参照束縛と継続は
[§3c.6–7](../../../../spec/03c-control.md) に従う。
[移植例の検査](../libraries.md) は原文実行数に含めない。

| ファイル | 仕様差 |
|---|---|
| do_binding_state_protocol | §3c.7 の `my &x` は渡された値から参照を自動生成しない |
| file_mock_public_ref_view_commit | §4.6 の `ref` が要求する field は `run`。旧 `get` と `update_effect` は使えない |
| file_mock_text_with_function_commit | §4.6 の変更で mock のバッファから旧形式の参照を作れない |
| file_mock_text_with_nondet_branch_buffers | §4.6 の変更で分岐に渡すバッファの旧形式の参照を作れない |
| file_text_with_commit_do | §3c.7 は継続の結果に最終状態を付けない。旧状態渡しの `text_with` 契約と異なる |
| file_text_with_commit_lambda_my | §3c.7 は旧 `\my &text ->` の展開を採用しない |
| lambda_my_binder_state_protocol | §3c.7 は旧 `\my &x ->` の展開を採用しない |
| ref_str_mutating_methods_local | §4.6 の変更で文字列更新前の旧形式の `ref` 構築を拒否 |
| ref_update_local_buffer_public | §4.6 の変更で `ref_update::update` を使う旧形式の `ref` 構築を拒否 |

拒否されたが Y2 の要求した診断とは違う 4 件。

| ファイル | 何が違うか |
|---|---|
| file_mock_text_with_rollback_on_error | §4.6。Y2 の行の衝突に至る前に旧 `ref` の構築を拒否 |
| missing_record_field_error | [§3.1](../../../../spec/03-expressions.md) ではコンマのない `{ a: 1 }` はブロック。field `b` の検査より前に `a` が未定義 |
| pattern_mismatch_error | [§3b.4](../../../../spec/03b-patterns.md) の網羅性検査で `case 1: 2 -> 3` を実行前に拒否 |
| unhandled_nondet_effect_error | §3c.6 にある未処理 effect の型エラー。実行前に拒否するが、操作名と修正案を含む診断への改善は未対応 |

## examples

| ファイル | 状態と根拠 |
|---|---|
| 06_undet_once | §7.6。`opt::just (3, 4, 5)` のタプルの括弧は一重 |
| clock_effect_direct_repro | 実行成功。直接読んだ実時計の日時が異なる |
| clock_effect_field_repro | 実行成功。field 経由で読んだ実時計の日時が異なる |
| yumark_effectful_injection_capstone | 実行成功。文書内に挿入した実時計の日時が異なる |
| yumark_lowering_plain_text_poc | **未対応**。文書式の先頭の引用符で構文エラー。Y2 の出力は `<span>hello world</span>` |
| yumark_static_vocab_poc | [§6.1](../../../../spec/06-roles.md)。描画の role に入力に現れない自由な戻り行があり関連行宣言が必要 |
| yumark_typed_static_vocab_poc | §6.1。同じ宣言を用いた型付きの語彙。辞書ごとの関連行宣言が必要 |
| yumark_typed_structure_poc | §6.1。構造を型に持つ描画の role でも自由な戻り行を拒否 |
| yumark_value_model_poc2 | §6.1。値の描画の role でも自由な戻り行を拒否 |

末尾 4 件は Y2 側の実測もタイムアウトしており、標準出力の比較対象は得られていない。
