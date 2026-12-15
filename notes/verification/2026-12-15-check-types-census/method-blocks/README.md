# impl の局所束縛と効果

2026-12-16。対象は `9b9dc6189`。[統合設計の §6 追補](../../../design/2026-12-15-unified-inference.md)
と[前回の記録](../loader/README.md)を参照。

## 証明と処理系の照合

[MethodBlocks](../../../../lean/Yulang/MethodBlocks.lean) で、辞書のラムダの内側に
任意長の束縛を含む式を置けるようにした。局所名と外の宣言の参照、コード生成、
スキームの解の保存、途中で直接送る要求が行から漏れないことを証明した。
[Members.sound](../../../../lean/Yulang/LinkedMembers.lean) はこの拡張後の核で
再検証した。未完の大項目は宣言解決、一般の role 辞書、一般の payload、
Rust の伝播とスキームの対応の 4 件。今回完了した大項目は 0 件。

[照合プログラム](../../../../tools/census/Members.lean) の `--blocks` では、
3 method の宣言順と実装順各 6 通り、入口 2 通り、関連行 2 通りを組み合わせた。
各 method は受け手の別名、結果、無関係な値の順に束縛し、二番目の値を返す。
操作があれば引数に 1 を足して継続を再開し、その後の結果まで観察した。
[144 件の公開型と結果](blocks.csv) が一致し、欠落・重複・未知の名前の
18 件も両者で拒否した。従来の一行の本体についても [既存の結果](../members/members.csv)
と全件一致した。公開型の期待値は Lean の実行で観察した要求の有無から組み立てる。
Rust の行推論と Lean のスキーム全体の同値を示すものではない。

Rust では未使用の本体の不正な結果型、空の上界に対する要求、子の辞書の不足を
検査した。操作の応答を二度使っても二度目の要求が外に出ないことを検査した。
fmt、依存グラフ、workspace check、yu-core の全 feature の clippy、
yu-core と yu-playground の全 feature の 1,432 テスト、Lean CI の実行例 13 本が成功。
公理監査は Yulang 102,155 宣言と SpecExamples 41 宣言で成功。
`preserves_instances` と `instance_row` の公理は propext、Quot.sound。
`Members.sound` はさらに Classical.choice に依存する。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/Members.lean "$PWD/../target/release/yulang"
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/Members.lean "$PWD/../target/release/yulang" --blocks
```

## 実行と時間

[現行の 58 本](current.csv) は release CLI の `check --types` と
`run --print-roots --host native` で全件成功し、公開型に省略なし。
examples 47 本と web/playground/examples 11 本を対象にした。今回はブラウザや
Wasm 上での再検証は行っていない。

[Y2 原文の集計](raw.md) と[個別結果](raw.csv) では、runtime は型検査 102/128、
正常実行 91/128、標準出力一致 72/128、負例の診断一致 24/28、ファイル内容一致 20/20。
examples は型検査と正常実行 27/34、標準出力一致 23/34。
原文の成否と一致判定は前回と同じ。旧参照構文に依存する正常例 9 本については
[原文ごとの根拠](../receivers/README.md)を参照。Yumark の署名を変えた調査用入力で
字下げした本体への到達を確認した。原文の自由な行変数の扱いは未解決。
さらに型付きの例には、明示的な where 節を持つ補助関数を経由する呼び出しが残る。

[固定 610 件](outcomes.csv) は型検査失敗 306 件、実行失敗 16 件、正常実行 288 件。
前回と全件で成否と診断分類が同じで、[個々の理由](../command/reasons.csv)も変わらない。
型検査失敗は Unknown 125、InconsistentTypes 57、Unsupported 51、Syntax 45、
Unhandled 5、Arity と BeforeInitialization 各 4、ModuleLoad 3、
UnknownDeriveField・AmbiguousImpl・NonExhaustiveCase・UnresolvedMethod・
MissingImpl 各 2、Ambiguous と UnsatisfiedDerive 各 1。

[固定集合の手順](../../../../tools/census/runs.md) による [交互計測](timing.csv) で、
基準版 `301c0cfdf` と今回の両方で型を完全に表示した 193 件は推論中央値の合計が
60.63 → 67.42 ms。96 件で増加した。両言語で値がある 257 件では Y3 の推論
162.27 ms、実行 82.16 ms。保存済みの Y2 の build_poly は 67,869.30 ms、
実行は 14,746.04 ms。測定区間が異なり、個別の変更の効果は分離できない。

## 正常実行のうち標準出力が異なる 23 本

[§7.6](../../../../spec/07-display.md#L292) と照らし、[原文別の出力](raw.csv) を
見比べた。runtime の比較先は cases.toml の期待値、examples は Y2 の実行値。
下表の表示差は完全一致に数えない。ファイル名は拡張子 .yu を省いた。

| runtime | §7.6 が適用される箇所 |
|---|---|
| config_load_native | 設定値 3 個を `opt::just "8080"` などと表示 |
| config_parse_basic | 設定値 3 個の just と引用文字列の間を空白に変更 |
| derive_debug_structural | choice と failure の複数引数を空白で区切り、record 引数の波括弧の内側の余白を省略 |
| error_auto_up_annotation | 自動変換後の `result::err io_err::fs(fs_err::not_found "missing")` の括弧 |
| error_display | item と pair の引数を空白で区切り、pair の文字列を引用 |
| error_display_from_wrap | 標準の show が外側の fs を保ち、パスを引用 |
| error_from_wrap | from で包んだエラーの入れ子の括弧と空白 |
| error_up_wrap | up と wrap を通したエラーの入れ子の括弧と空白 |
| error_wrap_fail | 成功側の `ok 7` と失敗側の `err(small_err::nope 3)` |
| file_native_protocol_load_store_meta | load、store、再読込の ok と文字列または unit の間の空白 |
| file_text_with_native_rollback_on_error | `result::err edit_err::abort` の空白。再読込は同じ start |
| file_text_with_rollback_on_error | mock の err と引数なしの abort の間の空白 |
| instant_duration_debug | 標準 debug の型名と括弧が `opt::just(instant { epoch_nanos: 42 })` に変化 |
| list_first_last | 存在する要素の just と整数の間の空白。nil は同じ |
| nondet_once_triple | タプルの括弧だけを残す `opt::just (3, 4, 5)` |
| result_api | `result::ok 11` と `result::err "odd"` の空白 |
| result_propagation | 2 個の err と "bad" の間の空白 |
| str_api_v1 | 整数変換などの just と符号付きの整数の間の空白 |
| str_method_local_binding | 局所束縛後の `opt::just 8080` の空白 |

| examples | 相違箇所 |
|---|---|
| 06_undet_once | §7.6 のタプル引数の括弧。nondet_once_triple と同じ |
| clock_effect_direct_repro | 実時計から取得した時刻 1 個 |
| clock_effect_field_repro | field 経由で取得した時刻 1 個 |
| yumark_effectful_injection_capstone | HTML と Markdown に埋め込んだ時刻各 1 個 |

時計を読む 3 本は今回の両実行の UTC タイムスタンプを同じ印に置き換えると、
その他の文字列は一致した。これも完全一致には含めない。
