# C572 / I-113: 現行パーサで元の四本を再生

統合正本 `dafc59e8f459012345123c374858ff30c7712323`。yu-syntax tree `7cfc444e8460433cf5c08bdd87410fd50e96eaa5`、Cargo.lock `41e3d443911bd760f75d7e06921d9cbca8304464`、spec tree `18d3bc8cfd67f8016ee3899bb50c12e7be34718a`。実装・lock・仕様・既存試験 fixture の追跡対象221ファイルの Git blob を照合した。公式 Rust/Cargo 1.100.1（分割配布の SHA-256 照合）。未公開の短い再生 harness だけを作業コピーへ置き、既存 parser は変更していない。

[C570](dots-cycle-570.md) の完全な四本を同じ bytes で使った。1,2 は C570 の独立 Lean 正例の文字列からそのまま復元。3 は第二例末尾の Keep 呼出しだけを ShowPack に、4 は第一例の ShowPack role 直前に元の曖昧対照 impl を追加。実 `parse_file`、`scan_header`、`SyntaxEnvironment::empty` の入口。元の `(list 'a)` はすべて維持した。

| 末尾 | bytes | SHA-256 | literal where / rec BindingBody / call BindingBody の UTF-8 byte span |
| --- | ---: | --- | --- |
| `[seed::one].show_pack ()` | 481 | `09513de10cc9c7ffec087129b6742a816abbc32c664cf492b10ca9d76590d689` | 269..287 / 427..442 / 455..480 |
| `[loop 0].keep ()` | 473 | `5b5fbc53a4035cb7521a5516a1e0420957442df7c26e75ca8211d9c5f85bb6c7` | 269..287 / 427..442 / 455..472 |
| `[loop 0].show_pack ()` | 478 | `635094a76c334a3eaeb95e0e71c97041952425966bb4309aa82313faf15077be` | 269..287 / 427..442 / 455..477 |
| seed＋実二重候補 | 535 | `6be0944e21a763f015bd087f5d2b67ed8ed3fbdbe384d9fbb64b15c14f1559d9` | 323..341 / 481..496 / 509..534 |

**全四本で Error / Missing / Invalid / structural recovery / diagnostic はすべて 0。** lossless byte 復元、各 ShowPack/Keep の一引数とその中の一個の `list 'a` 型適用を assert。直接の親 `ImplDeclaration → IndentedStatementBlock → WhereClause` と `IndentedStatementBlock → Statement → BindingStatement → BindingBody → OperatorChain → StringLiteral`、literal where、文字列 member RHS と rec/call RHS の元 slice を assert。rec は `BracedStatementBlockExpression`（中に `ColonApplicationTail`）、call は list/field tail/unit 引数を保持。Body span は `=` の直後の空白も含む（同じ C570 の span）。

元文とは別の小対照: `ShowPack (list 'a)`、`ShowPack(list 'a)`、`ShowPack list('a)` は外側の引数1、`ShowPack list 'a` は2。四対照は回復と診断0。最後の二引数は構文回復ではなく、一引数の role と照合する後段の arity 違い。自作 harness の `cargo run --locked --offline -p yu-syntax --example dots_assert_572 -- <4 files>` 終了0。既存の `cargo test --locked --offline -p yu-syntax --lib impl_head_parenthesized_application_reproduction_files_parse_without_recovery` も終了0（1 passed、1711 filtered）。型付け、曖昧・K2 判定、Rust parser と Lean 小文法の全域一致は試験していない。

## C568/C570 の仕様の引き直し

- 型引数の括弧内で型適用を新しく始める根拠は現行 [§4.2](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/04-types.md)、括弧付き list head と本体・候補の可視性は [§6.2](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/06-roles.md)。役割の signature は §6.1。
- 一段の literal `where 'a: ShowAtom` は [§6.3](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/06-roles.md) のインデント本体の先頭、先頭型をコロン左に置く形式。inline where、混在・零引数、関連型を head に書く形式は新仕様にあるが、I-111 案1の S1/S3 には広げない。案2を再開するときは §6.1/6.3 の関連型と既存表面形式を区別する。
- record/enum/型順序は §4.3/4.5/4.7b。呼出しでの選択、同じファイルの可視候補と EOF は [§6.4・§10.14.2–4](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/10-inference-core.md)。値と適用は §2.1–2.2 と §3.1–3.3。rec の片方向制約、観測 head と正則型の義務は §10.8.2・§10.21（.2–.4）、list 観測の型付けは §10.36。
- C568 冒頭の「§6.5 の K2」は **章6末「確認してほしい点」の K2** に訂正。§6.5 は cast で、準拠先にしない。実ノードの端点分解と unused は I-107/108、比較による同一視は §4.7b と K2 の 11/28 の決定。モデルごとの帰路か共通経路かは選ばない。C570 結尾の旧 parser gap は、この pin と元四本について解消。凍結済み文書と命題は変更しない。
