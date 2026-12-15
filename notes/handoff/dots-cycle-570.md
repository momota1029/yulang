# C570 / I-111: 案1を固定、四本の元 parser 試験

## 最初に確認したもの

- 実開始 2026-12-01 22:28:17.518 UTC。正本 `integration/m1-final@a0ee4719731782d06a8b736232a832d9dc2c5351`、常設 `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、I-111 inbox `97fc49a9e6cfce0982d7bea37218ae560701e05b`。C569 後の統合枝の差分は inbox だけ。前周は完了、復旧なし。
- 定義の配置・設計: [Lean][goal]、[S1–S5 の段分け][design]、作業枝の反映 `98e32d5ba7889e0fc96902a7109b639ff042bcc5`。固定目標の証明・lowering・checker の新 branch 本体は 0。I-112 に従う二つの正例の検証・適用だけを証明した。既存 parser、spec、計画、統合枝は変更していない。

- 途中で正本 `534af4505485976f02966760e8fff0c4eacb4f35` の I-112 (`d17b7e469a28d06235dd373cacf354ee8f6075f1`) を読み直した。開始 pin からの変更は inbox と独立監査 README のみで、Lean と parser の tree は同じ。非退化条件を直ちに適用し、旧 G13 等の修理は次周へ残した。

- 報告時 2026-12-01T22:56:03.025Z（27.8 分）。途中の固定ソース・設計・監査・集約 import は exact 5 ファイル、終了時は heartbeat とこの報告。

## `parse_file` 実行結果（現在の yu-syntax）

C568 共通宣言に三つの元呼出しを各一つ足した完全なファイルと曖昧対照の計四本。曖昧対照は既存の `ShowAtom seed` の別 ordinal に、同じ宣言 head・別 body `"second"` を足し、末尾は seed の呼出しとした。

| 完全なファイル | bytes | 元表記の Missing の byte 位置 | literal where／rec BindingBody／call BindingBody の span |
| --- | ---: | --- | --- |
| `[seed::one].show_pack ()` | 481 | 260, 377 | 269..287 / 427..442 / 455..480 |
| `[loop 0].keep ()` | 473 | 260, 377 | 269..287 / 427..442 / 455..472 |
| `[loop 0].show_pack ()` | 478 | 260, 377 | 269..287 / 427..442 / 455..477 |
| seed の呼出し＋重複 impl | 535 | 314, 431 | 323..341 / 481..496 / 509..534 |

**元の四本はすべて recovery あり。** 二つの `impl … (list 'a):` の各 `ParenthesizedTypeGroup` が、`list` と `'a` を別の type expression として読み、`'a` の直前に長さ 0 の Missing を一つ置いた。各ファイルは Error 0 / Invalid 0 / Missing 2 / structural recovery 2 / diagnostics 2。lossless の再文字列化は一致。ShowPack 側または Keep 側だけを `list('a)` に替える対照は全件、未変更側だけに Missing 1。両側を替えた対照は四本とも 0 / 0 / 0 / 0、各 role head の引数は一つで、その内部に `TypeCallTail` と `'a` がある。括弧を単に消す対照は recovery 0 だが role の引数が二つになり、代替にならない。

where は `ImplDeclaration → IndentedStatementBlock → WhereClause`、member は同 block の `Statement → BindingStatement`、文字列 RHS は既存 `BindingBody → OperatorChain → StringLiteral`。これらの CST の直接の親と、元 UTF-8 slice の一致を全 20 ケースで assert した。直接再帰 RHS は `BracedStatementBlockExpression`（内側は colon application）、末尾呼出しは list / field tail / unit argument を保持する。CST から record の型付けや K2 を導いたわけではない。元表記を保つ parser の修正はユーザー側。対照表記を仕様として採用していない。

```text
rustc 1.100.1 (20ddd0171 2026-11-25), cargo 1.100.1 (3acc79c0c 2026-11-05)
Cargo.lock 41e3d443911bd760f75d7e06921d9cbca8304464
yu-syntax tree f1a7aa29d84fb61248c55e94d0d25b79e318a9bc
cargo run --locked --offline -p yu-syntax --example dots_assert_570 -- <20 files>
exit 0: expected observations in 4 originals, 8 one-change, 4 tight, 4 bare controls
```

example は検証用の別作業領域だけ。実際の `parse_file` を呼び、新しいパーサを書いて試験を代用していない。再現用に、[共通宣言と末尾](../design/dots-cycle-568-surface-nfr-proposal.md)から各末尾を `my result = …` として別ファイルに置き、4本目の `role ShowPack` の直前に `impl ShowAtom seed:\n    our x.show_atom u = "second"\n\n` を挿入する。

## 固定命題と検証

[二つの正例][positive]で I-112 の非退化検査を行った。元ファイルを保つ実呼出し2件で、小文法・呼出し位置・独立選出と同じ辞書の全前提を Lean で証明した。seed は root 元 ordinal 2 と literal where 0 の子 ordinal 0（stone の実 rival は ordinal 1）、Keep は元 ordinal 3、子なし。 `seed_uses_exact_fixed_target` と `capture_uses_exact_fixed_target` は、将来証明する固定命題を仮定し、その全前提を実際に渡して適用する。正例の元テキストを Lean から再出力し、parser 試験の二本と byte 比較も一致した。end-to-end checker の PASS ではない。

`SurfaceNoFalseRejectionA570 : Prop` は、同じ元 source から得た packet/full problem に対し、独立な選出が d を与えれば、同じ d の正確な元 report と有限 wire があり実 Bool が true、という A を要求する。新 branch の true から正確な元選出へ戻す soundness も要求する。呼出側の仮定は小文法・実 call・独立な元選出のみ。B・全診断・一般の K2 の選択を主張しない。

公式 Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`。固定した二つの branch に対し依存閉包の 4,371 ソースを一致確認。対象2モジュールと [focused `#check` / `#print axioms`][audit] を `-j 1 --trust=0 -DwarningAsError=true` でそれぞれ終了 0。8 定義と正例の10定理は標準公理のみ（監査出力 SHA-256 `d7bff887c5e5d07d27fed389b4cf729292ba9ea1fd7af4216a48a648fba29d28`）。既存と同じ標準公理の依存は、新しい runner や古典的 G04/G07 証人を供給したことを意味しない。公開版から同一 bytes を復元し対象を再検査した。全 `lake build` / `tools/verify-lean.sh` は指示に従って未実行。Yulang2 実機の型付けは未照合（今回は現行の parser と独立な目標定義のみ）。使用量枠は不明。新規質問ノートなし。

次周は I-112 の G13/G14/G20/G21 を一つの修理段として、新しい固定命題と全前提に届く実例を出す。G16 の二経路 fixture もこの境界へ接続する。旧命題は変更しない。3周で未完なら残りを名前つきで記録してから S1 の元位置 tape に戻る。今回固定した最終 Prop は書き換えない。

[goal]: https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74SurfaceA1Goal570.lean
[positive]: https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74SurfaceA1Positive570.lean
[audit]: https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle570SurfaceA1FixedGoal.lean
[design]: ../design/dots-cycle-570-surface-a1-fixed-goal.md
