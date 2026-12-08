# dots cycle 706: I-148 純粋核

開始 UTC: 2026-12-08T16:34:54.912Z。報告 UTC: 2026-12-08T17:25:16.116Z（50.35 分）。
`integration/m1-final` は `e7a8e9689b2114dafbedaffed2b3592f4dc215f0` で再取得し、常設指示と I-148 ACTIVE を再読。終了前にも同じ pin を確認した。
公開先は `work/dots-main` のみ。中間版 `f9ef0b7386120e0452204ea0cf4337299bf24e68`、実装 `77c96727f509a7e6b37c0531a678316e3da795d6`、矢印の反例を含む最終ソース `9cf4eaab73be14dbb81f245e01810fad86d406ce`。
C705 からの差分は22ソースと心拍のみと照合。次回は最新 integration の固定土台にこの公開差分を重ねて再開する。

## 実推論でできたこと

- レコードの作成と投影。全欄を検査し、重複ラベルでは先頭が見える。ラムダ本体で欄を組み立てたり投影したりできる。局所変数を根とする `r.a.b` を引数に取る場合は、要求される型を `r` の入れ子のレコード要求に戻す。
- 呼び出し結果の型がまだ変数でも、後段の投影・適用を元の境界と一緒に保持する。`Records.bounded_pack/unpack`、`BoundedCall.pack/unpack` は、合成パケットのインスタンスを元のインスタンスと投影／適用条件に双方向でつなぐ。計算経路は閉じた証人を検査してからスキームを返す。
- 値の `let`。境界が空で注釈へ正確に戻せる場合、元と同じインスタンス集合を各使用で開き直す。`let id = λx. x` を整数・真偽値に使う一つのレコードで、実際の戻り値から両欄の型を証明。計算された右辺の `let` は、結果が代入によらない閉じた注釈と確認できれば同じ単型を共有する。基底型、レコード、矢印で確認した。
- 一腕のワイルドカード／変数束縛 `case`。どちらも被検査式を型検査し、変数束縛は閉じた注釈の場合に限って導入する。コンストラクタ選別と複数腕の合流は未実装。

## 証明した範囲

- 健全性 `Impl.implemented_returns_are_sound`: 任意の環境・式で実際に `.ok S` が返れば、`S` はインスタンスをもち、そのすべてが固定した宣言的判断で型付けできる。
- 主型性（受理時） `ApplyPrincipal.returned_is_principal`: 任意の環境・式で実際に返った同じ `S` と任意の宣言的型 `T` に対し、`S` のインスタンス `U` で、全キャスト表の部分型関係 `U ≤ T` が成り立つものがある。完全性が証明されれば、`principal_if_complete` から固定した主型性が従う。
- 補助: `FieldDemand.check_root_iff` は任意の文脈・フィールド列で負の要求を根に押し戻す。`LiteralLet.transport`・`BoundlessLet.same_instances/rebind_sound/rebind_covers`・`ComputedLet.read_exact/exposeMono`・`SingleCase.wildcard_sound/wildcard_covers/bind_sound/bind_covers` は、値束縛と単型束縛を区別し、合成でも型付けと被覆を保つ。
- `ExactRecord.subtype_to_record_iff`: 任意の閉じた生成側の型がレコード型の部分型かどうかを、bottom、和型、先頭に見える欄の比較へ全キャスト表のまま還元する。対して `ArrowDemandCounterexample` は、空キャスト表で `Int & Bool` を満たすすべての閉じた引数が `Unit` をも満たすにもかかわらず、`Unit → Unit ≤ (Int & Bool) → Unit` が成り立たないことを示す。`Int → Bool` の一つのキャストで区別できる。空表での引数包含を全キャスト表の矢印比較に使わない。

## 完全性と次に残る義務

1. `ChecksC705.computed_let_gap`: 恒等関数を unit に適用した右辺の実スキームには結果変数が残る。その右辺の単型束縛は宣言的に型付けできるが、現推論器は拒否する。右辺の結果変数と単型スロットを同じ代入で共有し、境界を落とさない一般化が次。
2. `RemainingC706.value_with_bounds_gap`: `λx. x x` 自体は推論できるが、その境界付きスキームを値 `let` で開き直す経路は未実装。各使用の新鮮スロットと捕捉した外側のスロットを分ける。
3. `RemainingC706.exhaustive_tag_case_gap`: 一コンストラクタの網羅的な選別も現状は拒否する。タグ・個数・網羅性・腕結果の共通型を保つ処理が残る。一般の有限型充足判定も未完で、矢印の還元にはキャスト表が引数プローブに与える作用を残す。

いずれも現実装の穴であり、固定命題を満たす実装の存在を反証してはいない。型コンストラクタ・型区間の拡張、エフェクト、Rust 実機は今回の範囲外。

## 検証

- Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`。公開差分と固定 integration の tree から37 blob を読み戻し、Git blob のバイトハッシュを再計算して全一致。うち36 blob の実装 checkpoint をキャッシュなしから検証し、最終の反例追加では先の36 blob が不変と確認してその checkout で直接再検証。
- `cd goal && lake build Goal.Spec Goal.Impl Goal.Main Goal.Smoke` を含む対象ビルド（33 jobs）と追加反例ビルド（5 jobs）、`lake env lean --trust=0 -DwarningAsError=true <file>`、104宣言の公理確認はすべて exit 0。固定 smoke は `ok, ok, ok, untypable`。C705 の27・C706 の72 guard に加え、捕捉とシャドーイングの独立6 guard も通過。全リポジトリのビルドと Yulang2 実機照合は未実行。
- `Impl.infer` は非計算可能マークなし、公理は `[propext, Quot.sound]`。健全性と受理時の主型被覆は標準三公理のみ。新規 sorry・公理・native_decide なし。`main` だけ `[propext, sorryAx, Quot.sound]`。残る sorry は `Goal/Main.lean:11` の1件（9行目は警告設定）。Spec の依存閉包は公式653モジュール。
- 固定 SHA-256:
  - `Goal/Spec.lean`: `f0aa18598f61ffa80e0d92878eb6a5911d54c4a0e212e102c526f17b9bd13a67`
  - `Goal/Main.lean`: `34959130619e807f634377c047426a89b9ade95015b13451ac85793b9ac459e2`
  - `lakefile.toml`: `f3c48418ad40260650ff678dbd4c37d8c5c15389a73bf221cc38644c133713`
  - `lean-toolchain`: `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c`
- 固定文は `theorem main : Sound Impl.infer ∧ Complete Impl.infer ∧ Principal Impl.infer := by sorry` のまま。

[コマンドと検証出力全文](dots-cycle-706-verification.txt) · [変更ファイルと Git blob](dots-cycle-706-blobs.txt)

単発の途中検証が180秒で時間切れになったが、後続の厳格監査と公開ソースのクリーンな再検証で合格を確認した。owner 判断待ちはなし。使用量枠は不明。
