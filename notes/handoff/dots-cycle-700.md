# dots-main 周報 C700 — I-146

- 反映先は `momota1029/yulang` の `work/dots-main` のみ。
- `integration/m1-final`: `b228e55bd25be919d3370601ae44842981ff00a5`。常設指示: `0f40b5deed9f1b398384c57bfd667ec4ca21bdbb`。inbox: `e53f20bfdfd3d95e4489bafed320c1e25060b76b`（I-146）。
- 開始 2026-12-08T09:31:49.535Z、検証確定 2026-12-08T10:21:55.043Z。最終成果コミット: `7b43bfa3d545241077df7873b864b1f69cf2ea65`。

## I-146 §1–3

1. **注釈付き callback は維持。** `ActionScope.Proposed` は採らず、実際の `explicitStop` は現在の共通読戻しで通る。許可を外す改変は前周と同様、結果を出さない。最終 `F′` はまだ固定しない。
2. **実保留・再開と共通の head/tail。** `callback_real_resume_still_matches` は実際の元 packet と再開後の packet を同一読戻しの全結果と比較し、公開側は全 row arity で一つの tail を共有する。操作の同一性と全座標でゼロという捕捉条件を変更していない。`actual_annotated_family_has_centered_scheme` は family の中心を呼出し側の実割当てに戻しても全結果を覆う証明。公開型構文は変更していない。
3. **指定の8対照を再確認。** `eight_examples_currently_through_common_check` が `both`、`echo`、`strip`、`strip2`、`send`、捕捉 record、多相 `id` の持ち出し、注釈付き callback を、実 AST から共通の検査済み読戻しへ接続し、全結果を両方向に比較する。fixture の期待型・解を入力に渡していない。8例だけで断片全体を覆うとはしない。

## この周で進んだこと

- **Boolean の条件分岐を一般規則として実装。** 前周止まっていた `recordChoice` は、条件が要求する Boolean をラムダの値型に反映し、元の効果行を保ったまま自動で読み戻す。`walk_exact` は、成功した scalar 走査の全結果を型と行の任意の割当てで比較する。条件を含む計算 let、投影や record の中の分岐、新鮮な操作の型引数を持つ handler の arm まで同じ走査を用いる。arm の局所型を勝手に Boolean に固定しない。
- **C689 の和の反例を通した。** 既知の矢印型への適用で、引数型・行の完全一致の代わりに検証済みの包含を使う。`historic_union_now_exact` は `Bool ∪ Int` を受け取る継続へ `Bool` を返す実 AST の検査済み読戻しと全宣言結果を比較した。逆に、`Bool` 専用の関数へ `Int` を渡す改変は型がない。包含検査は十分条件であり、一般の部分型付けの決定手続きではない。
- **捕捉先に渡す値の依存関係を保った。** ペアの正位置ではクリップの単調性を用いて旧未選出例を解消した。任意の複合型を共変とみなすのではなく、外向きの呼出し引数と返す閉包に同じ引数の絞込みを代入すれば、反変位置も含めて比較できる（`joint_relocation_even_for_negative_inputs`）。先に存在した、当該 binder を含まない呼出しの列と結果の番号を保持する。ネストした閉包を捕捉先に渡す実 AST は試行の検査を通り全結果が一致した（`checked_relocation_on_actual_nested_source`）。高階試行全体の健全性は未証明のため、最終入口にはしていない。
- **構文だけで決まる小断片で、実際の全域性と主型の初めの一片を証明。** `DataSlice` は AST の構造のみを読む。コンパイルや solver の成功は所属前提でない。`actual_data_first_total_exact` はこの断片全体で検査済み読戻しと宣言的な全結果の一致を示す。`combine_every_model` と `task_support_makes_single_checked_result` はそのような検証済みの部品を組み合わせ、実保留を受け取った場合の単一結果を比較する。`invalid_sound` は非関数リテラル、非Booleanリテラル、操作の不存在・許可不足などから独立に型がないと証明する。型がある未対応入力では元の残余をそのまま渡す。この断片・組合せは **最終 (F′)／入口の固定ではない**。
- **有限個の captured-let を分離。** 任意の有限列で、保存した束縛から実際のリスト本体が番号を順に割り当て、先行要求を保つことと、得られる語彙が全モデルを表すことを検査した。入口から実際に6回使うコードを比較し結果が一致した。一般長で eager な先読みを含む外側入口全体の同一性は、この周では未完成。省略せず作業を分け、先読み単体の検証と合成の残りを引継ぎに記録した。

## 次に残った境界

- **保持する `λf. f f`** を旧 `CandidateF` 内の具体例として確認した。型は付き現行の共通読戻しは `none`、独立した拒否証明は成立しない。型に必要な同じ root の有限な自己要求を集めて絞る全結果の補題 `root_self_source_exact` を証明した。明示的な要求リストから作った既存構文の scheme は検査を通り、全結果が一致する（`explicit_self_plan_checked_exact`）。残るのは、そのリストを実 AST から自動で生成して返す接続。単に自己参照を排除して型エラーにしない。
- family／高階の各部品の構文だけによる被覆と、組み合わせた外側入口の実返却を閉じてから、一つの最終入口と (a) 完全性・正確さ、(b) 主型性、(c) 全許容入力での拒否の健全性を固定する。現段階で最終 (F′) と三命題は **未固定**。新規 owner 判断なし。仕様・凍結済みの既存ソース・Rust は変更していない。

## 検証

- Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` で `-j 1 --trust=0 -DwarningAsError=true`。固定した Git blob を別領域に読み戻し、増分の依存順に再型検査（43 モジュール、11 重点監査、68 最終差分パス、162 公理照会。照会の重複を含む）。既検証の依存を使用。全リポジトリ再ビルド・監督側の別審査は行っていない。
- `#print axioms` は `propext`、`Classical.choice`、`Quot.sound` のみ。新規 `sorry`、`admit`、`native_decide` なし。
- 途中コミット: [段階 A](https://github.com/momota1029/yulang/commit/0713b3361d8f68039c58da5c1d77cfe273c3314d)、[段階 B](https://github.com/momota1029/yulang/commit/c420a33a03f4dadbaf2471fc9fa8908dff7f6d5b)、[段階 C](https://github.com/momota1029/yulang/commit/7bc038a3a2d030a20b00f3cdd0eca3282414f253)、[段階 D](https://github.com/momota1029/yulang/commit/ffe1ddc430b7553f38a1faf5e151b523ee001f42)、[段階 E](https://github.com/momota1029/yulang/commit/a1f60f997358528d10f6357e0d99ed6dc665bd12)、[段階 F](https://github.com/momota1029/yulang/commit/706dec0f3824cf4da668b65bb450267a4db5945a)、[段階 G](https://github.com/momota1029/yulang/commit/c41e3ee5f45405291e3091f641179543f991b0e3)、[段階 H](https://github.com/momota1029/yulang/commit/7c1eb5d24c3f14332646f1736160dbe411184fbe)、[段階 I](https://github.com/momota1029/yulang/commit/dc5f799ce2b8862fbdf6d01bb7049e89783d33b1)、[段階 J](https://github.com/momota1029/yulang/commit/c38453e9b9b7b60c7ac1c94f33d8016d4039479a)、[段階 K](https://github.com/momota1029/yulang/commit/7b43bfa3d545241077df7873b864b1f69cf2ea65)。
