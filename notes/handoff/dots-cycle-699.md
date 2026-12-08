# dots-main 周報 C699 — I-146

- 対象: `momota1029/yulang` の `work/dots-main` のみ。
- 参照した `integration/m1-final`: `b228e55bd25be919d3370601ae44842981ff00a5`。常設指示 `0f40b5deed9f1b398384c57bfd667ec4ca21bdbb`、inbox `e53f20bfdfd3d95e4489bafed320c1e25060b76b`（I-146）。
- 開始: 2026-12-08T08:27:36.585Z。検証確定: 2026-12-08T09:17:41.942Z。コードと監査ログの最終コミット: `4c954127d934df19a7dfbbb6e48912009e4791d2`。

## I-146 §1–3

1. **注釈付き callback を維持。** `ActionScope.Proposed` は採用していない。実際の解決済み `explicitStop`（`only [71]`）は自動で表示に達する。許可を `only []` にした改変は表示に達しない。最終 `F′` の固定はまだ。
2. **明示 head／共有 tail の比較を維持・再検証。** `checked_annotated_callback_replays_with_uniform_head_tail` は実際の保留 `r.before` と実再開 `r.plan` の意味を、検査を通した同じ `rd` の全結果と両方向に比較する。実例の中心割当ては任意。読戻しの側では任意の arity と値・行を量化し、head は同じ操作の全座標が 0 の場合だけを表す。処理後は一つの tail を共有する。別操作、非ゼロ座標の対照を変更していない。公開型の構文は変更していない。
3. **指定の8件を同じ内部経路へ接続。** `all_eight_automatic_and_exact` が `both`、`echo`、`strip`、`strip2`、`send`、捕捉 record ラムダ、多相 `id` の持ち出し、注釈付き callback の表示と宣言的な全結果集合の一致をまとめて確認した。後段の `unifiedDisplay` はこの経路で得た各 readback を同一のまま保つ。期待型や solver の証人は実行入力に渡していない。これは **8対照の結果** であり、断片全体の完全性ではない。

## 新しい成果

- **単相引数と値 let を区別。** 実際の内部候補が `(λf. (f 1, f true)) (λx. x)` に偽の精密解 `(Int,Bool)` を返すこと、その精密解に宣言的な型付けがないことを確認した（`actual_checked_candidate_was_unsound`）。引数を保持したり複数回使ったりする場合の展開を止めた。同じ本体を多相の値 let に置いた正例は全結果を比較した。単相の元の式にもより広い型はあり、表示なしは型エラーではない。
- **未使用の閉じたラムダ。** `normalization_preserves_source` は、独立に純粋な型の存在を確認でき、実際に参照されない右辺だけを不活性なリテラルに置き換え、任意の文脈・結果の型付けを保存する。未使用ラムダに `g g` がある前周の未選出例が表示に進む。不正な未使用右辺（整数を関数として呼ぶ）は消去しない。存在確認のための具体化を公開主型としては使わない。
- **捕捉先へ渡す局所引数。** 保持される内側のラムダの引数を捕捉先にも渡す例を選出。局所の呼出しも持つ例 `λf. (λx. (x(), f x), f())` では、同じ変数の値と行を共有し、局所要請で狭める前の入力を外側で要求しても、直接渡しでは全結果が一致する（`actual_outward_closure_code_exact`、`used_and_passed_checked_exact`）。検査の対象は任意の有限な内外の呼出しリストであり、一般の高階評価全体ではない。反変な位置への無制限の適用は偽。対に現れる正位置について単調性を証明したが、まだ実行経路には入れていない。
- **scalar の一般規則。** 任意の成功した scalar ground の結果を、宣言表・外部環境・handler の字句状態・全割当てに対して正確に比較した。parametric な scalar λ にも同じ評価を用いる。呼出しのない `one`、通常の field、分岐の両腕に投影がある例を確認し、同じ内部経路でトップレベルの多相 `id` の `Int`／`Bool` 利用も全結果を確認した。成功した構築からの定理は、最終 `F′` の所属や完全性の前提を置き換えない。

## 最初に残っている義務

- **`recordChoice` のよく型付けされる分岐を、出力の構造からでなく生成された Boolean 要請から処理する。** `record_choice_is_still_a_concrete_coverage_gap` は旧 `CandidateF` に属し、宣言的な型は付くが最新の実 readback は `none` であることを確認する。 `symbolic_branch_all_outcomes` と `pending_record_has_exact_source_family` で、効果行を保ちながら Boolean に絞る実装に必要な比較は分離した。次は条件を一意に既知 Boolean と見なすのではなく、条件の型制約を一般の AST 規則から生成する。加えて一般の高階評価の健全性・完全性と残余の引渡しは未証明。
- `F′`、外側の入口一つ、(a) 完全性・正確さ、(b) 主型性、(c) 全許容入力での拒否の健全性は **未固定**。現在の `Option.none` はこの内部 readback の未選出であり、外側の `.rejected` でも `.deferred` の実返却主張でもない。新規 owner 判断なし。仕様、凍結済みソース、Rust は変更していない。

## 検証

- Lean 4.35.0（`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`）、`-j 1 --trust=0 -DwarningAsError=true`。増分の各段を固定 Git blob から別の作業領域に読み戻し、依存順に再型検査した（51 モジュール、12 重点監査、85 個の最終差分パス）。既検証の依存を使用した。全リポジトリ再ビルド・外部監督の再監査ではない。
- `#print axioms` は `propext`、`Classical.choice`、`Quot.sound` のみ。新規の `sorry`、`admit`、`native_decide` なし。重点監査の照会は重複を含め228件。`lean/Yulang/` 直下の既存11,247件は固定開始点と同じ Git tree エントリー。中心の監査は `lean/Audit/I146C699Core.lean`、追加の Boolean 比較は `lean/AuditI146C699L.lean`。
- 追加の別作業領域の対照では、単相引数を局所ラムダに一度書いて保持し後で二重利用する例も選出しない。C689 の union 側は既存の宣言的証明を保持して表示せず、union を取り除いた対照は表示する。ここでも内部表示の不在を実拒否とは見なさない。
- 途中コミット（古い反例は故意に保存）: [段階 A](https://github.com/momota1029/yulang/commit/38e2bdf8cf999b76cee8cdea1b65575aab5c90a9)、[段階 B](https://github.com/momota1029/yulang/commit/7e44475b4274f54918575b8db785d73c6f9c38ff)、[段階 C](https://github.com/momota1029/yulang/commit/ec6a9463e75a76e533fed03f090646d19462ba94)、[段階 D](https://github.com/momota1029/yulang/commit/1b701838fb537b106b42c1681812e4314d2a5687)、[段階 E](https://github.com/momota1029/yulang/commit/34e434b6fc72662a3e32fddb5601819bcbed987a)、[段階 F](https://github.com/momota1029/yulang/commit/452f061842da23e52d80e032bb07d654a28bc1a8)、[段階 G](https://github.com/momota1029/yulang/commit/2651fab4d975a034fd8d660d081c1943e167c8f9)、[段階 H](https://github.com/momota1029/yulang/commit/364975795f9c9890b4cb6e1da25e15174bb06bee)、[段階 I](https://github.com/momota1029/yulang/commit/f792072d7ee4a5b77f70227416956d8767484c53)、[段階 J](https://github.com/momota1029/yulang/commit/ee6c7c2cf0b33081aba56f9fb8ae65801f18ede6)、[段階 K](https://github.com/momota1029/yulang/commit/4e279e7094e6fd3bcd69c47a08d610a9f0cc2971)、[段階 L](https://github.com/momota1029/yulang/commit/4c954127d934df19a7dfbbb6e48912009e4791d2)。
