# Yulang dot サイクル 703

開始: 2026-12-08T12:26:25.777Z。封印: 2026-12-08T13:16:29.952Z（50.07 分）。公開先は work/dots-main、検証対象は 2094cf5d53f5e2986b6d16513dc9a20f6acacff0。
開始時の integration/m1-final は b228e55bd25be919d3370601ae44842981ff00a5。途中で 0357a1b67e5c251fa2c297c621f23dc62052281f と I-147 を読み直した。差分は監査資料と inbox のみで、Lean 基盤は同じ。I-147 の実保留接続と C699 補助監査修正をこの周に反映した。

## 結果

1. 捕捉レコード（正確さ・一つの scheme による被覆）。任意の有限 record spine fs と有限の呼出し／値持ち出し木 t について、参照が実際の先行多相 identity を指すなら、実 visitor のチェック済み返却一つの具体化・subsumption と独立 Typing が、任意の中心割当て・結果で同値。鍵は任意の `Identity.Exact` を扱う部品と、`arbitrary_captured_records_and_finite_use_trees_have_one_exact_checked_return`。具現化に必要ない一時ローカル番号も実行中には消費される。以前の捕捉例と同じ AST の実カウンタは (未解決 0, 次 9)。ラベル一意かつ宣言表が整合する範囲で実 FamilyHandoff の保留・再開とも比較した。単相の計算済み identity は多相として一般化しない。
2. 注釈付き callback と別々の効果行（健全性・完全性）。同じ実ポートが複数回現れるときは、そのポートのマスクだけを交差する。宣言の同一性と全座標の重み 0 を保持し、任意の割当てと共有 tail に対し、残余 IR の上界を各ポートの明示 head と tail に厳密に移す。異なるマスクを一律の head で置き換えられないことは `different_capture_observations_rule_out_a_uniform_allowance` で示した。任意の有限 callback 木（各葉はその実宣言と可視性）と、閉じた記号データの raw 効果を横に置いた場合を、実 visitor／再開 scheme と独立 Typing の双方から証明。別の枝が同じ宣言に要求を出すと、結果側に raw 操作がそのまま残る。
3. 内部の読戻し（互換性）。`FusedReader.read` は同一マスク、ポート別マスク、固定 raw 効果の三つの閉じ方を一つに融合した。全解決済み入力で従来段階の公開表示・ポート順・未返却の一致を証明。生の非正規化コードまで同じとは主張しない。八対照と追加の通常データ／多相 id の内部読戻しは維持した。注釈付き run は `fused_annotated_callback_preserves_the_actual_resume_and_all_arities` で実再開から全次数の比較を保持し、`the_actual_returned_annotated_scheme_exactly_distinguishes_identities_and_weights` で実スキームの零重み・同一 ID の境界を確認。注釈なしの改変 AST は独立にも型付け不能で実読戻しなし。
4. I-147 外側の接続（未固定の pilot）。`ResumePilot.start` が実際に返す保留を `resume` が受け取り、既存の独立な構文ガードを満たすときだけ同じ fused 公開検査から scheme 一つを返す。DataSlice、宣言 ID が一致する send、注釈付き callback／同一マスクで任意の中心・結果の iff を証明。実返却を send、run、one、field、branchPair、recordChoice で確認。badCallee は独立な型付け不能証明を伴う実拒否。型付け可能な未対応入力は同じ実残余のまま。combinedDisplay／auditedDisplay／correlatedDisplay を無条件に呼ぶ経路はない。
5. I-147 §7。既存 `lean/AuditI146C699A.lean` に指示どおり一行の open を追加。discardedOpenCall / discardedBad の両 guard を含む10件、25件の公理照会が通過。

## 受け入れ条件と最初の残件

- I-146 §1: 注釈付き callback は内部読戻しと今回の実保留→実返却 pilot の両方で成立。作用を呼出し元 callback で行うことを除外条件にしていない。
- I-146 §2: 同一・異種マスクの有限 callback 木、および上記の固定 raw 効果合成で実 packet とチェック済み scheme の両方向を確認。任意の高階引数・任意のハンドラ合成や、未証明の構文については主張しない。
- I-146 §3: 指定八対照は分類器への期待型・solver 証人なしで同じ内部経路を通る。I-147 の**外側**はそのうち send と run が起動。both/echo/strip/strip2 と C693 捕捉 record、C692 の持ち出しは実内部読戻しがあるが、pilot の構文ゲートに未接続。ground polyId も同様。最初の残件は both の解決済み let/handler AST の構文証明書を接続すること。現状の実返却は `.deferred (original p)`。
- 外側、F′、(a)–(c) の名前・命題は今回固定していない。I-147 の指定は **C704 の終了までに同じ周で一度だけ固定**、C704 を固定周とするなら C706 が報告期限。任意の異種マスク合成や outward capture のために固定を延ばさない。便宜的な形状検出や無条件の旧入口は足さない。

## 検証と来歴

- Lean 4.35.0 固定、各新モジュールを `-j 1 --trust=0 -DwarningAsError=true`。更新した補助監査を含む 13 本・152 件の公理照会と、全42 新モジュールを読み込む独立コンシューマー、監督の関連負例（下記の抜粋）の再実行が終了 0。許容標準公理だけ。全体 Lake build、全ゲート、Rust 実行は監督側／未実施。
- コミットごとに親・tree・内容を読み戻し、最後の公開コードで 63 ファイルの blob を再照合した。C702 から変えた既存ファイルはルート import の追記、ハートビート、I-147 指定の旧補助監査一行だけ。spec、main、integration ブランチ、凍結入口には書いていない。開始直後に容量が逼迫し、同一と検証済みの olean の重複を除いて進行。封印直前の空き 9.8M。使用枠残量は不明。
- Yulang2: work/dots-audit の 55574b6052ef1534fd0fc36d6d3617ebede59a0e を固定し、record rest/copy の記録と y2-claims-effects-extra-cycle-3 の C3-EFF-RES-01 / C3-EFF-ARM-01、および旧実行ログを確認。別 family の残余や arm 効果を保持する対照は今回の原則と整合する。今回の callback/混合例を Y2 実機で新規実行したわけではなく、F1 の挿入や旧言語からの一般移行を主張しない。

[検証記録](c703/verification.md) · [C704 に渡す接続点](c703/next.md)
