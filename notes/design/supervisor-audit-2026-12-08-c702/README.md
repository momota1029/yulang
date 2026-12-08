# C698–C702 独立監査 — I-146 の共通読戻しと I-147 の固定条件

監査日 2026-12-08。監督指示は `integration/m1-final` の `b228e55bd25be919d3370601ae44842981ff00a5`。実装と周報は detached worktree の `43159730cc05fa2db26ec9464b8255ec4ee6ec10` で確認した。前回監査と同じく、構文で判定する断片の内側を閉じ、型付け可能な断片外の入力を残余つきで保留し、表面型言語と公開 scheme の構文を維持するという owner 決定 A を前提とする。 [I-145][i145] · [I-146][i146] · [C696–C697 監査](../supervisor-audit-2026-12-08-c697/README.md)

## 判定

| 項目 | 判定 | 根拠 |
| --- | --- | --- |
| 1. 読戻しの負例 | Partial | 新規3例はいずれも列挙した現行候補で未選出、かつ全結果で型付け不能。旧 `combinedDisplay` はその一つを返し、`auditedDisplay` は C699 の不正インスタンスを今も返す。 [Negative.lean](Negative.lean) |
| 2. 入力の独立性 | Pass | 実入口は解決済み AST と宣言から候補を構築する。走査中の方針・ledger と、テスト側の期待コードを区別した。 [C698][closure] · [C699][unified] · [C700][wide] · [C701][retained] · [C702][guard] |
| 3. I-146 §3 と外側入口 | Fail | §3 に明記された8件の共通読戻しは達成。13正例を返す内部経路もある。実拒否・実保留からの再開を含む `knownSlices` の試行は正例6件を返し、7件を保留する。14件を扱う外側入口は未成立。 [対照表](#対照と実返却) |
| 4. 一般性 | Partial | 直接の読戻し入口28本、層構成の実行12通り。data、幅条件、有限の呼出し木などは合成的だが、各証明の対象文法と入口は分かれている。 [軌跡](#軌跡と範囲) |
| 5. 固定前の条件 | Partial | callback と共通内部読戻しは揃った。独立な `F′` の規則と、必須対照を通す外側入口、その実保留・再開・拒否を接続してから一度だけ固定する。一般証明の残りは固定後の期限で報告できる。 [I-147 案](#i-147-の提案) |
| 6. 厳格再演と公理 | Partial | 5周の中核監査は通過。新規監査全59本中58本通過、C699 の補助監査1本で未解決名が2件。通ったファイルと名前を補った scratch 再演の公理は許容範囲。 [再現](#再現) |

## 公開型と行減算

注釈付き `run` の公開型は `(() -> ['a, stop] ()) -> ['a] ()`。反変位置の `[stop]` は捕捉の許可であり、入力行に `stop` が必ず現れるという条件はない。同じ解決済み操作で全作用域座標の重みが 0 の occurrence を引く。入力と出力は同じ tail を共有し、見えない occurrence と別の操作は残る。公開型文字列の規範は仕様にあり、監査したのは名前解決済み `explicitStop` と scheme の意味である。 [spec §5.4–5.5][effects] · [spec §10.26.5][core] · [§7.4b](../../../spec/07-display.md#L117-L131)

- **I-146 §1 は達成。** `.only [71]` の `explicitStop` は `CandidateF` に入り、`ActionScope.Proposed` を適用していない。`.only []` の改変は公開読戻しに達せず、全中心と全結果で独立な型付けがない。最終 `F′` の定義は未固定。 [注釈と所属・実保留][callback] · [許可を外した対照][noperm]
- **§2 は注釈対照と同一マスクの範囲で達成。** `Shared.Name` は visible head と従来の operation head を区別する。`checked_contract`、`shared_tail_exact`、`callback_real_resume_still_matches` は checker の意味保存、全行での共有 tail、元の実保留と再開 plan の全中心・値型・行での両方向をそれぞれ確認する。C701 では、同じ解決済み操作を捕捉する任意の有限 callback 積に拡張した。異なる捕捉マスクの一般合成は未証明であり、固定時の断片に含める場合に対応が要る。 [checker][checked] · [行の補題][tail] · [実保留][c700view] · [有限 callback][trace]
- **§3 の指定8件は共通の内部読戻しに接続済み。** C699 の `all_eight_automatic_and_exact` と C700 の `eight_examples_currently_through_common_check` は、同じ入口で実 AST の返却と宣言的な全結果を比較する。§4 の外側の入口には、型付けを決定できない場合の実保留と再開、証明つきの拒否も要る。 [C699][c699exact] · [C700][c700view] · [I-146 §2–4][i146]

## 負例と読戻しの入力

[独立の負例](Negative.lean) では、三つの入力について (1) 読戻しが `none`、(2) 任意の結果について `¬ Declarative i out` を別々に検査した。検査したground 側の入口は `auditedDisplay`、`unifiedDisplay`、`dataFirst`、`preview`、`retainedDisplay`、`positiveReadback`、`signedReadback`、`Joint.display`、`Guard.display`、`compoundDisplay`。閉じた後二例は family 側の `presentation`、`repairedReadback`、`afterWidthReadback` に同じ AST を渡した。 [Negative.lean](Negative.lean)

| 独立負例 | 型がない理由 | `advance knownSlices` の実結果 |
| --- | --- | --- |
| `monoFieldCalls` | 宣言済みの単相引数 `f : Bool → Unit` を record field `{g: f}.g` 経由で `true` と `1` に適用。field の最小型は同じ単相矢印であり、二番目の適用に必要な `Int <: Bool` は成立しない。 | `.deferred` |
| `unusedBadClosure` | `λf. let bad = λx. {k: true x}.k in f ()`。宣言的な let の値右辺にも型付けが必要で、`true x` に型がない。 | `.rejected` |
| `illTypedBranch` | `λf. if true then f () else () 1`。条件がリテラルでも両枝に型付けが必要で、Unit を callee とする適用に型がない。 | `.rejected` |

**残っている不健全な入口。** 保存されている C698 の `combinedDisplay` は新しい `unusedBadClosure` にも scheme を返す（`oldCombinedEmitsUnusedBadClosure`）。これは C698 の `original_closure_drop_was_unsound` の別 AST での再現で、閉包 ledger を使う `auditedDisplay` では未選出になる。一方、その `auditedDisplay` は C699 の単相引数の反例 `λg. ((λf. (f 1, f true)) (λx. x), g ())` から、古い `correlatedDisplay` と同じ無効な draft を出す。独立に `oldAuditedEmitsUntypableInstance` を証明し、後継 `unifiedDisplay` の `none` も再確認した。この式にはより広い型があり、反証したのは内側の組を `(Int, Bool)` とする精密なインスタンスである。固定候補の fallback からこの二つの入口を外す根拠になる。 [C698 反例][drop] · [C699 反例][mono] · [独立再現](Negative.lean)

`monoFieldCalls` の結果は拒否証明の限界も示す。`invalid_sound` はリテラルの誤用や許可違反などを伝播させる十分条件であり、既知の矢印の引数包含を一般に否定する判定を含まない。(c) は実拒否についての健全性を要求するため、この例の保留と両立する。 [独立な否定証明][invalid] · [実拒否の健全性][c700calculus]

`auditedDisplay : Program s n → Option (Readback (Port n))` と `unifiedDisplay` は、AST、解決済み宣言、宣言された文脈から draft を構築して `checked` に渡す。C700 の `Wide.walk` は内部の構造包含判定と走査中の環境を受け取る。`structuralGate` はその場で生成したコードに適用する固定の述語である。C701 の `Walk.walk`、`Joint.traverse`、C702 の `Guard.traverse`、`Compound.traverseWith` が受け取る走査方針・ledger・所有者は入口の中で選択または生成する。C702 の `repairedReadback` と `afterWidthReadback` の入口引数は宣言表と AST であり、幅需要は訪問で発行される。fixture の期待型、求解済み割当て、公開 scheme はこの実行境界にない。 [C698][closure] · [C699][unified] · [C700][wide] · [C701][retained] · [C702 guard][guard] · [C702 record][record]

証明側の `readbackCode`・`existingDraft`・形状を表す `Trace` や `Tree` は、実走査の結果を比較するために使う。C700 の `advance` は `Outcome i` を取る再開部品で、返却済みの入力をそのまま通す。したがって裸の `advance` に外部から渡した `.returned` は自動読戻しの証拠にできない。被覆表では一貫して `advance L i (prepare i)` を実行した。既存 family 入口の `start` と `run` から得た packet との比較は、別途 `callback_real_resume_still_matches` 等で見る。 [再開][advance] · [guard 比較][guardmodels] · [record 比較][recordmodels] · [実保留][c700view]

## 対照と実返却

I-145 の13件は C696 の `stated_candidates` の列挙に従う。`echo` が通常の第一階の継続呼び出しも兼ねる。`badCallee` は同じ13件に含まれる負例。C685・C686・C694・C695 の表現上の境界は断片を絞る対照として別に参照する。最後に I-146 の `run` を加えた。 [所属一覧][members] · [前回監査の対照](../supervisor-audit-2026-12-08-c697/README.md#L44-L62) · [Coverage.lean](Coverage.lean)

`escape` は C692 の多相 `id` の持ち出し、`record` は C693 の捕捉 record ラムダ、`choice` は `recordChoice`、`bad` は `badCallee`。✓ は内部で検査済み scheme を得たか、層の実行で `.returned` を得たことを示す。· は内部の `none` または層の `.deferred`、R は独立な証明つきの `.rejected`、— は別の入力種別。表は実行の観測結果で、成功セルの全モデル同値は各定理で確認する。 [Coverage.lean](Coverage.lean)

| 周・経路 | `echo` | `send` | `strip` | `strip2` | `both` | `one` | `field` | `branchPair` | `polyId` | `escape` | `record` | `choice` | `bad` | `run` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `C698 presentation` | — | ✓ | — | — | — | — | — | — | — | ✓ | ✓ | — | — | ✓ |
| `C698 programDisplay` | ✓ | ✓ | ✓ | ✓ | · | · | ✓ | ✓ | · | ✓ | ✓ | · | · | ✓ |
| `C698 combinedDisplay` | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✓ | ✓ | · | ✓ | ✓ | · | · | ✓ |
| `C698 auditedDisplay` | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✓ | ✓ | · | ✓ | ✓ | · | · | ✓ |
| `C699 continuationDisplay` | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✓ | ✓ | · | ✓ | ✓ | · | · | ✓ |
| `C699 correlatedDisplay` | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✓ | ✓ | · | ✓ | ✓ | · | · | ✓ |
| `C699 restrictedDisplay` | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✓ | ✓ | · | ✓ | ✓ | · | · | ✓ |
| `C699 normalizedDisplay` | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✓ | ✓ | · | ✓ | ✓ | · | · | ✓ |
| `C699 seedDisplay` | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✓ | ✓ | · | ✓ | ✓ | · | · | ✓ |
| `C699 covariantDisplay` | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✓ | ✓ | · | ✓ | ✓ | · | · | ✓ |
| `C699 ScalarLambda.display` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✓ | ✓ | · | · | ✓ |
| `C699 unifiedDisplay` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | · | · | ✓ |
| `C700 BoolLedger.display` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✓ |
| `C700 constrainedDisplay` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✓ |
| `C700 productDisplay` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✓ |
| `C700 Wide.display` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✓ |
| `C700 dataReadback` | · | — | · | · | · | ✓ | ✓ | ✓ | · | — | — | ✓ | · | — |
| `C700 dataFirst` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✓ |
| `C700 trialDisplay` | · | · | · | · | ✓ | · | · | · | · | · | · | · | · | · |
| `C700 assembled dataLayer` | · | · | · | · | · | ✓ | ✓ | ✓ | · | · | · | ✓ | R | · |
| `C700 advance dataLayer` | · | · | · | · | · | ✓ | ✓ | ✓ | · | · | · | ✓ | R | · |
| `C701 retainedDisplay` | · | — | · | · | ✓ | · | · | · | · | — | — | · | · | — |
| `C701 preview` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✓ |
| `C701 positiveReadback` | · | — | · | · | ✓ | · | · | · | · | — | — | · | · | — |
| `C701 signedReadback` | · | — | · | · | ✓ | · | · | · | · | — | — | · | · | — |
| `C701 Joint.display` | · | — | · | · | ✓ | · | · | · | · | — | — | · | · | — |
| `C701 advance treeLayer` | · | · | · | · | · | · | · | · | · | · | · | · | R | · |
| `C701 advance dataAndSelf` | · | · | · | · | · | ✓ | ✓ | ✓ | · | · | · | ✓ | R | · |
| `C701 advance familyLayer` | · | · | · | · | · | · | · | · | · | · | · | · | R | · |
| `C701 advance certifiedSlices` | · | · | · | · | · | ✓ | ✓ | ✓ | · | · | · | ✓ | R | · |
| `C701 advance expandedSlices` | · | · | · | · | · | ✓ | ✓ | ✓ | · | · | · | ✓ | R | ✓ |
| `C701 advance richerFamilySlices` | · | ✓ | · | · | · | ✓ | ✓ | ✓ | · | · | · | ✓ | R | ✓ |
| `C701 advance positiveLayer` | · | · | · | · | · | · | · | · | · | · | · | · | R | · |
| `C701 advance checkedSubfragments` | · | ✓ | · | · | · | ✓ | ✓ | ✓ | · | · | · | ✓ | R | ✓ |
| `C701 advance higherPayloadLayer` | · | · | · | · | · | · | · | · | · | · | · | · | R | · |
| `C701 advance knownSlices` | · | ✓ | · | · | · | ✓ | ✓ | ✓ | · | · | · | ✓ | R | ✓ |
| `C702 Guard.display` | · | — | · | · | ✓ | · | · | · | · | — | — | · | · | — |
| `C702 compoundDisplay` | · | — | · | · | ✓ | · | · | · | · | — | — | · | · | — |
| `C702 repairedReadback` | — | ✓ | — | — | — | — | — | — | — | · | · | — | — | · |
| `C702 afterWidthReadback` | — | ✓ | — | — | — | — | — | — | — | ✓ | ✓ | — | — | · |

- **内部の共通経路はある。** C698 の `auditedDisplay` は I-146 §3 の8件に加えて `field` と `branchPair` を表示する。C699 の `unifiedDisplay` では `recordChoice` が未選出になる。C700 の `dataFirst` と C701 の `preview` は13正例全部を表示し、負例は `none`。C700 は指定8件の全結果比較を保存し、`DataSlice` の四対照にも全域性と全結果一致の定理がある。 [C700 の比較][c700view] · [DataSlice][dataslice] · [Coverage.lean](Coverage.lean)
- **一つの外側の経路は未成立。** `advance knownSlices i (prepare i)` は負例を拒否し、正例6件を返す。`echo`、`strip`、`strip2`、`both`、`polyId`、C692 の持ち出し、C693 の捕捉 record の残余はそのまま残る。C702 の `afterWidthReadback` でも C692/C693 の実 AST は表示に達するが、`knownSlices` に接続されていない。C702 の guard の入口も別である。I-146 の外側入口および (a)–(c) の固定は0回。 [層の合成][c700calculus] · [C701 の層][c701slices] · [C702 §3][c702report] · [Coverage.lean](Coverage.lean)

## 軌跡と範囲

外から試せる読戻しは **28 本**（C698 4、C699 8、C700 7、C701 5、C702 4）。さらに `assembled` と `advance` による層構成を12通り実行した。層の選択肢は表に併記した。新しい走査を数えるときは、同じ走査を呼ぶ入口、保留・再開の組合せ、テスト用のコード生成を区別する。5周の新規 `lean/Yulang/` モジュールは 240 本で、入口の数とは一致しない。 [C698][c698report] · [C699][c699report] · [C700][c700report] · [C701][c701report] · [C702][c702report] · [Coverage.lean](Coverage.lean)

| 周 | 走査・入口の実装 | 構成範囲 |
| --- | --- | --- |
| C698 | `Assembly.compile` / `close` と `ordinaryDraft` / `portDraft` / `selectedDraft`。 `Ground.compile` / `draft`。 `Higher.evaluate` / `reify` と `HigherChecked.evaluate` / `reify`。実行入口は表の `presentation`、`programDisplay`、`combinedDisplay`、`auditedDisplay`。 | AST の構成子から行・呼出しを作る。ground の宣言・data と family の port では環境が異なる。共有 tail の group は同一マスクのポートを閉じる。 |
| C699 | `Local.Higher`、`Monomorphic.Run`、`Seed`、`Seed.Covariant` の `evaluate` / `reify` と各 `draftWith`。 `correlatedDraft`、`normalizedDraft`、`withScalarAbstraction`、`closedDraft` / `unifiedDraft` は前後の処理を選ぶ。8入口は表のとおり。 | 字句環境、単相引数と値 let、閉包要請の保存は再利用できる規則。相関を保つ各 closer の成功範囲は異なり、古い `correlatedDisplay` には精密解の反例が残る。 |
| C700 | `BoolLedger.walk`、`boolDraft` / `walkDraft`、`Wide.walk` / `scalarDraft`。 `Profile.layout` / `sourceProfile` と `NoType.invalid` は構文検査。 `productDraft` と `trialDraft` は既存の字句走査に closer を渡す。 `dataFirst` までの7入口と `assembled` / `prepare` / `advance`。 | Bool 要請、部分型包含、data の全域性、独立な失敗証明は合成的。`DataSlice` の全域性を `Wide.display` の全入力に一般化する根拠はない。 |
| C701 | `Walk.scan` / `materialize` / `walk` と `Joint.scan` / `materialize` / `traverse`。 `retainedDraft`、`positiveTrial`、`signedDraft` は構文から生成する。層の入口では `FamilyData.parse`、`Callback.parse` / `membership`、`Send.alignmentTest`、`TreeModel` の構文検査、`Covariant.Data.parseArgument`、`Signed.Higher.scanSource` を使う。 | 任意の有限自己呼出し木、正の組・variant の引数、限定された高階 payload、同一マスクの callback 積などの族。callback と高階 root の選択は限定文法を明示する。 |
| C702 | `Guard.scan` / `materialize` / `traverse` と `Compound.scanWith` / `materializeWith` / `traverseWith`。 record は既存 visitor と `Records.Policy.visitWith`、`repairedDraft`、`afterWidthDraft`。 `existingDraft` は走査済み packet の比較用。 | 計算 guard の Bool 条件は発行済み番号の所有を使い、row をそのまま保存する。幅検査の恒真条件を閉包前に消去する一般則と、単一多相 record ラムダの有限使用木の定理がある。任意の捕捉・複数 let を合成する一般則は確認できない。 |

いずれの新規経路も対照の具体的な期待型を入力にしない。個々の規則が合成的でも、入口の全域性には対象構文を独立に与え、その文法の全項に対する成功と意味保存が要る。とくに `old_collector_fails_on_the_real_bound_tail` は後段の欄に仮引数を持つ二欄レコードの旧停止を示し、C702 はこの幅条件を直した。先に保存した多相識別子を欄の中で呼ぶ追加対照は C702 の新 visitor で表示まで進むが、その全モデル同値は未証明である。 [旧失敗][width] · [幅の方針切替][recordwidth] · [有限 use tree][recordmodels] · [C702 引継ぎ][c702next]

## 再現

Lean 4.35.0（`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`）。C697 の終端 `7b91faa53` から C698 `3e103f1e5`、C699 `03170f394`、C700 `c8d9323c8`、C701 `0944056f1`、C702 `43159730c` まで、新規の `lean/Audit/` と `lean/Audit*.lean` を各周差分で列挙した。固定した C702 worktree のソースから import 依存 1,168 本を scratch に構築し、監査本体を一つずつ同じ厳格フラグで実行した。独立した import の構築は最大4本並行、個々の Lean は1スレッド。以下は監査ファイルを直接実行したコマンドの形で、`audit_objects` は依存のビルド先。依存のビルドにも同じフラグと `-o` を使用した。

```bash
LEAN_PATH="$audit_objects" LEAN_NUM_THREADS=1 \
  elan run leanprover/lean4:v4.35.0 lean -j 1 --trust=0 -DwarningAsError=true \
  "$dots/lean/Audit/I146C698Core.lean"
```

| 周 | 中核監査 | 周の監査ファイル | 通過ファイルの公理照会 | 通過ファイルの `#guard` |
| --- | --- | ---: | ---: | ---: |
| C698 | `Audit/I146C698Core.lean` | 11/11 | 302 | 35 |
| C699 | `Audit/I146C699Core.lean` | 11/12 | 203 | 10 |
| C700 | `Audit/I146C700Core.lean` | 11/11 | 162 | 0 |
| C701 | `Audit/I146C701Core.lean` | 13/13 | 214 | 0 |
| C702 | `Audit/I146C702Core.lean` と追加11本 | 12/12 | 121 | 0 |
| 独立プローブ | `Negative.lean`・`Coverage.lean` | 2/2 | 5 | 12 |

監査58本の計1,002照会と独立プローブ5照会で現れた公理は `propext`・`Classical.choice`・`Quot.sound` のみ。元の監査は C699 の失敗を含むため全体で非ゼロ終了、独立プローブは終了コード 0。

**再現した検証上の欠陥。** `AuditI146C699A.lean:32–33` の `discardedOpenCall` と `discardedBad` は `Yulang.I146.C698.Shared.Assembly` にあり、監査側の `open` から外れている。C699 終端と C702 先端で当該ファイルと定義元の差分はなかった。scratch コピーに `open Yulang.I146.C698.Shared.Assembly (discardedOpenCall discardedBad)` を一行追加すると同じ厳格コマンドで終了コード 0、25公理照会と10 guard が通過した。表は公開ソースの結果を示す。 [該当行][c699audit]

検証範囲は上記の focused import・監査・独立プローブ、差分と参照の確認まで。全 Lake build、Rust、表面の注釈から resolved AST への elaboration、公開型の標準文字列、未固定の (a)–(c) の一般証明は未検証。

## I-147 の提案

1. **C704 の終了を固定期限とする。** C703 は入出力と実保留の受け渡しの接続に使う。C704 終了までに、新しい名前で一つの入口と (a)–(c) を同じ周に一度だけ固定する。固定周を第1周とし、第3周に成否を報告する。C704 固定なら C706 が証明の報告期限となる。固定前の必要条件が C704 に間に合わなければ、期限未達と、最初に残った接続、対象 AST、実返却を記録する。期限を延ばして新しい走査を増やし続ける理由にはしない。 [I-146 §4・§6][i146]
2. **固定時に単一の外側入口を実装しておく。** 解決済み AST から開始し、自分が実際に返した残余で再開し、同じ公開検査を経て `.returned`・`.deferred`・`.rejected` のいずれかを返す。一つの checker だけでは外側入口の代わりにならない。構成子ごとの走査と、構文で選択される証明済みの部品は内部で共有できる。まず実 AST の八対照を既存の共通経路から接続し、通常 data と値 let 多相の対照、および証明つきの `badCallee` 拒否まで同じ入口で走らせる。古い試作の候補を無条件の fallback にしない。 [共通読戻し][c700view] · [実保留の合成][advance] · [I-145 §2–4][i145]
3. **固定時の `F′` はその入口で扱う、構文から独立に判定できる範囲に絞る。** I-145 と I-146 の必須対照を保ち、とくに `run` を含める。通常 data では `DataSlice`、family では既存の解決済み宣言同一性を使う規則を土台にできる。型がある `both`・`echo`・`strip`・`strip2`・捕捉 record・多相の持ち出しについても、fixture 名や成功判定に依存せず所属理由を書ける粒度まで絞る。旧 `CandidateF` 全体、異なるマスクの一般合成、任意の高階式や C702 の追加対照をすべて含める条件は設けない。 [I-145 §1][i145] · [DataSlice][dataslice] · [C702 の境界][c702next]
4. **固定前に式と量化子を確認し、証明は固定後の報告に載せる。** (a) は `F′` 上での任意の許容入力・中心割当て・値型・行について、独立の `Typing` と返却済みの代替の具体化・subsumption との同値。(b) は型付け可能な各 `F′` 入力について、全宣言的結果を覆う一つの実返却 scheme。(c) は `F′` 所属を前提にせず、全許容入力で実拒否したとき全宣言結果が存在しないこと。固定前には、前提が結果を持ち込まないこと、必須対照の所属と実返却、残余の同値をモデル集合で述べることを確かめる。一般証明の完了は固定の条件にせず、第3周で各命題の成否と最初に残る義務を報告する。反証が出た場合は同じ命題を保持し、Lean の反例を添える。 [I-145 §2・§5][i145] · [spec §10.26.5][core]
5. **断片外の型付け可能な例は実残余を保留し、残る義務として記録する。** 例えば C702 が比較した「先に保存した多相関数を後続の record ラムダの欄から呼ぶ」一般形では、C693 の必須対照を既存の共通読戻しで維持することと、C702 の幅修復 walker に一般化することを区別する。後者の全モデル同値は、固定時の構文に入れなければ固定後に回せる。保留は型付け可能性を否定しない。 [C702 引継ぎ][c702next] · [実保留の保存][advance]

**owner 質問なし。** callback の可視性、公開 scheme の構文、保留・再開と subsumption の意味は既存仕様で決まっている。今回の提案は実装と証明の対象範囲、および報告期限を定める。 [spec §5.4–5.5][effects] · [spec §10.26.5][core]

[i145]: ../../plan/dots-inbox.md#L1838-L1864
[i146]: ../../plan/dots-inbox.md#L1866-L1893
[effects]: ../../../spec/05-effects.md#L85-L142
[core]: ../../../spec/10-inference-core.md#L921-L979

[callback]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146AnnotatedCallbackASTC698.lean#L24-L59
[noperm]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146ActualCallbackFullC698.lean#L47-L58
[checked]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146CheckedHeadTailC698.lean#L20-L47
[tail]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146SharedTailC698.lean#L59-L92
[c700view]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146C700Conformance.lean#L50-L70
[trace]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146SharedCallbackReadbackC701.lean#L145
[c699exact]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146SectionThreeExactC699.lean#L79
[closure]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146CheckedClosureLedgerC698.lean#L109-L133
[unified]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146ClosedHigherEntryC699.lean#L22-L38
[wide]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146WideScalarC700.lean#L18-L38
[retained]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146RetainedCallWalkC701.lean#L99-L132
[guard]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146CompoundGuardWalkC702.lean#L114-L133
[record]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146RecordEscapePublicC702.lean#L28-L37
[advance]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146ActualResidualCompositionC700.lean#L19-L78
[guardmodels]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146GuardLedgerActualC702.lean#L83
[recordmodels]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146RecordEscapeTreePublicC702.lean#L109
[members]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I145InternalReceiptC696.lean#L58-L80
[dataslice]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146ScalarProfileReadbackC700.lean#L68-L99
[c702next]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/notes/handoff/c702/next.md#L28-L48
[drop]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146ClosureLedgerComparisonsC698.lean#L24-L35
[mono]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146MonomorphicArgumentCounterexampleC699.lean#L90-L115
[invalid]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146NegativeCertificateC700.lean#L25-L107
[c701slices]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146HigherPayloadLayerC701.lean#L112-L124
[c700calculus]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146CertifiedLayerAlgebraC700.lean#L75-L128
[width]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146OpenRecordSpineC702.lean#L149
[c702report]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/notes/handoff/dots-cycle-702.md
[scope701]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/notes/handoff/c701/scope.md
[recordwidth]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/Yulang/I146RecordWidthVisitPolicyC702.lean#L19
[c700report]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/notes/handoff/dots-cycle-700.md
[c698report]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/notes/handoff/dots-cycle-698.md
[c699report]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/notes/handoff/dots-cycle-699.md
[c701report]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/notes/handoff/dots-cycle-701.md
[c699audit]: https://github.com/momota1029/yulang/blob/43159730cc05fa2db26ec9464b8255ec4ee6ec10/lean/AuditI146C699A.lean#L32-L33
