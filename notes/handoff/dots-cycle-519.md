# Yulang C519 — 非一点の元入力で、署名付き選択から元の書き込みへ

**G08 は部分達成。閉じた行は 0。** 旧 G05 が扱えなかった、下端・中心・上端の元の名前が別々の入力を、その三座標を変えずに読む別の入口を作った。既存の raw K2、符号付き visit の意味、候補の順番を変えずに、非一点の実例で候補列の合成と元の where／関連型書き込みまで検証した。旧入口が失敗したときの自動再試行ではない。

## 検証した範囲

1. **元引数と位置（健全性・完全性、既存 source scope に対して）。** `every_independent_original_open_start_reads_back_without_changing_its_three_coordinates519`：任意の型付き元候補につき、同じ可視位置・宣言・物理 ordinal、全引数の元の順、元の三座標を保つ。下端を既存構造観測へつなぎ、中心と上端を上書きしない。実 (10,11,12) の読取り成功と、物理 alias や payload を下端にすり替えると失敗することを確認。旧入口は同じ非一点入力を受理しない。
2. **有限の符号付き visit と全候補列（相対的な iff）。** `computed_open_key_plan_covers_iff_the_independent_original_trails_at_all_actual_arguments519` は、計算済み ordered key の所属と、全実引数中のどれか一つからの、独立に許可された元 trail の存在を同値にする。 `the_open_signed_roster_is_exact_for_every_independent_original_return519` は、許可 Bool が実 raw ordinal の独立した権限を正確に判定し、receipt の読みが成功すれば、全可視セルの各 bit が「その元セルの許可された実 trail の終点が戻る」ことと同値。候補列全体、root 諸位置、prefix の順・節・source owner を照合。真の必要 visit があれば選択はできない。元の raw K2 veto と旧 `gate485` の順位はそのまま。
3. **生成と旧一点範囲（相対完全性）。** 完全な元引数 start と旧 guard を持つ nonempty roots を与えると、有限 receipt を作れて全候補の符号を読み戻せる。任意に作れた receipt は、同一の authority と scope に対して再検査が通る（`any_computed_open_receipt_rechecks_all_original_roots_and_candidate_signs519`）。別の有効な receipt でも符号は同じ。実一点入力では全候補 compiler の結果が旧版と同じ。新旧双方で検証できた場合に、各 bit と優先順位の結果が一致する（`successful_open_and_original_signed_point_rosters_have_identical_bits_and_priority519`）。さらに旧の任意の有効な非空一点 receipt から、符号と優先順位を変えない新 receipt を構成できる。実一点 positive は同じ numeric receipt が両入口を通った。
4. **実混合例と戻りの対照。** 非一点の同じ需要に whole-plain 宣言81（可視0/raw1）と既存構造宣言86（可視1/raw2）が両方当たる。旧構造側には実タグの proper visit 一件、plain には分割した腕への proper visit なし。構造側の数値権限は、生成済み receipt と独立に型付けされた元 Hop の raw slot と exact key に一致する。符号は raw [1,2] の順にともに false、独立した二つの正候補のどちらも選ばない。両候補を支える実適合モデルが存在する。候補行を省略、入替え、可視 index をすり替え、発行元を誤る、要求された root guard を消すと失敗。別の対照例では元の下端の観測と raw K2 guard はともに safe だが、実子で戻りが発生し、元の visit を許可すると旧順位どおり `.recursive [0]`。実際の独立した権限を広げた場合、同じ元可視セルの true を消せないことも証明した。許可を与えない実対照は、与えるべき権限の完全性が別問題であることを示している。

   任意の有限 whole-plain の書かれた子は変数だけ。このため分割した腕に旧構造の proper Hop を作れず、全実候補・全引数が whole-plain のとき独立した signed return はない。完全な同一元 roster の有効な open receipt と旧 all-plain の明示入口は、同じ raw ordinal 列を保ち、同じ候補選択結果になる（`when_both_are_applicable_the_complete_all_plain_and_open_signed_routes_choose_the_same_cell519`）。入口を自動で切り替える規則は追加しない。
5. **where と関連型の書き込み（相対健全性と非空試験）。** `open_signed_report_has_its_exact_source_where_and_all_fixed_targets_in_postfits519` は、任意の今回の verifier が通した plain 選択報告に対して、既存 child catalogue の元子順・辞書と、同じ出力 index／literal target をもつ書込みを得る。元制約と全引数の意味、同じ行を適用した後の全適合モデルの target 意味を保持。実親81、元 [710]、実子82 [710,0]、元出力 index 0/target80 は、生成した非一点署名 receipt から通った。元 where 削除または片腕の書込みは通らない。中心は `exactEmpty | variant 99 str` の全合流値、下端や target の事前値ではない。実 postfit があり、適用前に可能な int target は同じ write の後に適合できない。

## 仕様と残り

spec §6.3、C443 G08、I-104。合流後の値を各 plain binder が丸ごと取る。whole-plain の腕を別候補、別 payload、または新しい必須 visit にしない。旧 Yulang2 の X5/X6 ログでは同等の構造 variant head が構文・lowering 段階を通っていないため、今回も旧実機との一致は主張しない。spec と実 Lean source/replay を照合。意味変更・質問ノートなし。使用量枠は不明。

この断片は独立した source ledger・checked declaration/guard・元候補 reader・子 catalogue に相対的。任意の request でそれら全てを作ること、未読 candidate の診断、nominal の任意形、兄弟の更新を安定させる全 driver は未証明。旧 G07 の名前つき残件もそのまま。全体 Lean、CI、Rust、性能測定は実施しない。

## 公開と機械検証

- 実開始 18:30:41 UTC、報告封印 2026-11-29T19:21:00.988Z。固定 integration/m1-final "33ecb111b792c9ab5475830b2dfc203251e80f49"、開始作業枝 "1528055a3557772250e5e5038fdc2c6afb2c6928"。常設指示 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-104 inbox 78bf97602f835ac34aca0f40b4e9120c2263552d。封印直前に再取得し、変更なし。
- 旧 G07 / 新 G07 / 残件の実 blob を読み戻し、順に d634582d5954faf69236e14b1df1ea2c2b2734c2 / bb65031226c7ce828ce6f0661d3f906717d4c229 / 7034ea952def2994e6c97639f32f627636ff5171 が一致。凍結 Audit と README、および spec は差分なし。
- 封印前 ee3faf60cfc50f341cdd6c9aafa7ee2e84fb5231 の正確な差分は 41 パス。新 Lean 本体 29、新監査 9、既存は umbrella の import 追記と heartbeat のみ。小分けを含むすべての新規ファイル、コードと監査の canonical Git blob を読み戻した。
- Lean 4.35.0。各公開 source と一致する別作業木で lean --trust=0 -DwarningAsError=true を使用、各組・集約は終了 0。専用監査の lake build --wfail 終了 0、10 jobs。公理照会 81 件は標準公理の範囲内。全体の Lake と tools/verify-lean.sh は常設の制限どおり未実行。
- 公開組（固定 commit / 公理数）:
  - start: 839f0a2a4d8190f2bc6b0be7f9682e7efacdbd51 / 7
  - paths: 115a595289e9cf9a0a612b3a6b1b5bd8059560c7 / 12
  - mixed: 346b9c606cb6a6536889fd31da2c6b8a2840bc3b / 15
  - valid: 437a5a49c03862df19e05cab7f09a1fd3da043a4 / 15
  - body: 403971306ba4890e30884f987db11a73e1b20d6d / 6
  - extra: 5229fcd4db512a0bd37b82a72253e02c9f53c319 / 9
  - plain: b7ce1c809fe3127b7015f6c2fc5717d5b6b5869e / 9
  - compat: defeb7ce8fae6ea87bad28ffb4525ee9194bc45e / 4
  - monotone: b2f9ca7db3ada6cf57aee82d802daf557a02456d / 4

### 公開した新規ファイル

- lean/Yulang/GeneralDeclarativeI65I74G08OpenArgumentStart519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenArgumentFixture519.lean
- lean/Audit/Cycle519G08OpenArgumentStart.lean
- notes/design/dots-cycle-519-g08-open-arg-scope.md
- lean/Yulang/GeneralDeclarativeI65I74G08OpenSignedPath519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenFootprint519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenFootprintFixture519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08CompileOpenRoster519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenPlanCoverage519.lean
- lean/Audit/Cycle519G08OpenSignedPaths.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenPreElection519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ComputeOpenReceipt519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenGeometryReplay519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenPlanRecheck519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ActualMixedOpenRoster519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenReceiptAdversarial519.lean
- lean/Audit/Cycle519G08MixedOpenRoster.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenRosterRecheck519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenTerminalMeaning519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenAuthorityMeaning519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenReceiptRoundtrip519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenPointCompatibility519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08MixedOpenModel519.lean
- lean/Audit/Cycle519G08OpenSignedRoundtrip.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenSignedBodyReport519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenSignedBodyFixture519.lean
- lean/Audit/Cycle519G08OpenSignedBody.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenFootprintExistence519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenReturningChildFixture519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenSignedPostfitFixture519.lean
- lean/Audit/Cycle519G08OpenExistenceAndPostfits.lean
- lean/Yulang/GeneralDeclarativeI65I74G08WholePlainNoProperHop519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08AllPlainOpenCompatibility519.lean
- lean/Audit/Cycle519G08WholePlainSourceBoundary.lean
- lean/Yulang/GeneralDeclarativeI65I74G08MixedOpenAuthorityFixture519.lean
- lean/Yulang/GeneralDeclarativeI65I74G08LiftOldPointReceipt519.lean
- lean/Audit/Cycle519G08OriginalAuthorityAndLift.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OpenAuthorityMonotone519.lean
- lean/Audit/Cycle519G08OpenAuthorityMonotone.lean
