# Cycle 521: I-105 · G08 を固定し、全体捕捉を元の引数・where・B6 に接続

今回は作業ブランチ `work/dots-main` のみに公開。最初の差分で C443 設計の G08 と spec §6.3 に基づく `G08Goal : Prop` と `SourceSupply521 : Prop` を固定し、その後はどちらの定義も変更していない。I-105 の指示に従い、**`G08Goal` 自体は定理や公理にしていない**。以下は固定した八節の個別証明であり、任意の元の選択・供給を含む完全な solver の証明ではない。

## 固定目標の対応

| 節 | 今回 Lean が示したもの | 既存結果との対応 |
| --- | --- | --- |
| 1・2 通常群の soundness / completeness | `the_finite_plain_clause_is_exact_for_the_fixed_independent_source_without_a_join_row521`。元の可視位置・raw 宣言・引数の位置、上下端の独立な出所、実中心の行、同じ捕捉座標を往復。合流済みの値に literal join 行を要求しない。 | C518 の全 plain、C519 の signed 非一点、C520 の guarded rival と paired path が、すでに受理した元の位置で同じ有限読取りを供給する。 |
| 3・4 承認済み native 群の soundness / completeness | `the_finite_nominal_clause_is_exact_for_the_fixed_independent_original_source521`。同じ unary covariant 名と異なる二つの書かれた binder のみ。三位置の authored view をそのまま読む。 | 既存 C518/C520 の承認済み point の報告を保持し、新たに `(22,20,23) → (61,10,62)` の非一点の真正 view を、対応する ordinary 行がなくても読めることを検査。 |
| 5・6 旧状態の全適合モデルでの意味 | `the_fixed_plain_meaning_holds_at_every_original_coordinate_in_every_old_fit521` と `the_fixed_nominal_meaning_uses_only_the_original_authored_view_in_every_old_fit521`。plain の各 binder は同じ三座標、nominal の各 binder は同じ中心のみ。 | C518–C520 の plain の報告に対応。native の B6 で元の binder ごとの異なる端を一点化しないことを、同じ実例で検査。 |
| 7・8 元の body・where・B6 と書込み後の全適合モデル | `every_fixed_plain_attachment_keeps_its_whole_named_inputs_and_the_original_where_and_B6_stream521`、`every_fixed_nominal_attachment_keeps_its_original_B6_stream_without_overwriting_its_prepared_ends521`。別に、二種類が混在できる全引数 tape と、元の型付き where/B6 の完全な数値再生を両方向で検証。 | C518 全 plain、C519 signed open、C520 outer/paired guarded の**元の成功報告**から構成的に replay。以前の選択判定や保留を置換しない。 |

健全性は受理から独立な元情報または全モデルの意味を取り出す向き、完全性は独立な元情報から有限証拠を再生する向き。G08 は型推論全体の主型性を扱わない。

## I-105 の供給と G07

`SourceSupply521 := SourceSupply507 ∧ G07OriginalSplitSourceProducer517`。元の `SourceSupply507` も再固定した `G07Goal515` も変更なし。`the_frozen_G07_is_closed_conditional_on_the_new_supply521` は新しい供給を仮定したまま、第二成分から旧目標を導く。追加成分の**非空の局所具体化**では、同じ元の root と where 子を二つの実イベントから読み、選択欄と本体欄の別アドレスを保持。元の残余の報告を再生し、書込み前に通る str のターゲットが同じ literal B6 の適用後には通らず、int で実際に postfit が存在することを示した。これは任意の問題に対する供給命題そのものの証明ではない。

## 真正な例と境界

- **通常群**: 三つの書かれた binder が同じ非 int の合流値（str と tag 99 を含む）を `(30,31,32)` で捕捉。一つも arm に分け直さない。literal join 行がなく、中心の行が release 前の owner にあっても、独立に正当化した上下端で exact に読める。片端が欠ける、端・origin が違う、余分な整数がある場合は拒む。元の where 子 `[710,0]`、raw 宣言 1、出力 0/target 80 を保持。
- **混在**: 同じ実宣言 91 の第0引数が通常、第1引数が native。後者は元の観測 `(22,20,23) → (61,70,62)`、二 binder の元の準備範囲 `(61,70,62)` と `(63,70,64)`、中心 70 をそのまま読む。where 子は実宣言 82。B6 は `0→80` に plain の union、`1→81` に native の bool を書く。逆順・不足・where の欠落・prepared ends のすり替えを拒否。二つの出力を別の値で満たす同一 postfit を実構成。元の二出力はいずれも書込み前に拘束されない。
- **真正な負の根拠**: 同じ可視位置・raw 宣言・引数位置の guard 済み衝突は、合流行を要求しない通常群にも、承認済み native にも重ならない。別引数の衝突、単なる未観測、I-103 で保留する旧 native 候補から拒否を作らない。同じ実引数を両レーンに読み替えることもできない。
- **書込みの前後**: 作った typed 行を retained に足しても、既存のソース照合の存在や各引数の意味は変わらない。元の body/where の exact 行は同じ順序で残る。出力が満たすべき型は、その行を適用した後の全モデルにのみ課す（I-104）。通常/非一点 native のどちらでも、新しい write を元の入力観測として使わない。

- **原文の重複**: 同じ binder が三回書かれても正規化は一回に縮約し、同じ捕捉値を三出現すべてで読み戻す。原文の出現数だけを書き換えた報告は拒む。

- **raw K2**: 元の許可済み行を変えず、未解放の戻り辺を一つ足して本物の raw 循環を作った例で、両数値経路が受理しないことを kernel で確認。

## 残る境界と次

元のソースから任意の actual candidate について完全な証拠を供給するところ、承認された形を超える native の扱い、動的な兄弟・候補の優先順位と全需要の分類は今回の結論ではない。positive-only の body adapter は**独立に与えた元のフレーム・元の where forest**だけを読む。拒否や保留で別経路へ再試行しない。G05/G09 の選択・診断を置き換えず、I-105 の期限までに残りを分離する。今回 G09 の実装は開始していない。

Yulang2: work/dots-audit `55574b6052ef1534fd0fc36d6d3617ebede59a0e` の `notes/audit/x-oracle.md`（blob `0d75bdb801151589d5aeef453fd6b7dfa414baec`）で X5/X6 の監査を読み直した。同型の構造 variant head は parse/lowering を通らないため、上の混在例を旧実機で再現したとは主張しない。C443、§6.3、I-103〜105、旧 Lean の source/atlas を比較対象とした。質問ノート、削除、Rust、CI、性能計測はなし。

## 公開と機械検証

- 実開始 20:30:00 UTC、報告封印 2026-11-29T21:20:17.462Z。固定 integration/m1-final "4dbb309232f7f022375d8bdc3aaddddfdd25859e"、開始作業枝 "99a76e03537ac40215ccb36b95a05eed43604f8a"。常設指示 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、封印時 I-105 inbox 62d4a601d5b31b66eb43737ad4f1b264d4bc4fc7。
- 旧 G07、残件、G08 目標および新旧の供給前提の実 blob を読み戻し、順に d634582d5954faf69236e14b1df1ea2c2b2734c2 / bb65031226c7ce828ce6f0661d3f906717d4c229 / 7034ea952def2994e6c97639f32f627636ff5171 / 7961d9bbbef8d467da8f0ff471fdddde4be1551a / a2264a66994637572e2fc202bf7e10b6664c808c / 7290f710f2416ae508f0dd10cb15f3147ffb13a8 が一致。凍結 Audit と README、および spec は差分なし。
- 封印前 fbce27a270ba94d7a8415a176b9f53061967585a の正確な差分は 37 パス。新 Lean 本体 24、新監査 10、既存は umbrella の import 追記と heartbeat のみ。小分けを含むすべての新規ファイル、コードと監査の canonical Git blob を読み戻した。
- Lean 4.35.0。各公開 source と一致する別作業木で lean --trust=0 -DwarningAsError=true を使用、各組・集約は終了 0。専用監査の lake build --wfail 終了 0、11 jobs。公理照会 76 件は標準公理の範囲内。全体の Lake と tools/verify-lean.sh は常設の制限どおり未実行。
- 公開組（固定 commit / 公理数）:
  - fixed: 2162daf211338fb1ea71a8e56c7482271103df39 / 5
  - supply: a74a5e17435424b722497525283b3e7fd21cc82b / 5
  - checks: 8d11a1be8a7b897e8720eb35abdc86321c9fbdb5 / 11
  - map: b021167ced9d55b5f9476ee1b91922fe9380b105 / 12
  - body: fd550b0819480529ffae0928023e3c913ac9b9a2 / 13
  - guard: f805da6504703b1c65a8f82b458290732d2fe70c / 4
  - mixed: 076410bf8266b9b535a64f668c764cf3b5574814 / 9
  - epoch: b625c83eb7f9d43e79bb3ceab617eb0bb37c34fb / 7
  - legacy: 51d7460b47294974b1faf42e5732de6037594431 / 9
  - repeated: 496b23c5fec3c69d04a083c59e72686c2bafa49d / 1

### 公開した新規ファイル

- lean/Yulang/GeneralDeclarativeI65I74SourceSupply521.lean
- lean/Yulang/GeneralDeclarativeI65I74G08FixedGoal521.lean
- lean/Audit/Cycle521I105FixedGoalAndSupply.lean
- notes/design/dots-cycle-521-i105-g08-fixed-goal.md
- lean/Yulang/GeneralDeclarativeI65I74G07ActualExpandedSupply521.lean
- lean/Audit/Cycle521I105NonemptyG07Supply.lean
- lean/Yulang/GeneralDeclarativeI65I74G08FinitePlain521.lean
- lean/Yulang/GeneralDeclarativeI65I74G08FiniteNominal521.lean
- lean/Yulang/GeneralDeclarativeI65I74G08FixedMeanings521.lean
- lean/Audit/Cycle521G08ExactFiniteClauses.lean
- lean/Yulang/GeneralDeclarativeI65I74G08PlainCoverageMap521.lean
- lean/Yulang/GeneralDeclarativeI65I74G08NominalCoverageMap521.lean
- lean/Yulang/GeneralDeclarativeI65I74G08NormalizedPlainFixture521.lean
- lean/Yulang/GeneralDeclarativeI65I74G08NonpointNominalFixture521.lean
- lean/Audit/Cycle521G08ExistingAndNewScope.lean
- lean/Yulang/GeneralDeclarativeI65I74G08AttachedFrozenPacket521.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OrderedFrozenGroups521.lean
- lean/Yulang/GeneralDeclarativeI65I74G08FrozenGroupBody521.lean
- lean/Yulang/GeneralDeclarativeI65I74G08NormalizedActualBody521.lean
- lean/Yulang/GeneralDeclarativeI65I74G08NormalizedPostfit521.lean
- lean/Yulang/GeneralDeclarativeI65I74G08NominalFrozenBodyFixture521.lean
- lean/Audit/Cycle521G08FrozenGroupBody.lean
- lean/Yulang/GeneralDeclarativeI65I74G08FixedGuardedBoundary521.lean
- lean/Audit/Cycle521G08FixedGuardedBoundary.lean
- lean/Yulang/GeneralDeclarativeI65I74G08MixedFrozenFixture521.lean
- lean/Yulang/GeneralDeclarativeI65I74G08MixedFrozenPostfit521.lean
- lean/Audit/Cycle521G08MixedFrozen.lean
- lean/Yulang/GeneralDeclarativeI65I74G08FrozenWriteEpoch521.lean
- lean/Yulang/GeneralDeclarativeI65I74G08FrozenLaneSeparation521.lean
- lean/Audit/Cycle521G08EpochAndSeparation.lean
- lean/Yulang/GeneralDeclarativeI65I74G08FrozenLegacyReplay521.lean
- lean/Yulang/GeneralDeclarativeI65I74G08FrozenRawK2521.lean
- lean/Audit/Cycle521G08LegacyReplayAndRawK2.lean
- lean/Yulang/GeneralDeclarativeI65I74G08RepeatedWrittenBinder521.lean
- lean/Audit/Cycle521G08RepeatedWrittenBinder.lean
