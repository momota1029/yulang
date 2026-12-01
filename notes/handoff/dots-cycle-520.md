# Yulang C520 — 非一点の混合候補列に、本物の不一致と元の書込みをつなぐ

**G08 は部分達成。閉じた行は 0。** 下端・中心・上端が (10,11,12) の同じ需要で、合流 payload を丸ごと取る plain 候補と、実際に型が合わない構造候補を同時に読む。外タグが違う例と、外タグが同じで内側だけ合わない例の両方で、元の全候補を通してから唯一の候補を選び、元の where と関連型書込みまで検証した。証拠が無い候補を落として選ぶことはしない。

## 証明したこと

- **元の候補と正の不一致（健全性・相対完全性）。** 実元セル (可視位置、raw ordinal、元宣言)、独立した ledger と旧 K2／符号付き根の幾何に対し、元 G06 の I-103 guard 付き衝突だけを使う。まず外タグに限定した入口で、中心の実 ordinal・三座標・正規 token がそのまま戻る。次に `a_guarded_paired_source_clash_excludes_whole_plain_at_any_actual_argument_in_every_old_fit520`：任意の元の対になった宣言側／物理側経路で、全旧 Fits において正規化した plain 読みから同じ物理位置の期待タグが出るため、正に観測した別タグと両立しない。旧 ordered は元の I-103 guard、旧承認済み Joined は宣言された constructor の正規化後の普通翻訳不能性で排除する。一般の endpoint-only head は対象外。
- **有限生成と元の診断（相対完全性）。** `the_finite_paired_rival_producer_is_exact_on_the_actual_ready_I103_guarded_negative_relation520`：任意の実元セルにつき、独立した `ReadyPairedNegative520` が存在するとき、かつそのときだけ実候補・実ソースの有限一覧から旧衝突を取得できる。明示の要求がある負証拠だけに使う。元の pending はそのまま。読み損ね、不明、guard 拒否を不一致へ置換しない。生成した負証拠は固定 `SourceSupply507` の旧候補プロトコルでも同じ二位置に戻る。新しい plain 正証拠を旧プロトコルへ偽装しない。
- **元の readiness と優先順位（健全性）。** 新しい負証拠を選択に使うのは、元需要の全下端に独立した頭の裏づけがある場合だけ。中心の正の衝突が存在しても、下端の由来が未完了の出力だけなら選ばない。実対照の所有者711を release すると ordinary raw 行・署名は不変で、同じ中心証拠が使える。別の実非一点例では、本当の pending と独立の正の変数捕捉が同居する。全署名 false でも選ばない。raw K2 と、全候補の権限付き必要 return は引き続き選択を阻む。
- **独立した報告の iff（相対健全性・完全性）。** `the_ready_paired_checker_has_exactly_the_original_literal_source_report_on_checked_geometry520`：任意の ledger・明示の元候補入力・子 catalogue・checked declaration table に対し、各引数の独立 start・安全な根・正確な visit 権限を与えると、生成済み signed receipt と numeric where 証人で report が通ることと、全候補を保った独立 `LiteralReadyPairedReport520` が存在することが同値。物理経路の証明を有限生成のものに替えても候補の順・保留・正候補は変わらない。選べた場合、任意の旧 Fits で他の元可視候補に旧 named／新 whole-plain の正証拠はない。M1 の主型性ではない。
- **実 where と B6（相対健全性）。** 実親81は可視0/raw1、相手86は可視1/raw2。相手の内側が int を要求し物理子31で exactEmpty を読む例では、raw2の本物の tag visit を保ち、署名は [(1,false),(2,false)]。子82 [710,0]、親 [710] の出力0/target80、payload [30,31,32] は同じ。候補・where・権限つき visit を落とす、親の raw を可視位置に替える、中心を下端にすり替える報告は拒否。二例とも元の全制約と同一出力行の意味を postfits で確認し、実際の postfit を作った。外タグ例の旧状態では target int が許され、元の exactEmpty | variant 99 str を書いた後で初めて除外される。
- **承認済み nominal の境界（補助・健全性）。** 既に選択証明がある nominal は同じ元イベント [191,3]/raw0/output0/target60 から明示的に再生できる。binder の共有中心10と、出力側 binder31の範囲 (61,10,62) を保存。腕へ分割、別 occurrence、別 target は拒否。この実例の普通 `readOriginalHead` は取得不能で、どの position テーブルでも普通の open start に読み替えられない。実例の covariant mode だけを補った対照では query と (20,20,20) の読みは通るが、現存する ordinary 行の左辺は 10 と 60 だけで、どちらも20への実 alias ではない。したがって mode 追加だけでは、任意の位置表で open start は引き続き取れない。新しい混合入口で nominal 勝者を選んだのではない。旧 flat／residual の入口の結果は同じで、別枝 witness や自動再試行を認めない。

- **追加の実対照（補助）。** 二つの実引数では物理根の並び [4,0] を保存し、衝突と visit を第2引数に結びつける。第一引数・一点・中心と上端を交換した証拠は不受理。旧 C503 の実 native 照合がある例では、全下端が ready で ordinary 衝突が真でも I-103 が負証拠を発行せず、元の native は同じセルの正証拠のまま。別の元根 raw-safe の例で、中心から本物の負証拠を出せても、下端側の権限付き visit が戻れば raw2 の再帰拒否が残る。

## 仕様・未完

spec §6.2–6.3、I-103、I-104。合流前の枝へ分け直さず、可能な native 照合を ordinary の衝突で消さず、元 write の適用前に target を決定しない。旧 Yulang2 監査 X5/X6 で同じ構造 variant head が parse/lowering を通らないため、旧実機で同じ混合例が通ったとは主張しない。固定監査のレポートと現行 Lean source を照合。新しい規則・質問ノート・性能計測なし。使用量枠は不明。

任意の需要での独立 start／source packet／child catalogue の供給・動的な兄弟の飽和・一般 nominal および endpoint-only の混合選択は未証明。旧 `G07OriginalSplitSourceProducer517` はそのまま。次の候補は (1) 普通の prepared head が無い実 approved nominal の独立 native 経路、(2) multi-argument の exact positive とその元 where/B6、(3) 動的 child の同一元 occurrence の接続。全体 Lake、CI、Rust、全体 verify script は未実行。

## 封印時の更新

封印前の再取得で I-105 を読んだ。integration/m1-final の 33ecb111b792c9ab5475830b2dfc203251e80f49 → 4dbb309232f7f022375d8bdc3aaddddfdd25859e は inbox 一ファイルの追記だけで、Lean や凍結の実体は変わっていない。今回の実装と検証は開始時 I-104 で行った。I-105 を読んだ後は新規実装をせず、既に公開した成果と検証だけを封印した。次の開始時に、元の C443 設計と spec §6.3 から `G08Goal` と、固定 `SourceSupply507` に未証明の供給条件を足した新しい供給命題を固定し、具体化が空でないことを示す。今回を I-105 による目標の固定やその初回実装とは数えない。

## 公開と機械検証

- 実開始 19:30:03 UTC、報告封印 2026-11-29T20:20:53.026Z。固定 integration/m1-final "4dbb309232f7f022375d8bdc3aaddddfdd25859e"、開始作業枝 "9174ea39ded25fbeaf85d8d4ff9a76a810e70738"。常設指示 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、封印時 I-105 inbox 62d4a601d5b31b66eb43737ad4f1b264d4bc4fc7。開始時の I-104 pin との差分は上記のとおり。
- 旧 G07 / 新 G07 / 残件の実 blob を読み戻し、順に d634582d5954faf69236e14b1df1ea2c2b2734c2 / bb65031226c7ce828ce6f0661d3f906717d4c229 / 7034ea952def2994e6c97639f32f627636ff5171 が一致。凍結 Audit と README、および spec は差分なし。
- 封印前 4ed9f7c40b4ecd33180609edd347edfe35867dc9 の正確な差分は 51 パス。新 Lean 本体 38、新監査 10、既存は umbrella の import 追記と heartbeat のみ。小分けを含むすべての新規ファイル、コードと監査の canonical Git blob を読み戻した。
- Lean 4.35.0。各公開 source と一致する別作業木で lean --trust=0 -DwarningAsError=true を使用、各組・集約は終了 0。専用監査の lake build --wfail 終了 0、11 jobs。公理照会 118 件は標準公理の範囲内。全体の Lake と tools/verify-lean.sh は常設の制限どおり未実行。
- 公開組（固定 commit / 公理数）:
  - rival: 30bd0afaf8fbc05c1ca77663b1f082127928b348 / 7
  - body: 1f7942ce1d43d6af9ffc7f3579485e7fda926e38 / 21
  - ready: 9e12fa09feae37757b1ee7e6ed2f0de8b323c77f / 9
  - contract: 90cb4a2b8ca5e674974a4860197921cb2bc0da2e / 22
  - nominal: 5b67fc4d7d21f8ec4a241725bce0e229c70c14ed / 13
  - paired: e9c6fdec6a75da4d36508dc8d8c292e79c3bb4f8 / 16
  - complete: 9fb71342e2d39b5bf35c8dacdb6c53ea9498d014 / 17
  - boundary: 06b037c65fab5d4d98d56c873dbc2c71d6bba567 / 8
  - epoch: 10aa65296a70599b5aebb763e3653450dbc55eec / 2
  - nominalcut: eeb92b3723c8a000a6608ee324250443b73f36b5 / 3

### 公開した新規ファイル

- lean/Yulang/GeneralDeclarativeI65I74G08GuardedOuterRival520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ReadOuterRival520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08GuardedOriginalRoster520.lean
- lean/Audit/Cycle520G08GuardedOuterRival.lean
- notes/design/dots-cycle-520-g08-guarded-outer-rival.md
- lean/Yulang/GeneralDeclarativeI65I74G08GuardedRosterExact520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08GuardedOpenBody520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ActualOuterRivalFixture520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ActualGuardedBody520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08GuardedOriginalModels520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ActualGuardedPostfit520.lean
- lean/Audit/Cycle520G08ActualGuardedBody.lean
- lean/Yulang/GeneralDeclarativeI65I74G08GuardedLowerReadiness520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ActualMaskedGuard520.lean
- lean/Audit/Cycle520G08GuardedSourceReadiness.lean
- lean/Yulang/GeneralDeclarativeI65I74G08GuardedGateComparison520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08GuardedReadyInputMeaning520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ExactReadyMixedReport520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ProduceReadyOuterRival520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ActualPendingRoster520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ActualComputedGuardedReport520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08GuardedWitnessIndependence520.lean
- lean/Audit/Cycle520G08ReadyMixedRoundtrip.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ExplicitReadyEnvelope520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ApprovedNominalSeparation520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ApprovedNominalBody520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ActualApprovedNominalBody520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ActualNestedGuardBoundary520.lean
- lean/Audit/Cycle520G08ExplicitNominalAndNestedBoundary.lean
- lean/Yulang/GeneralDeclarativeI65I74G08PairedGuardedRivalModels520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ReadyPairedRival520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ReadyPairedSelection520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ReadyPairedReport520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ActualPairedMixedReport520.lean
- lean/Audit/Cycle520G08ReadyPairedNested.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ReadyPairedUniqueness520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08IndependentPairedTape520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ExactPairedSourceReport520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ActualPairedPostfit520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ActualPairedContract520.lean
- lean/Audit/Cycle520G08PairedFullSourceContract.lean
- lean/Yulang/GeneralDeclarativeI65I74G08PairedArgumentScope520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ActualNativeVeto520.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ActualPairedReturnPriority520.lean
- lean/Audit/Cycle520G08PairedAuthorityBoundaries.lean
- lean/Yulang/GeneralDeclarativeI65I74G08PairedSourceEpoch520.lean
- lean/Audit/Cycle520G08IndependentSourceEpoch.lean
- lean/Yulang/GeneralDeclarativeI65I74G08NominalModesAreNotRawOrigins520.lean
- lean/Audit/Cycle520G08NominalSourceCut.lean
