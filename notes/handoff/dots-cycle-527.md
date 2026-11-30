# C527 G13：同名の実中心は選出の後でだけ結ぶ

## 到達点

C443 の G13 を、実際の元宣言の head が等 arity の変数列で、G10 が同じ元フレームを選んだ有限範囲で固定し、`fixed_G13_goal_for_the_original_elected_variable_head527 : G13Goal` を証明した。前提は既存の共有 `SourceSupply522` と元の選出。候補を選ぶ規則や新しい verdict は追加していない。

- 元の引数と binder の二つの順位をそれぞれ読む。先行出現が存在しない本物の最初の同名位置を基準に、異なる実中心を持つ後続位置を全群について昇順に記録する。両順位・名前・両中心を照合し、同じ物理中心の自己等式は作らない。並べ替え、重複、欠落、端点に差し替えた報告は受け取らない。同じ実中心列の端点だけを変えてもこの**選出後の**生成器は変わらない（選出の不変性を意味しない）。
- 元の `FitsFull` に普通の中心等式を連言したものは、元の `FitsFull` と、各同名出現が元の最初の実中心と同値であることの連言にちょうど一致する。任意の同名二位置も同値になり、元の全モデルが両者の不一致を強制していれば、等式追加後の適合モデルは存在しない。既存状態ですでに保持した正確な行を付加しても、その適合モデルは変わらない。元の制約を上書きしない。
- 実際にコンパイルした5引数宣言は二つの同名群を持ち、一方は3出現。両群で同じ下端・上端を持つが、第一群の三番目の中心だけ Bool/Int を変えたモデルは旧端点制約と残り二つの等式をすべて満たし、正確な残り1行を含めると失敗する。良いモデルは全行を満たす。既存 C421 の非点二引数では、実際の旧行をその向きのまま復元した。
- 元の G10 読み取りが選出を返した後でだけ元の head と引数を読み、元の raw K2 と未選出をそのまま保つ。通常の signed の本物の内部 return も中心等式の前で停止する。実例では、同じ signed roster が選ぶ複合 head の G12 報告は引き続き成功し、変数列だけの G13 検査はその head を対象外として返した。新しい G13 データで旧候補検査を迂回しない。

## 範囲

G13 の出力は選出後の正確な中心等式テープで、旧候補検査がまだ扱えないすべての反復 head を自動選出する主張ではない。一般の複合 head 内の反復、全モデルの充足可能性の決定、拒絶 verdict の新設、独立 named-only signed、G14 は別。旧 X5 の実機は構造 variant の構文で失敗しているので旧実機との互換を主張しない。今回のブランチは work/dots-main のみ。削除なし。使用量の枠は不明。

## 検証と公開

- 実開始 2026-11-30T02:30:26.706Z、封印を準備した時刻 2026-11-30T03:21:01.201Z。固定 integration/m1-final ae2aa3d64d3acc662ac07ba802a46395e0327e5c、開始時の作業枝 83e8dbafc09e8987cf67a92c0650676f83cfc5be。standing 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、封印時 I-106 inbox 2a9987042f07809d3b73e4388cfa4b2bd36c24b4。
- 心拍: 10: 3a379ef3db896185d0cf5aa06f949ea323260fa3 / 20: 0cc9725af1b7ba4c42c4afbbd521529b4722d4d8 / 30: 3bef96be6c977caa5b259dedf92926dd04f8230e / 40: 244e0cb4ae93d8a07c7c11ba16634edcd5a7d9eb / 50: c13d5c5dc0e5632346344d835b3680734d54c637。
- 24 件の保護 blob（旧供給・固定目標／G11–G13、Audit、README、Lake 定義、指示ファイル、spec）の一致を照合した。封印直前 c13d5c5dc0e5632346344d835b3680734d54c637 の差分は 25 パス。既存ファイルの変更は umbrella の import 追記と心拍のみ。新規 Lean 本体 15、新監査 7。各ファイルは公開後に元の内容を読み戻した。
- Lean 4.35.0：canonical tree と同じ Git blob を別作業木で lean --trust=0 -DwarningAsError=true で再確認し、全組と集約は終了 0。専用監査の lake build --wfail 終了 0（8 jobs）。新モジュールの公理照会 36 件は標準公理の範囲内。全体 Lake・tools/verify-lean.sh・旧 Yulang2 実機は未実行。
- 旧 C421 repeated-centers の監査を元 Git blob のまま再実行（5 ファイル、30 公理照会、すべて終了 0）: Cycle421I74RepeatedCentersCore 8ecfe1e36037762544312e9a7c63ea638669e6eb / Cycle421I74RepeatedCentersSpec 71248aaa44a08d5b1cd50c1b9122e333e052e3e2 / Cycle421I74RepeatedCentersModel ebb57e2ff74c647f421ff3a6ef95c7c47579d30f / Cycle421I74RepeatedCentersPriority 819e432da2b86e5be3013bfa900c471cc2f8c3a0 / Cycle421I74RepeatedCentersCoherence a2403240185152d0c9052810159061f0a6d2f15f。

### 中間公開

- source-contract: 69ad653fa43b0d813dd454f2de6fa68848b3c686
- exact-tape: 5890bbdb0d4bf746d9d8937dc71c949f758ee87e
- centers-only: 8ab9a5ad3c7272781bbec327029c5413bd0c9ce7
- fixed-goal: 6060633c139ad6e8b1f7ef04772a56daa7abb028
- actual-postfit: 905cbc85995d972ecb4d317cdfb4f0b941697ad4
- actual-groups-and-C421: 6df8f9fee740e7659f0919c4e12514fbd474f80a
- original-election-boundary: 80a1136ce999be0572055ab123a6d447407cf3a3
- guarded-g13: 484690d78cbb42118b61b55c90d894deaecdb495
- signed-boundary: e0f6d5d7e110f2c792eeaf4faf6a311f69759cc6

### 追加したパス

- lean/Yulang/GeneralDeclarativeI65I74G13CenterData527.lean
- notes/design/dots-cycle-527-g13-original-center-tape.md
- lean/Yulang/GeneralDeclarativeI65I74G13CenterTape527.lean
- lean/Yulang/GeneralDeclarativeI65I74G13ExactChecker527.lean
- lean/Yulang/GeneralDeclarativeI65I74G13EveryGroup527.lean
- lean/Yulang/GeneralDeclarativeI65I74G13GroupedFixture527.lean
- lean/Audit/C527G13ExactTape.lean
- lean/Yulang/GeneralDeclarativeI65I74G13CentersOnly527.lean
- lean/Audit/C527G13CentersOnly.lean
- lean/Yulang/GeneralDeclarativeI65I74G13Goal527.lean
- lean/Yulang/GeneralDeclarativeI65I74G13ActualPostfit527.lean
- lean/Audit/C527G13ActualPostfit.lean
- lean/Yulang/GeneralDeclarativeI65I74G13ActualGroupFixture527.lean
- lean/Yulang/GeneralDeclarativeI65I74G13C421Compatibility527.lean
- lean/Audit/C527G13ActualGroups.lean
- lean/Yulang/GeneralDeclarativeI65I74G13AfterElection527.lean
- lean/Yulang/GeneralDeclarativeI65I74G13RetainedBoundary527.lean
- lean/Audit/C527G13OriginalElection.lean
- lean/Yulang/GeneralDeclarativeI65I74G13GuardedCheck527.lean
- lean/Audit/C527G13GuardedCheck.lean
- lean/Yulang/GeneralDeclarativeI65I74G13SignedBoundary527.lean
- lean/Yulang/GeneralDeclarativeI65I74G13SignedFixture527.lean
- lean/Audit/C527G13SignedBoundary.lean
