# C629 / I-123 第1周：関連型の投影・default・実 release 後の再帰を一つの原本で照合

**結果：凍結した命題を Lean で両方向とも証明した。** 一つの original UTF-8 と実呼出し位置だけを入力に、候補の照合、書かれた型と本体の出典、予約・実書込み、実 release の読み直し、再帰の fresh な正則主要グラフと K2 を一緒に扱う。二つの旧 checker の独立した成功を並べたものではない。

## 固定と証明した範囲

- [固定前の全欄・guard と新しい実行分岐](../design/i123-c629-premise-inventory.md)。固定は `0759f739f56d94d606f9a64c2a1eefe1784184ed`。新命題 `ScopedCanonicalProjectionRecursiveReleaseI123` の blob は `e185f2d3f194acd1a8d84c8173e92a1674d13bfd`。
- `scoped_projection_recursive_release_forward`（限定断片の完全性）：任意の正準原本と、decoder・lowering・検査器を使わず定義した書き手側の証拠から、受理される正確な報告・配線を作る。K2 拒否も正確な報告の一種であり、成功選出とは数えない。
- `scoped_projection_recursive_release_reverse`（限定断片の健全性）：受理した報告から実宣言、head による全候補、独立な元の役割・明示／default 出典、一意な holder、構造的に到達する全検査と正確な出力を復元する。候補、済んだ配線、成功印、K2 証明書、展開済み等式、default 採用印は元側の前提にしていない。集約は `scoped_canonical_projection_recursive_release_holds629`。
- `k2_readings_agree_on_the_composed_fresh_principal_fragment` および `accepted_source_has_both_principal_k2_readings`：この断片の任意の正準原本で得る fresh な主要グラフでは、各ビューに別のパスがあるという読みと、共通の一本があるという読みが一致する。一般の生の bound を満たすすべてのモデルや任意の Yulang source の K2 は決めない。

## 合成で新しく閉じた相互作用

1. `reservation_iff`、`demand_read_iff`、`authored_phase_order`：再帰結果に対する後続 `label` の **実 where** に、`type out = list 'a::out` の投影を置いた。実 holder 行4、親 impl 行12、ordinal 0、where bytes [770,793)、RHS bytes [809,821)。子の名前つき等式の書き先140と、名前なしの元の入力 `'a` を分ける。循環上の item を調べるので、選出前に K2 拒否。ここは**予約のみ**で、拒否された子の出力は実書込みしない。同じ `label` に別の安全な head が見える対照でも、曖昧性より拒否が先。
2. `authored_producer_replays`、`actual_producer_has_origin`、`read_shape`：`keep` では同じ一件の投影を ground 生産者側の追加の関連型 `witness` に置く。LeftLabel は同名の明示、RightLabel は省略時の default を実際に採る。RHS bytes [689,701)、元 where bytes [579,612)、holder 行4。生成セル138に実 nominal 値を置き、そこを実際に読んで154に list を書く。一件だけの nominal release `rose::one` は別の番地で、同じ原本の `[loop prepared]` が普通の等式と現行の phase 1 grant で読む。後続 `keep` は root を捕捉し、循環 item を調べないので選出される。つまり `keep` 自身の where が循環 item を調べても通る、とはしていない。
3. `effective_type_iff`、`effective_body_iff`、`scan_iff`：どちらの原本にも default を取る impl と明示した impl がある。関係は出典と実 byte span まで確認し、同名の明示があれば default を選ばない。候補は普通の head と method で決まり、同じ head・異なる出力は勝者を作らない。実 where 由来で出力を作っても候補の条件を増やさない。
4. `raw_rhs_bound_has_no_reverse_in_composition`、`a_forged_generated_return_is_never_accepted`：書かれた単一再帰 `my loop(n: rose) = {next: loop n}` を実 §10.21 solver に渡す。生の辺は (53,52)、(52,63)、(63,52) で、最初は片方向。項目63は比較用の主要グラフで52に正規化され、実 `next` 一辺52→52だけが戻りを作る。生成セルを途中に挿したパスや、片向きの RHS から逆辺を作る報告は拒否する。

## 元ファイル・対照

- [label/default 原本](verification/c629/label-default.yu) 967 bytes と [keep/explicit 原本](verification/c629/keep-explicit.yu) 943 bytes。Lean の独立な元側の全前提と、両ファイルへの固定定理の適用を `both_original_fixtures_have_all_authored_premises`、`both_composed_fixtures_inhabit_the_fixed_theorem` で検証。定理に使ったリテラルが取得した実ファイルとバイト一致することも別に照合した。
- 実際の原本の対照として、存在しない関連 member、同名でない明示型、文字列でない明示本体について、合成した checker は**あらゆる報告・配線を拒否し、独立な元側の証拠も存在しない**ことを Lean で示した。いずれも正準な bytes であり、字句エラーで隠していない。
- [実ファイル replay](verification/c629/Runtime629.lean)、[追加改変 replay](verification/c629/Supplemental629.lean)、[原本バイトの比較](verification/c629/ExactFixtureBytes629.lean)。旧改変のうちこの段に効くものを再走行。空・消去・偽辺、実辺に誤った位置、違う ordinal、古い graph/grant、owner・issuer・違う番地・偽完了、directed bound、実引数の変更、異なる型注釈、再帰名・field の変更、同じ head の曖昧性、明示を default と偽る報告、生成セルを通る偽の戻りを確認した。別の written default が `azure` でも、明示の `rose` が実際に投影される追加対照も通った。

## 検証・未確認

- コード `47a8dbf50605ad9d2a785aa0d4d6f45c262c619c`、追加の負例 `3cac945e49493b0900a63183234a3dcd393dde68`、集約 import だけの追記 `d791076dcedf56ad299266a55f546bbf257d45ea`。[固定](verification/c629/fixed-audit.txt)・[途中](verification/c629/progress-audit.txt)・[両方向](verification/c629/complete-audit.txt)・[負例](verification/c629/negative-audit.txt) の監査。公式 Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`、`-j 1 --trust=0 -DwarningAsError=true`。新規 focused 22 モジュールと監査4本、55件の `#print axioms`（重複チェックを含む）、実行43件。標準 `propext` / `Classical.choice` / `Quot.sound` のみ。新しい公理、sorry、native_decide はない。
- 公開版のソース・監査・実ファイル等49件を読み戻し、別の出力先で新モジュールを再構築し、実ファイル検証と監査を再実行した。[公開後の再検証](verification/c629/readback-replay.txt)。C627 独立監査が限定断片で通過したことを integration で確認。C628 と今回の監督独立監査はまだ合格としていない。
- I-116・C610・I-118・I-119・I-120・I-121・I-122 の凍結命題と、integration、Rust、仕様は変更なし。I-119〜I-123 の目標 blob を照合した。全体の `lake build`、`verify-lean.sh`、Rust parser、Yulang2 実機は実行していない。複数 holder（今回の原本にはない）、修飾投影、一般の default 本体、複数 release、全ソースへの一般化、実行時停止は対象外。使用量枠は不明。

両方向は期限より前に閉じたので、I-123 §10 に従って次の指示を待つ。

開始 2026-12-04T09:34:49.126718+00:00。
完了心拍 2026-12-04T10:07:52.136Z（33.05 分）。
