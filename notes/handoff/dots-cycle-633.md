# C633 / I-124 第2段：承認済み修正版の両方向を証明

**結果：固定した `ScopedTwoOrdinaryStructuralInputsRepairedI124` が閉じた。** `scoped_two_ordinary_structural_inputs_repaired_holds633` は、同じバイト列・実出現について、独立な元の証拠から受理される報告・全配線を作り、逆に受理した全配線から正準原本・独立証拠・報告と実位置の条件を回復する。K2 拒否も両方向に含む。[宣言と範囲](../design/i124-c633/proof.md)。

- 固定済みの元側前提は追加・変更していない。後続の where で実際に到達した普通の入力とただ一つの書かれた関連型名から予約を再構成する。出力や実効の default は候補を選ばない。候補のもう一つの普通の位置が不一致なら、そこでの循環の検査結果から K2 を作らない。
- `accepted_repaired_principal_readings_agree633`：受理された原本の fresh な主要グラフの範囲内で、モデルごとの戻りの道と共通の道の二つの読みが一致する。一般の K2 の解釈は選ばない。`actual_position_principality_holds631` は、二つの書かれた実位置の正則 solver の健全性・主要性として別のまま保持した。
- 入れ子の正例には独立な元の全前提を付けて定理を適用し、実ファイルと出力バイトを一致確認した。明示・暗黙の二つの関連型名重複は元側に証拠がなく、この同じ修正版がすべての報告・配線を拒否する。旧凍結版の反例は撤回しない。

## 検証と公開

- 途中公開 `34f5fae27a6a32c1f3317667042c6eb8a8e58fa6`、両方向の固定成果 `c7129f49edf2d46aa781e8dda805393735454c83`。後者から44パスを照合。旧 Core・Source・Solver・Run・Goal の5ファイルと承認後の修正版1ファイルの blob は固定時と一致。
- 公式 Lean 4.35.0、`-j1 --trust=0 -DwarningAsError=true`。新規 focused 13モジュール、実原本への適用、[31件の公理照会（重複を含む）](../design/i124-c633/final-axioms.txt) と [先行監査](../design/i124-c633/phase1-axioms.txt)、[新49件](../design/i124-c633/runtime-proof.txt) と [承認済み17件](../design/i124-c633/runtime-frozen.txt) の実行確認。標準3公理以外なし。GitHubから取り直した版を別の作業パスで再構築し、監査と実行出力を照合した。[再検証の出力](../design/i124-c633/readback.txt)。
- 全体の `lake build`、`tools/verify-lean.sh`、Rust、Yulang2 実機、監督役による独立監査は未実施。最初の原本バイト列の kernel 比較を試す別工程は終了137で、合格に数えていない。原本適用は Lean の定理、実ファイルと出力バイトの一致は別の実行テストとして通した。使用量枠は不明。
- `work/dots-main` のみに append／追加。仕様、統合枝、古い凍結本体は変更なし。質問ノートは追加なし。I-124 第2段が閉じたので、inbox の指示どおり次の指示を待つ。

開始 2026-12-04T16:34:14.425Z。検証・完了確認 2026-12-04T16:50:56.802Z（16.71 分）。
