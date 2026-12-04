# C640 / I-127: B の最小修理と A との合成を証明

I-127 の作業1周目（I-126 から通算で作業2周目）。開始 2026-12-04T23:33:01.643Z。前回 C639 の心拍・待機報告は正常終了。I-125 は開始も周の計上もしていない。

## 承認と固定

- 読み直した `integration/m1-final` は `925be4f375bcd783d2766d23c502b3f26c3442a0`。同コミットの [I-127、inbox L1516–L1520](https://github.com/momota1029/yulang/blob/925be4f375bcd783d2766d23c502b3f26c3442a0/notes/plan/dots-inbox.md#L1516-L1520) に「**承認: 持ち主と監督役は、質問のとおりの最小の修理を承認する。**」とある。[二箇所の正式な範囲は L1525–L1526](https://github.com/momota1029/yulang/blob/925be4f375bcd783d2766d23c502b3f26c3442a0/notes/plan/dots-inbox.md#L1525-L1526)。
- [固定前の guard と括りの全照合](../design/i127-c640/inventory.md)。固定 `ScopedWrittenOnlyMultiI126635`（Raw635:93–99）では両方向の含意が独立の連言。下位 `AnswerWritten635`（84–88）の位相 iff は既に括ってある。固定 `ScopedPhysicalModelBridgeI126635`（Physical635:131–146）の回復 iff、注入性、二つの割当移送を点検し、結合の誤りは二つのモデル iff（140–146）だけ。固定 `ScopedWrittenAndPhysicalI126635`（150–151）は単なる A/B の連言で、誤りは旧 B を通じたものだけ。
- 別名 `ScopedPhysicalModelBridgeI127640`、`ScopedWrittenAndPhysicalI127640` の固定コミットは `817646a68f371d8ae2ec562d84e77eac7c789c96`。新しい B の本文から承認された括弧二組だけを除き名前を戻すと旧本文と完全に一致。A、旧 B、旧合成、二つの反証を保存。spec、K2、出力、既存の physical key/slot/graph、既存の集約ファイルは変更なし。

## 証明と具体的な対照

- `physical_model_bridge_i127_holds640`：任意の受理済み byte/出現/報告/配線、対応する canonical な元ファイルと独立の書面条件、任意の宣言行について、実パケットを回復できることと書かれた二位置の条件が同値。適格パケットの slot は注入的で、両方向に任意の割当てを移せる。対応する物理割当て（第二節は回復した型との anchor 一致も）の下で、実端点の正則な等式が成り立つことと §10.23 の実 solver の model であることが両方向に成立する。I-126 B の（a）を維持。
- `written_and_physical_i127_holds640` は A の `written_only_i126_holds635` をそのまま合成する。候補・循環到達・位相の結論を A の前提に戻さない。
- `nested_repaired_b_replays640` と `direct_right_repaired_b_replays640`：反証の元入れ子ファイルと、異なる物理順（右実端点が slot 0）を持つ直接右側再帰の実ファイルで、新 B に書面前提をすべて与え、各々で実パケット回復とモデル対応を適用。入れ子は行12の選出、直接右再帰は K2 のまま。
- `nested_counterexample_is_scoped_out640`：旧反例の異物の solver 割当ては全 `any` の元側割当てに対応しない。そこから実際に元側への対応割当てを取ると書面の等式が偽で、実 solver の model でもない。 `nested_altered_shape_anchor_is_outside_guard640`：正しい割当てでも、元位置と違う型解釈を与えると anchor の前提を満たさない。新しい言語判断は不要だった。
- 実行対照は endpoint・head span の改変、別 fixture からの配線の借用、K2 の偽選出／曖昧、実引数だけの入れ替えによる no-match を含む。兼用の正則モデル対応はこの二位置、一件の release と投影の断片まで。一般の nominal/list 型の解釈、他の投影、method の段の優先順位、一般の K2、Rust や実機の実装は主張しない。

## 厳格検証と反映先

- Lean 4.35.0、モジュールごとの `-j 1 --trust=0 -DwarningAsError=true`。 [11 件の公理照会](../design/i127-c640/axioms.txt) は `propext`・`Classical.choice`・`Quot.sound` のみ。 `sorry`、新しい公理、`native_decide` なし。
- [12 件の新しい対照](../design/i127-c640/runtime-new.txt) と [43 件の C635 互換対照](../design/i127-c640/runtime-compat.txt) を実行、終了コード0。元の A/B/反証と既存 fixture の9モジュール、新規3モジュールを別出力先に GitHub で照合したバイトから再構築し、監査・実行出力を一致確認。[独立した読み戻しログ](../design/i127-c640/readback.txt)。
- `work/dots-main` のみ。証明コミット `1f929bacfe3d71417bdab1004793e75ba821fd28` から固定・証明・既存依存源と fixture を含む33パスを照合。リポジトリ全体の `lake build` と `tools/verify-lean.sh` は実施しない。使用量枠は不明。

A と修理済み B の合成を閉じたため、I-127 の指示どおり監督役の監査を待つ。I-125 は開始・計上しない。

終了記録 2026-12-04T23:36:49.116Z（3.79 分）。
