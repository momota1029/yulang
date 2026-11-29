# dots cycle 508: G07 の残部と元の where 引数

開始 2026-11-29 07:30 UTC。封印時刻 2026-11-29T08:20:00.512Z（50 分）。統合元 `581cd039ab71f3b115d881c661076596a314e5c6`、C507 作業先端 `bdb71e709cafd9161e51e3f12626ee96043bdac6`。I-103 の見込みのある native 照合で ordinary の正の衝突証明書だけを見送り、raw K2・既定の解決・C507 の SourceSupply507 を変えない。旧 SourceSupply、G04–G06 も変更しない。G07 の次の正味の一歩であり、行全体の終了ではない。

## 固定した目標と達成範囲

- C443 G07 と I-103 に従い、実装の前に `G07Goal : Prop` をローカル `c19dbce` で固定。固定 blob `d634582d5954faf69236e14b1df1ea2c2b2734c2` は最終の GitHub tree と一致した。SourceSupply507 と、与えられた独立 SourceLedger502 に対して old flat・raw・値・選択の要求を区別した。全体の命題は証明していない。
- **値および raw 部分の健全性・完全性**: `the_raw_and_value_lanes_meet_the_original_contract508` は任意の FullProblem / ledger と raw または値報告に対し、その報告が検査を通る finite Nat wire を持つことと、独立の元の判断との iff を証明する。受理済みの任意の wire はすべての FitsFull モデルで元の意味を持つ。任意の元の flat 入出力は旧検査器と同じ結果、レーンの混在は通らない。raw K2 は旧 root 判定そのもの。
- **値の物理的由来・意味**: `endpoint_path_existence_is_exact_for_open_or_closed_authored_read508` は、与えられた ledger の任意の端点について、物理順序・リリースされた owner・alias・元 RHS の継続名を再生した path の存在と独立な endpoint 判断が同値。 `exact_residual_value_and_interval_do_not_invent_a_center_row508` は、独立の上限・下限を持つ元の capture の両端と実値について、任意の旧 fitting model で指定 label の減算と区間を保つ。開いた実 RHS から閉じた文字通りの残部を捏造しない。正規化で先勝ちを守り、exact と width の末尾を混同しない。値鍵に選択の捕捉名はない。
- **名前つきの元の where 入力**: `exact_named_where_receipt_targets_the_same_original_child508` は、元の frame と site が与えられたとき、三位置の閉じた元 spine / literal split / 同一名の残部行と、元の clause と子の全順序つき引数の証拠が iff。独立な where の位置と項に対する `an_actual_where_operand_spelled_as_the_tail_is_the_subtracted_argument508` は、書かれた項がその tail binder の場合、任意の旧 fitting model・lower/actual/upper で実 child argument が同じ位置の元引数から指定 label だけを除いた値に等価だと証明する。子の選択自体は構成していない。
- **物理試験と非空性**: 実 source は 4 つの見える label、重複を含む 5 つの field 出現。2 つを除き、隠れた field を復活させず、exact / width と開いた末尾をそれぞれ確認。別 owner、未解放の行、捏造した終端・payload、実 K2 での値報告を拒む。本物の role 8 の where が capture 21 を参照する例では、同じ残部を実際に表す 22、別 child occurrence、別 clause ID は通らない。このソースに実 FitsFull モデルを構成し、21 と 22 の値は同じでも証拠の置換を認めないことを Lean で照合した。
- **選択の条件つき健全性・残りの境界**: `selected_residual_meaning_from_original_tree_and_exact_retention508` は、元の selected tree と同じ ordered writes / capture / where の資料に、各出力が元 target に残る独立の物理行（または旧 ordinary 型付き行）があれば、全 FitsFull で同じ辞書の意味があると証明した。全ノードで出力がない場合、保持の追加前提は不要。これが全ての frozen .selected の元判断から出るとは示していない。候補 tape からの全選択木の再生、実出力がある選択の保持と完全性、未展開 RHS の正の名前つき選択は未達。未対応の .selected を言語の拒否と見なさない。主型性に新しい主張なし。

## 仕様・Yulang2 と照合

`spec/04-types.md` §4.3（先勝ち、隠れた label、先頭で指定した label の除去）、`spec/06-roles.md` §6.3（tail の遅延と同一の where capture）、既存 C415 と C443 の G07 行を照合。Yulang2 は work/dots-audit の x-oracle の X3/X4 を再読。元の record head / 開いた record annotation は対象の形として実機に表せていない。過去の先勝ちおよび具体 parent/where の例は参考のみ、今回の仕様との runtime 一致とは数えない。今回 Rust/CLI は実行していない。

## 検証・公開

- G07 の固定と値 receipt: `c26e63c3939fe41b8311c144bd7dea2e475a09e8`
- raw / 値 envelope と物理行試験: `cf9f7c7a521f627864bc7c1f1a36c053f5b11f5f`
- named where と選択意味の条件: `101a3fbd245e8cec6572f67c82fc79d4023c9d8e`
- 実 child の減算値と非空モデル: `37b458a7fba7310a55c31472b6336d10798f9ff0`
- Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`。新規の 14 production モジュール、4 独立監査、2 設計ノート。すべての新規 Lean を、公開した GitHub blob と一致するバイトから独立に `lean --trust=0 -DwarningAsError=true` で再検証（4 バッチ、終了コードはいずれも 0）。
- 新規対象の集約 import は終了 0。4 Audit ターゲットで focused `lake build --wfail` は 5 jobs・終了 0。公理表示 50 件は標準の propext / Classical.choice / Quot.sound の部分集合のみ。新 Audit が他の Audit を import する箇所なし。削除なし。以前の Lean ファイルに変更なし（傘の import 追記を除く）。
- 全体 `lake build`、全体の `tools/verify-lean.sh`、CI と Rust は実行していない。監督側の全体検証と統合は未確認。work/dots-main のみに非 force・expected head 指定で反映した。
- 07:30 に開始心拍。その後に中断があり、+10 と +20 の心拍、+20 の中間公開はできなかった。08:03 に同じ実作業を再開し、検証済みの途中成果を公開。旧心拍時刻をあとから埋めていない。使用量は不明。

## 次の 3 点

1. I-103 の実出所から、G05 の実 candidate tape と C507 の順序つき where 入力を、元イベントの selected tree / writes と同じデータで再生する。
2. B6 出力がある場合、元の typed atlas の実行と fixed target の保持を混同しない。元の選択から exact retained row を供給できるかを調べ、できない場合は同じ exact report と真の FitsFull 反例を作る。固定 G07Goal を弱めない。
3. 開いた元の末尾から既存の literal materialization が正の名前つき位置になるケースと、値側の opaque report だけにとどまるケースを区別する。言語判断の追加なし。質問ノート 0 件。
