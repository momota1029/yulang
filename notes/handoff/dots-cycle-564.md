# cycle 564: 固定していた元 G07 と G08 の供給を両方証明

I-109 段4（固定 C563 から 2 / 3）。[証明](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74OriginalG07G08SupplyProof564.lean) は `OriginalG07G08SupplyGoal563` そのもの。証明 commit `d5dba32ffc2a026b14ada54673fc0b7a94b36834`。[設計](../design/dots-cycle-564-shared-original-g07-g08-supply.md)。C563 の固定本文、元 G07/G08、旧 checker の blob を変更していない。

## 何を証明したか

- **G07 / 完全性側**: `original_split_source_producer_holds564`。旧 `SourceSupply507` 形式の下、任意の元問題と ledger ごとに一つの `SeparateChosenInputs517` を取れる。その**同じ**供給に対し、任意の独立に exact な selected 報告ごとに、有限観測を復元した元アンカーを一つ選べる。その preorder の各行について、完全な同じ元 request と同じ読み取り位置で勝者と本体の両方が読める。報告の全フィールド（残余キー、下・上、使用キー、tree／判定／書込み）に忠実な番号を付け、報告番号と木内位置を組にする。proof term や任意の捕捉関数に番号は付けない。これは**古典的な存在証明**で、有限表やコンパイラが実行できる検索の実装ではない。元の宣言 ordinal と読み取り位置を区別する。
- **G08 / 完全性・健全性側**: `original_finite_catalogue_producer_holds564`。旧 `SourceSupply521` 形式の下、任意の元問題と ledger ごとに、報告・frame・where に先立つ**一つの有限 catalogue** を構成した。元の visible/raw ordinal、実引数と literal head、元の origin、独立 lower/upper と元 centre の普通方程式、承認済み nominal の元観測を、従来の正の checker で絞る。全 item が元の検査を通る。独立な exact frame、順序付きグループ、元 where 報告が与えられたら、元の順序の wires を**既にあるリストから**選び、旧 checker を通す。body、where、B6 の書込みを選び直さない。候補の重複削除、選出、効率の上限は主張しない。
- **合成 / 補助**: `fixed_original_g07_g08_supply_goal_holds564`。旧 `SourceSupply522` を外から仮定していない。固定 C507 の既存証明と合わせると `SourceSupply522`、さらに既存の `G07Goal515` に接続できることを、公開バイトの別の厳格スコープでも確認（`53e1b5cf878b7d6b1c3e8fe6325928f43fc503a77941cdccf6824c18bfd4c6c9`）。I-103 の抑止、元の literal 書込み後の意味、I-108 の端点・unused を変更していない。G03b、G20/G21 の残り、全 M1 は扱っていない。

## 実例と検証

- 七つの新規モジュールを公式 Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) で `lean -j 1 --trust=0 -DwarningAsError=true`、それぞれ exit 0。旧依存 4,976 件は元の Git 値と依存名を照合済みの厳格成果を同一版のみ再利用。公開した7ファイルを固定 commit から base64 で読み直し、バイトと Git blob を照合して別の出力先で全て再検査、exit 0。公理監査15宣言も両方 exit 0、出力完全一致 SHA-256 `237e8abb9680d6dda32c662d8c2d0ff826fd6d8f144b805fe2d9a8c9fdd2433b`。標準 `propext`, `Classical.choice`, `Quot.sound` のみ。
- G07 の元 fixture で共有欄と同じ literal writes が得られる。G08 の元の mixed fixture で、生成 catalogue の plain と nominal から実 where 子と二本の B6 が再現される。空 where・書込み順の反転は拒否。独立 plain lower が欠ける版では nominal だけが残り、全報告は拒否。G08 の具体例は `decide +kernel` で確認。別途の任意の VM `#eval` は85秒の上限で中断し、検証の成功に含めていない。
- 全体 Lake、全体 gate、Rust、Yulang2 実機は未実行。Yulang2 との照合は旧 `work/dots-audit` X5/X6 と spec §6.3。旧 X5/X6 は構造 variant head の parser/lowering までで、この命題の実機確認ではない。使用量枠は不明。

## 公開と次

実開始 `2026-12-01T16:33:26.456Z`、報告作成 `2026-12-01T16:55:16.298Z`（約 21 分）。権威 `0c5b2ed8d0c65dd211f3e07731d829c4e1cfb714` の常設 `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、I-109 inbox `36b2494192f2ea370f261d712f02599f9d6f04dd`、元 C563 完了を再確認。開始心拍、約10分の G07 検証済み途中版 `a07514c4e483eac581ec6e2320e1b057a28aceef`、約20分の両証明 `d5dba32ffc2a026b14ada54673fc0b7a94b36834`、本報告と完了心拍。変更は `work/dots-main` のみ、非 force。新規 Lean 7、集約7行・公理監査15行の追記、設計と索引、本報告と心拍のみ。意味の新規判断・質問はない。次周は最新 inbox を再読し、指示が同じなら段5の **G03b の固定命題だけ**を取る。固定周では証明を始めない。
