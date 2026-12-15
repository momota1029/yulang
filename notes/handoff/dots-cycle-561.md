# cycle 561: 元の入力から SourceLedger を生産する目標を固定

I-109 段 3 の固定周（1 / 3）。[OriginalSourceLedgerProducerGoal561 : Prop](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74OriginalSourceLedgerGoal561.lean) を固定した。Lean blob `20eedcbd49633ff7711de58a4f6cb7794bebb742`、定義の [設計](../design/dots-cycle-561-original-source-ledger.md)、固定 commit `c29cfd28b07070ebb3d08056a01db0d7ff369c3f`。**今回の完成は命題の固定と検証。証明・公理化・compiler への実装はしていない。**

## 固定した量化と同じ元の入力

任意の元の FullProblem と、そこに実在する root/where 要求について、その要求に focus した有限の元イベントを入口とする。一つの ledger を作り、元の著者順・raw ordinal と行、出力行と元 issuer／候補／出力位置、実完了印、where の元座標を照合する。既存 Table の座席を元 tape の同じ座席に対応させ、同じ式を持つ別の raw 行を置き換えない。旧スナップショットと retained state は変更しない。

- 既存の `SourceLedger502`、`Table`、`PriorPhase`、`TypedInput`、受理済み wire、同じ要求の完成 report を入力に要求しない。著者の原票自体は dispatch 前に保存された入力とし、その真正性を raw 式の一致だけで推論しない。
- 出力側の ordinary の元行は `AuthoredOutput393` の実書込みに結ぶ。native の元位置は原義の origin と実 route、元 occurrence、役割、元宣言・出力 ordinal、出力名と target を保持する。一般の completion は任意の Bool で作らず、先行 issuer の同じ元 frame を持つ既存 C405 の独立した有限の選出演繹が実際に selected で終わるものだけ。現在の release はそれに加えて同じ native 位置と実 phase grant を要求する。裸の output 行は完了や grant ではない。
- 各 authored 入力ごとに、元の二重 ordinal を持つ選択列、最初に観測した元行、その元 Read を使える prior を結論にする。各 released 入力ごとに、同じ raw ordinal・行・旧 owner・native write・origin ordinal の association を保持。旧 owner と native stamp を同一視しない。旧 frame の open-where 位置は元 C498 reader に渡し、他候補を選び直さない。
- 同じ一つの ledger に `SourceAuthority507 ∧ SourceCertificates507 ∧ SourceModelSound507` を要求する。G05/G06 は守り付きの意味で、G06 の正の衝突には同じ元の候補位置で全 capture を通じて実 native 読みが無いことを明記した。I-103 の抑止は新しい保留・拒否・選択の規則ではない。

## 検証と範囲

- 公式 Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)。3 import の必要閉包 4,691 ファイルを同じ固定 Git の bytes 規格で照合、4,556 件を再利用し、必要な 135 件を直接 `lean -j 1 --trust=0 -DwarningAsError=true` で厳格再コンパイル。閉包 SHA-256 `7753e5022e76d5494f9034c9597268268d2b2a1493daf692032611ed79f5509c`。
- 新規一ファイルと型・依存公理の照会がともに exit 0。同じ公開 blob を取得し直して厳密にバイト照合し、別のパスで同じ厳格型検査と照会がともに exit 0。固定定義の公理照会は標準の `propext, Classical.choice, Quot.sound` のみ。命題の証明ではない。
- 固定に続いて既存側を 59 依存だけ追加で厳格確認し、既存 C405 選択、C502 旧 scalar、C503 native/ordinary 反例、C507 正の mismatch 抑止と認可 window 内不一致の旧 Audit 5 件（38 照会）を固定 Git バイトで再検査、すべて exit 0。旧 C502 の Bool fixture は新 stage 全体の実例とは数えない。新 stage が生成される範囲の確認は次周。
- spec §6.3 の未完了出力を根拠にしない規則を照合。旧 Yulang2 資料の X4 は注釈の構文不対応であり、この証明の根拠にしていない。新しい Yulang2 実機・Rust・全 Lake・監督側 gate は未実行。I-108 の端点 graph は変更せず、G07/G08、G03b、G20/G21 は未着手。質問ノートなし。利用枠は不明。
- 元権威 `0c5b2ed8d0c65dd211f3e07731d829c4e1cfb714`、常設 `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、I-109 `36b2494192f2ea370f261d712f02599f9d6f04dd`。C560 完了 `10beb9a9610560dad29fb3c9e703434fb51d964c` を確認。分岐後の integration 側差分は inbox のみ、権威を直接取得し、plans は変更しない。開始心拍 `824f2a892cb08825394ab9bc2e307094c4327c3b`、約 10 分 `689a741699a18573e2e6fc86bcea0276f6a2df34`、20 分 `1000cff57a8255fd35c7bb71239d66a3b574bde3`。非 force の `work/dots-main` のみ。追加 Lean 1、設計 1、集約の import と公理照会各 1 行、設計 index に 1 リンク、心拍と本報告だけ。実開始 13:32:39 UTC、約 21 分。固定・公開と旧境界監査を終え、固定周なので証明や別の段に進まない。

## 次

定義を変えず、次周（2 / 3）は元 tape から一つの Table と support を作り、完全な元座席対応、元選択列の stamp 再生、native grant と旧 owner の対応を保つ。C507 は ledger を受け取った**後の**供給としてそのまま使う。任意の旧スナップショットから元テープを復元すること、C405 外の完了を作ること、G04 の `TypedInput` や診断全体を生成することはこの固定目標の範囲外。期限は C563 の報告まで。
