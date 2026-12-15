# cycle 563: G07 / G08 の元資料の生産目標を固定

I-109 段4、固定周（1 / 3）。[OriginalG07G08SupplyGoal563 : Prop](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74OriginalG07G08SupplyGoal563.lean) を、元の `G07OriginalSplitSourceProducer517 ∧ G08OriginalCatalogueProducer522` のまま固定。新規 goal blob `e595aff9d32cbda2527736aadc8462432f5447d2`、固定 commit `46b752fef73fdf2dbe56e55523f24b01f87962ac`。[定義の目標の読み方](../design/dots-cycle-563-original-g07-g08-supply.md)。

## 固定した量化

- **G07**: `SourceSupply507` の下、任意の元 `FullProblem` と `SourceLedger502` ごとに一つの `SeparateChosenInputs517` を、報告より先に取る。その後、任意の独立に exact な selected 報告について元の有限木のアンカーを一つ選べ、preorder の各行が同じ完全な元 request と同じ読み取り座席 `i` の選択欄・本体欄に入る。読み取り座席は実装の宣言 ordinal とは別で、`ReadsChosenPhysicalSlot517` は各行で `∃ i`。どの報告にも使える一つの欄を要するが、全証拠項の列挙や欄全体の有限性までは課さない。書込み後の同じ literal B6 の全モデル意味へ既存の C517 橋を使える範囲。
- **G08**: `SourceSupply521`（C507 と元 G07 生産の連言）の下、任意の同じ p と ledger ごとに `List FrozenGroupWire521` を報告より先に一つ取る。どの項目も元の plain または承認済み nominal 検査を通る。独立な元 frame、全グループと literal where 報告を得た後、元 report 順と同じ wires、その catalogue への全所属と同じ checker を通る code を得る。wires/code は報告ごとに選べるが、catalogue を選び直さない。
- `SourceSupply522` は既存の供給の連言であって、これを追加前提にして目標を即座に取り出さない。C562 で閉じた stage は元 tape が残る断片。今回の固定はそれに狭めず、旧量化 p/s を保持した。既存の二つの producer、`G07Goal515`、`G08Goal`、`SourceSupply521/522` は書き換えない。**今回の達成は固定のみ。両 producer の証明も公理化もしていない。**

## 読み直した旧結果と次の境界

- G07 C521 の実 root/child の選択欄と本体欄、および同じ literal 書込み前・後の適合例を再照合。C516 では使われない leaf target を変えると、同じ報告に多くの真の木を持たせられ、有限表で全証拠を読む要求は破れる。同じ報告を二欄の代表から読む既存例は残る。この反例は固定 G07 の「各報告につき一つのアンカー」を反証しない。次は報告を壊さない代表を、元の有限観測だけから一つの欄にまとめる。
- G08 C521 の各報告の packet 存在、C522 の mixed plain/nominal・実 where/B6 の非空例、片方の packet 抜けと独立 lower 不足の拒否を再照合。局所 existence や既存の `fixed_G08_closes_with_the_original_SourceSupply521_premise522` の証明を新しい共有 catalogue の生産とは数えない。次は有限な実 report 項目と、同じ組立てで使える代表 wire の選び方を分けて確認する。
- spec §6.3 と C551 の G07/G08 行を照合。I-103 抑止、I-104 の postwrite 意味、I-108 の実端点と unused を維持。旧 `work/dots-audit` の X5/X6 は構造 variant head の parser/lowering で止まっており、旧実機でこの証明を検証したとは言わない。質問ノート、G03b、G20/G21 の並行作業はなし。

## 検証と公開

- 公式 Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) で、新規定義と `#check/#print/#print axioms` を `lean -j 1 --trust=0 -DwarningAsError=true`、exit 0。GitHub の固定バイトを取り直し、厳格型検査と全照会を別パスで再実行して exit 0、照会出力も完全一致。SHA-256 `50c009e997a3937e01950899e6e030e5f929da7e5f6717b7ed64b6263592869d`。
- 本体の直接依存閉包は 4,938 ファイル（4,729 同一版再利用、209再検証）。旧例4 import まで含む閉包は 4,975（246再検証、追加37）。ソースの Git 値と依存名を全件照合。上記の旧定理について厳格監査8件も exit 0、いずれも標準の `propext, Classical.choice, Quot.sound` のみ。旧監査 SHA-256 `f4f8fd39225ffe8cebc8c0809ce15f49dd57bf5d197fba50a048e95d0969e858`。全体 Lake、全体 gate、Rust、Yulang2 は未実行。使用枠は不明。
- 実開始 `2026-12-01T15:30:30.288Z`、権威 `0c5b2ed8d0c65dd211f3e07731d829c4e1cfb714` の常設 `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、I-109 inbox `36b2494192f2ea370f261d712f02599f9d6f04dd` を読み直した。C562 `babcc04ad4558e410f69381290fc352bdf9fbe1f` 完了、全面 STOP なし。開始心拍 `bd322cdead4c47ccc6dbda0d5e98d4b2754d6f7e`、固定・再検証と旧境界監査までで約10分。固定・検証後は証明を始めない。`work/dots-main` のみ非 force。新定義1、設計1、集約 import/公理照会各1行、設計 index、心拍と本報告のみ。

次周: 最新 inbox を読み直し、同じ指示なら固定本文のまま先に G07 の報告代表と同一欄の構成、続いて G08 の共通 catalogue。固定 C563 から数えて C565 の報告まで。未解決なら一つの名前つき残件にして次の段へ進む。
