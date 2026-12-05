# C649: I-131 の凍結命題を両方向とも証明

I-131 の計数上の第2周。C648 の命題 `ScopedKnownDirectVisibilityI131648`
は変更せず、`scoped_known_direct_visibility_holds649` がその型を持つことを
厳格に確認した。順方向は、可視な候補とその報告・配線から元ファイルの位置まで
復元する。逆方向は C648 の証明をそのまま使う。原本の整形や位置が合っていることを
追加前提に置いていない（従来の宣言的な読込み・範囲条件はそのまま）。

- 開始 08:28:03 UTC。I-132 の独立監査を含む integration の基準は
  `f8889d4d639f1186955d826661baccc3f2338c5e`。固定命題の blob は
  `2cf4216d67ec1390cdc06cd261fb48d4b47bfdd3`。
- [本証明](../../lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I131Forward649.lean)、
  [証明の地図](../design/i131-c649/proof-map.md)、
  [実バイト列への適用](../../lean/Audit/I131C649LiteralApply.lean)、
  [再生手順](../design/i131-c649/replay.md)。
- 中間公開の本証明は `ddb033b3bcc8d2582fd11a78dc3a7c7c84c13e3f`。
  追加の原本証明と補助対照は `43363cfd86c9269377b8caabf5232080866c00e5`。
  C648 終了時との差分は今回の新規 proof/audit と心拍・報告のみ。
  integration、仕様、実装、既存凍結ファイルは変更していない。

## 証明で埋めたところ

1. **ブロックの同定。** 先頭の仮想 LF と末尾の実 LF を含め、重なりを許して
   連続 LF ペアを数える。n ブロックの数は n−1 と各ブロックの非負の余分の和。
   独立な字句側では余分が零。同じバイト列と同じ出現番号から得たブロック数を
   照合すれば、投影側も全て余分が零になる。空・先頭／末尾 LF・連続 LF を
   前提で除外せず、既存の一意性補題で実際のブロック列を得る。
2. **role の段。** 実際の再生の visit 列と metadata を同じ seat で zip する。
   照合された二引数 role で、明示・default 本体、到達した where、選出行
   （ある場合のみ）、producer root、保持型／本体の四窓、binding の使用位置と
   両入力端点を元ブロックに結ぶ。候補なし・曖昧・K2 に選出行を足さない。
3. **上の段。** companion の有無を含む正確な UTF-8 prefix を取る。
   成功なら member、binding 使用、保持型／本体の四窓。同じ段の衝突なら
   名目 field と with: method の二窓を結び、role の配線を生成しない。
   C648 の位置復元で、同じ実体化元のファイル・行・バイト窓へ戻す。

順方向の完全性と逆方向の健全性。新しい主型性定理ではない。範囲は既知の
受け手、同じ band の entry と直下の mod、一つの release と一つの投影、
二つの通常位置。producer の書面上の一意 head と nominal read agreement、
以前の上段ガードを保持。一般 import／再公開／合流／別 band、未知の受け手、
effect 行、row/native/signed 位置、複数 release、飽和、Rust は対象外。

## 実ファイルと厳格検証

- 公開版から本証明の対象29パス、追加証明の対象12パスを取得して照合。
  新規 Lean の内容と blob を確認し、10 個の既存 I-131 モジュールと6個の
  新規中核モジュール、原本証明の5モジュールを新規出力で再構築した。
  I-131 より前の固定依存オブジェクトは再利用。Lean 4.35.0
  (eb6cafb7290e8bd5f2937522d8d804f58f02bafc)、
  `-j 1 --trust=0 -DwarningAsError=true`。中核の監査は継承889宣言と
  新規135宣言、原本証明の監査は148宣言。それぞれ標準3公理のみ。
  追加のファイル表の順序不変の両定理も同じ公理。全体 Lake build、
  compiler 実機、監督役の独立監査を主張しない。
- `nested_literal_complete649` と `direct_literal_complete649` は、外部の
  6ファイルと照合した厳密な UTF-8 リテラルから、それぞれの reader/pack の
  前提をすべて Lean で構成し、凍結命題を適用した。正例は同じ entry の
  他の行をすべて否定する定理も証明。存在証明は特定の出力まで kernel 内で
  評価するものではない。別の実行対照で、別ファイルの nestedgood.yu の選出と
  direct の K2（選出なし）を確認した。
- 既存 I-131 の37対照＋原本照合5件、288 layout 中192の有効例、
  16,104 語の LF 費用、3種類の上段 binding 使用位置と各1バイトずれの拒否。
  同綴り・同じ ordinal の別ファイル、可視な impl の除去、未読込み候補の追加、
  異なる呼出し、where の別ファイルすり替えを拒否。直下の our/pub、未読込み・my、
  両順の曖昧・K2、別々の根の範囲、明示的 use、上段成功と衝突を再生。
- 追加で `run_pilot_permutation649`。原本を格納したファイル表の列挙順だけ
  を変えても、採否・配線・元ファイル位置を含む結果は変わらない。
  ソース内部の mod の並びを変える主張ではない。実7例の840並べ替えを再生。
- 既存 C635/C640/C642/C643/C645/C646 の43/12/15/15/20/25対照も変更なしで
  再生し、すべて終了0。新証明は sorry、admit、native_decide 不使用。
  [中核の公開版再生](../design/i131-c649/focused-readback.txt) と
  [原本・追加対照の公開版再生](../design/i131-c649/literal-readback.txt)。

次は監督役の独立監査または次の inbox を待つ。凍結命題や言語の範囲は広げない。
