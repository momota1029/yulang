# C567 / I-109 固定 5 段の受入再検査

I-109 は更新されておらず、追加段は開始していない。C557/559/561/563/565 で固定した各 Prop の本文・Git blob が固定時と C566 完了点で全て同一。C558/560/562/564/566 の証明を [独立の照合](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle567I109Acceptance.lean) の同一 Lean 環境で合わせ、全5命題および既存の C507 と合わせた SourceSupply522 を確認した。[使える前提と残る接続](../design/dots-cycle-567-i109-acceptance-map.md) に表を置いた。C551 の当時の一覧と本体は編集していない。

- 固定範囲の未達はない。ただし全宣言・全 lowering・全 M1 の健全性／完全性／主型性ではない。GD₁ の有限断片、G04 の古典的 Bool 証人と実行時の独立 signed continuation、元 tape と同じ TypedInput の対応、G07 の古典的な共有供給と G08 の有限 catalogue を別々に記録した。
- 旧 C566 の実 ordinary 例を再実行。before／片方向のみ／二方向の実 after の正の結果はそれぞれ `[true,false,false,false]`、`[true,false,false,false]`、`[true,true,false,false]`。元子1の検査結果は `some (true,[10,5,4])`。C562 の保留と grant、C564 の同じ元 where と二つの B6 の対照も参照・公理照会。いずれも G03b を言語上の負判定へ拡張しない。
- Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` の `lean -j 1 --trust=0 -DwarningAsError=true`。固定閉包 5009（4992 同一 Git blob のキャッシュを再利用、17 ソースを同一バイトから厳格ビルド）。10 監査 exit 0、公理照会のべ 120（すべて標準）。C566 boundary 最初の一回は新作業ツリーに対象 import の olean がなく exit 1、対象の実ファイルを同じ pin で追加再構築し exit 0。新規監査は中間公開の byte を独立パスに取得して再実行 exit 0、出力 SHA-256 `17f6a94b255bf547bffdc712fda773b0b25ce9cf41f421bc52663aa311aa70bd` 一致。全体 Lake、Rust、Yulang2 実機、監督側 gate は未実行。旧 Yulang2 の X5/X6 は parser/lowering の制限のまま。利用枠は不明。
- 実開始 `2026-12-01T19:34:47.851Z`、報告 `2026-12-01T19:40:18.360Z`。権威 `0c5b2ed8d0c65dd211f3e07731d829c4e1cfb714`、常設と inbox は C566 と同じ。前回完了 `e79827aa30b82ff12d9b74c69995eb71ff3d8810`。開始心拍、検証済み途中公開 `a72a822e4c0d9a8e740a7806938df74a46244745`、終端心拍。新規は照合用 audit 1、設計報告 1、本報告と心拍のみ。主集約、既存 Lean、spec、inbox、他ブランチは不変。

新しい段を始めず、次回も最新 inbox を先に見る。G20/G21 残件、モデルごとの／共通の戻り道、実行版の全 signed origin は今回の結果に含めていない。
