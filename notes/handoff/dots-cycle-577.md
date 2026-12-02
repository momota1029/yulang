# C577 | S3 の宣言・元イベントの境界を固定

SurfaceS3Goal577 を固定した。前周で証明済みの S2 と同じ元ソース・実 call だけを前提にし、C574 が実際に出した tape と C576 の実型付け結果から、**元の実装宣言の全順序、宣言の検査表、where と式の原位置**を取り出す命題。scope に候補が選出されたこと、root が単独であること、適合モデル、caller 提供の検査表を加えていない。S3 の命題を固定した最初の周なので、一般の S3 生成器・命題の証明は未実装。

## 実例で通った範囲

- 元の seed の実 S1・S2 が揃った上で、手で組み立てた出力が **ExactStage の全節**を満たした。元の impl 4 行は statement [3,4,6,8]、同じ元 bundle と実の S2 状態を使った既存 CheckedTable の ID は [19,20,22,24]。これは名前を借りた新しい表でなく、既存の PreparedDeclarations463.prepareTable に実 GD1 の検査を通したもの（健全性・完全性の非退化検収）。
- literal where は registry ordinal 2 / statement 6 / bytes [269,287) / child role の statement 2 / binder 22。実の素の式は順に receiver、enum item、再帰 RHS。実再帰辺 (37,36) をそのまま保持。ShowPack の正しい ordinal 2 の検査は true、同じ宣言に ordinal 1 を付け替えると false。
- 同じ凍結命題を**仮定として** seed、Keep、再帰 where、同名 method の競合、同じ impl head の競合の5入力に実際に適用した。元文字列に ShowAtom seed を足した別例では、等しい head の実2行（ordinal 0/4、statement 3/9）を異なる ID と元本文 "seed"／"shadow" のまま持つことが、正しい S3 出力の必須条件（被覆）。この追加例について Rust のパーサ再実行はしていない。
- 位置だけずらした where、同じ式を別の再帰行の出所と偽ったもの、真の検査 flag を落としたもの、同じ行数で別 ordinal を使い回したもの、元にない constructor fallback を拒否した（独立性・健全性）。最後の例では既存 GD1 の正の宣言検査自体は true のままなので、元語彙の検収が別に要る。
- 主型性、body の型付け、再帰 head、実 where の child 具体化、候補選出、K2、最後の NoFalseRejection(A) は今回は証明していない。

## 検証

- 前回完了 bc168ba0621fff40bd5bf5e96cd0f1385f83ba69 から、integration dafc59e8f459012345123c374858ff30c7712323 と作業の import 閉包を照合。4,396件の依存のうち4,376件は現行 integration と同一、20件は先に公開済みの作業枝のみ。旧検証済み4,371件を再利用し、残る25件を固定 blob から再ビルド。凍結命題の blob 354f12e034b4cf7e97e16bd343b9f47cb6bbb831 は、最初の公開 7b003fe924ae30b90a9d1f04705eae4fae976192 から不変。S1・S2 の命題と実行コードも変更なし。
- Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc)、実行 lean -j 1 --trust=0 -DwarningAsError=true。定義・実例3ファイル＋独立監査2ファイルを GitHub の同一 blob で再実行しすべて exit 0。監査は 18＋5 の計23項目。標準 propext、Classical.choice、Quot.sound のみ。未完証明や追加公理なし。集約 import は3行の追記のみで、全体の lake build や tools/verify-lean.sh は指示どおり実行していない。
- Exact audit SHA-256: Frozen 326f817cea6d0f1beb1e725a25fb70b3553821cc4aa3e7a7b8cf1bd9c13ead83、Guards 35c2417a278a2e854b1c6b946a8aa593d74bed8a03903635b363aa25f1ceabbe。再利用索引4,401件。
- inbox I-113、standing orders と integration の pin は不変。C572 の original Rust parser 4入力 recovery 0 の記録を再利用。Yulang2 の挙動は今回追加せず、現行 [spec §6.3–6.4](../../spec/06-roles.md) の実解決を raw 語彙・宣言の正の検査から区別した。[§10.21](../../spec/10-inference-core.md) の再帰求解は行っていない。

## 次周

手順と範囲は [凍結した宣言と元イベント](../design/dots-cycle-577-s3-fixed-declaration-shell.md)。元の宣言位置と in-scope 名から実 bundle と全 registry を組み立て、実 GD1 と静的元イベントの証跡を同じ tape へ閉じる。最初の補助は registry の本来の順序と role/where の名前の一意性。元式の位置だけから C561 の実 AuthoredInputEvent が自動的にできるわけではない。C561/C562 の AuthoredBodyFrame、具体化された where の read、元 StageCorrespondence を与える残りは別に記録した。静的境界だけを完了しても C570 設計の S3 全体が完成したとは数えない。
