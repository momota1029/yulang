# C575 | I-111 S2 の検収目標を凍結

S1 は前周の `Emit574.frozen_surface_S1_goal : SurfaceS1Goal573` で閉じたまま。今回は S2 第1周として、**元の `SyntaxScope f` と `CallAt f q c` だけ**から、実際に出た S1 tape を入力にした型付け・生制約生成の命題 `SurfaceS2Goal575` を固定した。命題を宣言し、元ソース上の三つの厳密な出力を別々に証明した。**一般の S2 生成器及びその健全性・完全性は未証明**。

## 固定したもの

- `ExactPrefix` は、同じ tape の call を読み戻し、元の名前・行番号・RHS 範囲・`()` の実バイト列・入出力の書かれた型・list と item の型スロットに照らし合わせる。実 enum の値か、先に書かれた再帰 binder の戻り値かを区別する。
- 受け付ける role の一覧は元の `methodRoles` の全行で、各署名の末尾に実際の `str` を要求する。root role は列挙が単独のときだけ。impl の選出、再帰の head 推論、where の解決、補間の型付けはここでは行わない。
- 再帰の注記 `int` は元の UTF-8 バイト位置から読む。戻り値と RHS のアドレスは別。再帰証跡の欠落と重複を禁じ、式・区間辺は前周から独立した `SourceEquation` / `SourceInterval` と双方向一致させる。直接の逆向き辺（戻り値→自己 RHS）は一般の元規則にない。これは solver の推移閉包を否定する主張ではない。

## 実入力と反証試験

| 元の入力 | 公開した有限検収 | 位置づけ |
|---|---|---|
| seed `[Elem::Value].show_pack ()` | 再帰宣言1件の注記 bytes [421,424)、`()` [478,480)、root (5,ShowPack)、式3本、辺 (37,36) | 実 S1 入力と手で構成した完全な `ExactPrefix`（健全性・完全性の有限検収） |
| Keep `[loop 0].keep ()` | 同じ注記、`()` [470,472)、root (7,Keep)、式2本、辺 (37,36), (36,43), (43,36) | 独立な戻り値・item 間の両向き辺を保持。最後の辺を落とす偽出力は拒否（完全性） |
| 既存の第3入力 `[loop 0].show_pack ()` | 478 bytes、`()` [475,477)、式2本、Keep と同じ3辺。元の正の `SelectsDictionary` は成立しない | S2 の証跡は選出成功を前提にしない（境界） |
| 元の同名 method の競合 | ShowPack (5) と Spare (9) を両方保持、root は `none`。片方を選んだ偽証跡及びずらした `()`・`int` は拒否 | 候補の欠落・捏造を防ぐ検収（健全性） |
| 競合例で元の再帰行が一つ後ろ | owner 9→10、`int` [468,471)、戻り/RHS 40/41。新 (41,40) は正しく、古い (37,36) は不可 | 旧アドレス固定を排除する検収（健全性） |

この四つの実 S1 入力（seed、Keep、競合、元の第3入力）はすべて C574 の同じ emitter を利用する。凍結命題を仮定した場合に四つを導ける確認は、命題自体の証明に数えていない。独立のバイト補助では UTF-8 部分区間の一般補題、および `束⛄int.` の実バイト位置を厳格検査した。主型性や一般 M1 の三つ組を主張しない。

## 読み戻しと検証

- 入力: `integration/m1-final` = `dafc59e8f459012345123c374858ff30c7712323`、standing orders = `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、inbox = `e0da31f94adb0cde3de7a2c04d7695322f89a893` (最新 I-113、今回 I-111 S2 を継続)。前回は `f6676cf6f4476def2dc4075ada252c63ee72d9e3` の完成状態から再開、障害復旧は不要だった。
- 凍結ファイル blob `18a75ee5f1b7a09ce9e7ee772c76d110ebf375b3` は最初の公開 `9d19fe0a410e590b38d9612884e131bdeb8656b7` 以降不変。Lean 新規 7 モジュール＋独立監査 5 ファイルの **12 本すべて**を GitHub の固定 blob から読み戻し、Lean 4.35.0 (toolchain commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) で `lean -j 1 --trust=0 -DwarningAsError=true` を実行、全て exit 0。依存は同じ source blob と import DAG を照合した既検証物だけを使用し、12 件を再利用索引に追加した。umbrella は7 import 行の追記のみで、全体のコンパイルはしていない。
- 公理検査は `Frozen` 10、`ExactExamples` 18、`Guards` 5、`ThirdAndShift` 6、`ByteWindowPreflight` 4 の計 **43 項目**。標準 `propext`, `Classical.choice`, `Quot.sound` のみ。新しい `sorry`、`admit`、`axiom`、`native_decide` なし。
- ログ SHA-256（同じ順）: `5fbe71b4ea12fff112e8e0fa8fad995e853a43cd4acfea7cf6a4eaa68fe5e3b3`, `ee9c684edd4fd97caba0523b6e973700cd555f7ff38079ffebef749bc9bbd3cc`, `e31ad41b4b480909d63efb77ddafe7d92a80143a8df2e85afe5d524737657695`, `1c923cfdbda2a2a2d3493f1a2d2823318dd2360b82e1ae25f6e0710c73d5ac6c`, `eebf21ac3c674cb305788d25380fb44960eb2f1a98ecccd664743d5edb5874d4`。全体の `lake build` と `tools/verify-lean.sh` は現行指示どおり実行していない。
- Yulang2/パーサ照合: C572 の変更されていない原文・固定 pin の recovery 0 の4例を再利用。今周のパーサ再実行、Yulang2 実機再実行、旧版の意味論の持ち込みは行っていない。S2 の区間や role の主張は C570 の規則と C574 の実 tape を直接照合した。

## 次周：固定命題を閉じるための依存順

設計は [S2 分解](../design/dots-cycle-575-s2-fixed-typing.md)。残る主要な補題群は（1）元の tape から同一 `File` の復元、（2）`SourceSpelling` と `SpanScope` から `()`/`int`/署名末尾の一般証跡、（3）`Binds` と名前・行の一意性から item/rec/role の有限構築、（4）元規則に対する raw 式・辺生成の二方向一致、（5）同じ凍結命題への結合。（1）は既存 `ExactTape.wholeBytes` と `wholeSyntax` だけで、（2）の `()`・`int`・`str` は実 `SyntaxScope` だけで証明できることを、独立なローカル厳格試験で確認した（公開12本・43項目とは別）。第2周はこの部品から仕上げ、S3・再帰 head・K2・選出の証明へは先に進まない。
