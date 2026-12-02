# C576 | 既存の S2 の固定目標を実行可能な形で証明

`Lower576.frozen_surface_S2_goal : SurfaceS2Goal575` が成立。前周が固定した命題（blob `18a75ee5f1b7a09ce9e7ee772c76d110ebf375b3`）は変更していない。元の `SyntaxScope f` と `CallAt f q c` だけで、**C574 がその場で生成した S1 tape** を共通の実行可能な `Lower576.lower` にかけ、`ExactPrefix` の全節を得る。既に型付け済みの入力、選出と安全性の証拠、適合モデルは不要。

## 何を証明したか

- **忠実な読み戻し・語彙（補助・健全性）:** `fileFromTape_exact` は tape の UTF-8 と位置付き原行から同じ `File` を復元。書かれた `()`、再帰宣言の `int`、全 matching role の末尾の `str` を元の byte slice に照合。署名中の情報であり、実装本文の型付けではない。
- **制約の過不足がない（健全性・完全性）:** 各再帰行の注記、戻り値と RHS、field 名を別々の証跡に出し、同じ owner を二重に出さない。式と区間辺のリストは C570 の独立な `SourceEquation`・`SourceInterval` と双方向一致。再帰の RHS→戻り値は片向き、実 call の item と戻り値の alias は両向きで、RHS と戻り値を等号で同一視しない。
- **値の出所（健全性・完全性）:** 元列挙宣言、または実際に先に宣言された再帰戻り値を元行から抽出。元の名前の重複禁止／再帰宣言数上限から、値の出所は一意。**role 名が一つ書かれていること**と **impl が選出されたこと**は別。同じ method の role が二つあれば両方を残し、root role は `none`。
- **任意の候補 tape を照合する入口（補助）:** `Checked576.checkedLower` は復元したソースから既存の S1 の検証を再実行した後で生成する。出力することと同じ call を持つ in-scope の正確な tape・同一の S2 出力であることを双方向に示した。元の links だけ消す、または call の番地だけ再帰行に移す回帰をともに拒否。同じ元ソースの構造整合性を検査する入口であり、外部パーサの検証、改ざん防止署名、実装候補の拒否判断ではない。

## 実入力と境界

| 実際の call | 実行結果 | 制約 |
|---|---|---|
| `[seed::one].show_pack ()` | `()` [478,480)、実 enum (0,seed,one)、role (5,ShowPack) | 3式、(37,36) |
| `[loop 0].keep ()` | `()` [470,472)、実再帰 owner 9、role (7,Keep) | 2式、(37,36),(36,43),(43,36) |
| `[loop 0].show_pack ()` | `()` [475,477)、実再帰 owner 9、role (5,ShowPack) | 2式、Keep と同じ3辺。元の正の `Selects` は不成立だが S2 は成立 |
| 同名 method の競合 | `()` [525,527)、ShowPack と Spare、root role なし | 3式、移動後の (41,40)。再帰の `int` は [468,471) |
| 手書きの別入力、本文に `束⛄`、再帰なし | `()` [131,133)、文字位置を代入した版は元の `SyntaxScope` 外 | 再帰証跡 0、式2、辺0 |

5例の実 emitter→lowerer を実行し、観測した結果を kernel でも照合。正式な型付け対象・式・辺の完全な双方向一致は一般定理であり、表の有限比較だけを証明と見なしていない。前報告の seed の表示 `Elem::Value` は説明上の取り違えで、固定実入力は `seed::one`（入力データ・定理は変更なし）。

現行 spec の [§6.4](../../spec/06-roles.md) では method の解決は receiver の下界に依存する。今回保存したのは候補署名であってこの解決ではない。また [§10.21](../../spec/10-inference-core.md) の有限グラフへの求解は後段であり、今回の片向き下界を解や同型に置き換えていない。

## 検証

- integration `dafc59e8f459012345123c374858ff30c7712323`、standing orders `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、inbox `e0da31f94adb0cde3de7a2c04d7695322f89a893`（最新 I-113）。C575 完了を確認して通常継続。パーサ/spec の pin は同一で、C572 の「元の4入力、回復0」を再利用。今回は parser を再実行せず、Rust・spec は変更していない。Yulang2 の再実行や、旧世代の規則の導入もなし。
- 現行 integration と共通する 4,371 個の import 閉包は exact blob 一致。レビュー枝にだけある先行の17モジュールを固定ソースから Lean 4.35.0（`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`）で厳格再構築。以前から履歴が分岐した枝を全体で付け替えることはせず、対象閉包を照合して新規差分だけを非 force で追加した。
- 今周の新規 6 モジュールと監査 4 本を、GitHub 上の固定版から読み戻したソースで再検証。`lean -j 1 --trust=0 -DwarningAsError=true` は全て exit 0。監査の実行結果は元ログと一致。集約ファイルは6 import 行の追記のみ。指示どおり全体の `lake build` や `tools/verify-lean.sh` は実行していない。
- 公理照合は、SourceRaw 10、Lower 23、Utf8 3、Checked 8 の計44項目。標準の `propext`, `Classical.choice`, `Quot.sound` のみ。新しい `sorry`、`admit`、`axiom`、`native_decide` なし。実行コードは選出済み出力や古典的供給をデータとして要求しない。
- 読み戻しの監査ログ SHA-256 (SourceRaw, Lower, Utf8, Checked): `72ec9f9fbe7c2772291d8a7249b064dffb7eaadfd45ffa3d6fe159c9fc4d6d74`, `ec3307d9deca97593d9a8c2b4160bdf7a3972f903c84cf015df025a8eca7ae38`, `1444d1ad07966b29747869c65915ea4ca483292227d414c2899524f749deba6e`, `b69495d4eb2657cb3ec7b27e572862e9627edf6097c1f65bb674f95300c4e502`。再利用索引 4,398 件はソース SHA と import DAG を照合済み。
- 有効な元 tape、links だけ欠落させた tape、非 call へ番地を移した tape を checked 入口で実行した結果は (true,false,false)。別のローカル小試験では、元の再帰注記を同バイト幅の `str` に置き換えた out-of-scope tape に対し、未検査の `lower` は候補を返せる一方、検査付き入口は拒否することを確認した。これは検査付き入口の役割の確認で、未検査入口の定理は元の限定のまま。

## 次周

S2 に残る補題はこの固定命題についてはなし。[S3 入力境界の引継ぎ](../design/dots-cycle-576-s3-input-boundary.md)。S3 の目標をまだ固定・証明していない。次周は元の `RegistryRow` / `WholeRegistry` を起点に、全 impl の ordinal と元行、literal where の位置、出力なしの型宣言を同じ C574/C576 の実データから供給する命題を先に固定する。CheckedTable の被覆と元 stage の対応を分け、元 reduction を用意できない正の候補を宣言時エラーにしない。C561 の output/releases は部品を別扱いし、「位置があるだけ」を著者由来の証拠にしない。実 seed と literal where のある入力で、凍結命題の全前提に同時に届くことを確認する。別の小さな厳格試験では、同名 method の実競合例で C570 の単独 root を要求する `SourceContext` はどの full problem にも成り立たないことを確認した。S3 の registry 被覆の量化と、単独 root を必要とする後段の入口を分ける理由である（公開44項目とは別）。**再帰 head、選出、K2、S3、断片全体の NoFalseRejection、主型性は今回証明していない。**
