# C573 | I-111 S1 元ソースを保つ tape の契約を固定

**成果:** 元ファイル中の位置・所属・候補を捨てない S1 の命題を固定した。seed 実例にはすべての条件を満たす具体 tape があり、同じファイル・実 call に対する exact tape は（存在すれば）一意と Lean で示した。任意の入力に対する生成器とその完全性はこの周では証明していない。

## 入力と作業範囲

- 作業開始 `2026-12-02T01:27:58.651281Z`、公開先 `work/dots-main` のみ。作業前・途中に [統合先](https://github.com/momota1029/yulang/tree/dafc59e8f459012345123c374858ff30c7712323)、[standing orders](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/notes/plan/dots-standing-orders.md)（`7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`）・[inbox](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/notes/plan/dots-inbox.md)（`e0da31f94adb0cde3de7a2c04d7695322f89a893`）を確認。最新 I-113。I-112 の閉じた修理を再実施せず、I-111 の中間段へ進んだ。C572 完了 `f088f56504f308a3779c704d59baa93b2cec9144` から。心拍は canonical と legacy の両方。
- C570 の命題 `aa4f48d98a6b8bb03ccfb81e0ad5bca35bc3e5fc` と例 `5fc077f9be366aa9237a2bcaa94cd2763fcffe3c` は固定したまま再検証。Yulang2 の比較根拠は [C572 の記録](dots-cycle-572.md) の role/more・record・X1/X7–11 の既読範囲を使用。C572 の I-113 パーサ確認（元四ファイルで回復 0）を参照し、C573 は Rust パーサを再実行せず、別の Lean 小文法の契約を検証。比較した仕様は統合 pin の §4.2、§6.2/6.3、§3.1。補間は raw bytes の保存対象で、平文値として確定しない。

## 何を証明したか

1. [契約・live 前提照合](https://github.com/momota1029/yulang/commit/81d37b08cdd3036b880404c0e0257fcc2a1a036a): 入力の仮定は同じ C570 `SyntaxScope f` と実 `CallAt f q c` だけ。出力は独立な 14 条件の `ExactTape`。位置つき文と子、元の byte、絞り込む前の impl registry と字句参照、LF の間隔、元全文・構文の二つの復元を別に要求する。型付き作者、選出結果、table、モデルを入力から受け取らない。未証明の固定命題を引数とした型検査で、seed、再帰 Keep、重複 impl、UTF-8 `束ねる⛄`、元 span の `%{u}` の五実入力すべてに実際に適用できることを確認した。
2. [seed の閉じた証明](https://github.com/momota1029/yulang/commit/de8d2499c0b3e43d8ca8c481caff0614c9073f43): 手で組んだ具体 tape が全条件を満たす。実測 `(481, some 11, 11, [3,4,6,8], 12, 12)` = bytes、復元された文の個数、子、元 impl 番号、字句参照、LF gap。seed 内でも同じ impl 内の where と RHS は別の子。同じ範囲の子の bytes だけを変えると全体 bytes と構文の復元を両方通るが、独立な子の関係は拒否する。別の owner/字句参照先を付けたもの、重複 impl の片方を落とすものも拒否した。
3. [同名 method の競合](https://github.com/momota1029/yulang/commit/8dc11be06e5b917085c13c21e6ed6b84c49d8c76): 528 byte の別の実ファイルの call 11 から role 5 と 9 の両方を保持する。正例の参照選出 `Selects` が成立しない場合でも syntax と call の前提は成立する。パーサの診断・一般のエラー分類はここで主張しない。
4. [一意性と重複子](https://github.com/momota1029/yulang/commit/1ff6aab62086a0fdc045bca3c58d70624ab972bd): 二つの `ExactTape f q c` は全七フィールドが一致。とくに集合として同じ子や参照を持つだけでは足りず、厳密順から列そのものが決まる。同じ子の重複は membership と両復元を通過しても厳密順を破り、契約を満たさない。

## 検証

Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) の対象別検証のみ。新規 10 module / 4 中心 audit と独立の decoder audit 1件、すべての実コードを GitHub の固定 blob から取り直して `--trust=0 -DwarningAsError=true` で再実行し終了 0。五監査ログはローカル出力と byte 一致。46 件のうち標準 `propext`、`Classical.choice`、`Quot.sound` の外なし。新規公理、`sorry`、`native_decide` なし。中心対象の閉包 4,387 件、ソース blob と import DAG 一致の 4,371 件を再利用し、16 件（C570 固定入力 2 件と当周の中心 14 件）を厳格検証。独立 decoder audit も同じ公開ソースの再検証で終了 0。全体 `lake build`・`verify-lean.sh` は未実行。統合先、仕様、パーサ、凍結成果、署名段は変更していない。

Audit 出力 SHA-256: `Frozen 320a3d9fcd576ffe85ad3d7bfed718e1e35d393a12c73521ff9e0726a04dbdb4`; `SeedExact 67fcd893e6b3fbdf59f01e6b5b0b86b2a505e3e580ac44ee622a7ba3064def65`; `MethodRivals 46033ae88f7dc2382fedb88b6d4800ae9d4b00f1f3ce690884ef1643123a4083`; `Canonical 11dbf1ac8b4a7cbee8593fdef8786bbdd34f31fc0bf14eae9243cc3ec3d55665`; `DecoderPreflight 6a96debd5e7da0611222da68c78b90f506d7ba1a48522a00c4985b71c5f267a4`。

## 補助検証と次

[別枠の decoder 事前検証](https://github.com/momota1029/yulang/blob/c076a709a0efa4832a3de0e9892dea6ba1b6b250/lean/Audit/Cycle573I111S1DecoderPreflight.lean)では、同一の owner・種別の子は一意で、書かれていない where は読み出されないことを確認。`SpanScope`、元位置つき top の lookup と子の正確な被覆だけで、全 located statement の復元式が従うことも証明した。この補題は `ExactTape.wholeSyntax` を仮定せず、生成器を構成もしない。

[設計](../design/dots-cycle-573-s1-original-tape.md) の、同じ元 `zipIdx` から top/child/registry と全関係を作るところから。独立の先行検査として、単調な byte 境界列の extract の連結が全 bytes を再生する補題と、全要素での `some` の一致から `List.mapM` の一致を示す補題を厳格検証した（公開15ファイルとは別）。実 grammar の gap/lookup に適用する作業は次周。S2 の型付き著者出所、一般の checker／元ファイルからの完全性、G04/G07 はまだ主張しない。

検証終了 `2026-12-02T02:18:15.646Z`。完成時には canonical / legacy を同時に更新。
