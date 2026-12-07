# C676 — I-141: 固定済みの再帰核の推論健全性を証明

開始 2026-12-07T02:34:25.950Z、終了 2026-12-07T02:37:16.006Z UTC（2.83 分）。統合 `03a3ae5322bf2b41606a483bc93175f76b8ad680`、inbox `6e1e04e37656dd0b27872de410ceb11908f1bd31`、常設 `0f40b5deed9f1b398384c57bfd667ec4ca21bdbb`。C675 の完了心拍と報告を確認。命題を固定した周を第1周とする I-141 の第2周。使用量枠は不明。

## 健全性

**`Yulang.I141.C676.resolved_recursive_core_sound676`** は C675 が先に固定した `Yulang.I141.C675.ResolvedRecursiveCoreSoundnessI141C675` を変更せずに証明した。任意のスコープ数、閉じた環境・操作宣言と名前解決済み再帰 AST を持つ任意の入力、実際の `infer` が返した任意の代替スキームについて、その任意の行・値パラメータによる具体化が元の入力の独立な宣言的型付けを満たす。行は `Common.Row` で有限台の仮定なし。別の solver の回答、整形式性や求解成功を示す外部証拠を前提にしていない。代替スキームの実際の返却への所属が条件で、拒否・保留からの型付けも、解の取り逃しがないことも主張しない。

- `erase_zero_universals_exact`: 任意の formula・割当てで、0 個の局所型変数の全称束縛を消す前後の充足が同値。
- `raw_models_exact`: 任意の入力・結果で、出力位置にその結果を置いた生成制約の充足と、元の宣言・環境・式に対する独立 Typing が同値。
- `solve_clause_members_model`: 任意の実返却代替および任意の自由パラメータで、元の clause を満たす。flat 行検査を解として使わず、後段の実 signed 行・値 solver の全具体化からその assignment を復元。
- `infer_members_model`: 直接正規化と前処理を経由する正規化のどちらで返った場合も、実返却スキームの全具体化が元の formula を満たす。これを独立 Typing に接続し、行 solver や生成器単体ではなく凍結済み推論器全体の健全性とした。

## 検証・公開

- Lean 4.35.0、公式ビルド eb6cafb7290e8bd5f2937522d8d804f58f02bafc。統合 Lean tree `2f04d99a36301dc5135cb54c0d37ccefd314a414` の211 source/config blob を GitHub とローカルで照合。 `LEAN_NUM_THREADS=1 lake build --wfail +Yulang.I141ResolvedCoreSound676:olean` は exit 0、214 jobs。 `lake env lean --trust=0 -DwarningAsError=true -j 1 Audit/I141C676.lean` は exit 0。
- 元の AST 対照16件を再実行。恒等関数・effect 付き適用・shallow handler は受理、非関数の適用・型違い payload は拒否。純粋な受け手に対し、handler を外す／arm で再送出する／effect を保護したまま渡すと拒否し、保護を解除して handler に通すと受理した。pair 射影・field・局所 let も受理。実返却リストへの所属を前提とする定理適用例を effectful application と純粋受け手に通る handler で追加。AST を変え、生成物は差し替えていない。
- [専用監査全文](../design/i141-c676/strict-audit.txt)。主要5宣言の依存公理は `propext`、`Classical.choice`、`Quot.sound` の部分集合、主定理は3つ。許容外公理・証明穴・`native_decide` なし。
- [証明コミット](https://github.com/momota1029/yulang/commit/18e312cf04f1ab38565ab0c7dcaf62ac9258ab03) の Git blob から凍結モジュール・新証明モジュール・監査を別領域に復元し、対象2モジュールを厳格に再コンパイル。その専用監査は exit 0、出力は元と一致。既存の統合依存 artefact は同じ検証済み入力のものを使用。C675 の凍結証明対象と旧 audit の blob は不変。新規 Lean 2本、集約3本への追記、監査1本、心拍・周報の計8パスだけを作業枝へ反映。全 package、全体 Audit、Rust 実装は未検証。

## 範囲と次の指示

Yulang2 実機は再実行していない。既存仕様・宣言的規則・C675 の範囲を変更していない。任意の入力が必ず処理可能な標準形になること、解の完全性、主型性、名前解決・糖衣展開との一致、停止性は別。I-140 の名前解決を再開しておらず、質問ノート・新しい solver 方針は追加していない。I-141 §7 に従い、この健全性報告をもって次の inbox の指示を待つ。
