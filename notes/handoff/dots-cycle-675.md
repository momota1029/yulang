# C675 — I-141 名前解決済み小核の健全性を固定

開始 2026-12-07T01:29:15Z、終了 2026-12-07T01:39:26.139Z UTC（10.19 分）。統合 `03a3ae5322bf2b41606a483bc93175f76b8ad680`、inbox `6e1e04e37656dd0b27872de410ceb11908f1bd31`、常設 `0f40b5deed9f1b398384c57bfd667ec4ca21bdbb`。前周は完了心拍と周報を確認。C674 の独立監査は旧固定に対する両方向を確認し、I-140 適合は Partial。I-141 に従い、監査済みの断片のみ保存し、field 可視性・再公開や衝突などの名前解決作業は再開していない。使用量枠は不明。

## 何を固定したか

固定 [`8a359670a543`](https://github.com/momota1029/yulang/commit/8a359670a543066cfdd527d3f86e7e1ba8a49584) の `Yulang.I141.C675.ResolvedRecursiveCoreSoundnessI141C675`。**命題の型・入力・実行入口の固定。健全性の証明はこの周では実施していない。**

任意の scope 数と名前解決済みの再帰 AST・閉型構文の外部環境・操作署名表について、実際の推論器が返した任意の代替 scheme と、その任意の値・行パラメータを取る。その具体化で返る値型と effect 行は、元の AST と環境に対して独立な宣言的型付けで導ける、と固定した。行は `Common.Row` で有限台の仮定なし。型に依存する選出、生成済み制約、solver の解、成功証拠を入力には置かない。成立を確認したのは `Prop` の整形式性と下の実行対照であり、健全性を証明したという意味ではない。

AST は変数・リテラル・λ・computation application・非再帰 let・分岐・pair/射影・空 record/構築/field・variant・operation・保護/解除・一つの完全 arm を持つ shallow handler。既存 `Core.Expr` の対応と `CommonEffectRecursiveSource.Typing` の独立な規則を照合した。推論側は有限生成 → 空の局所型量化の除去と既存前処理 → clause → 普通行の先行検査（`RowFlowSchemes`/`CommonRowHeadSolver`） → **既存の実 signed 値・行 solver**。未処理 formula は捨てず `deferred` に残し、返った型とはみなさない。既存の値制限を用い、不変区間・新しい一般化や残余標準形は決めていない。[規則対応・次の補題](https://github.com/momota1029/yulang/blob/8a359670a543066cfdd527d3f86e7e1ba8a49584/notes/design/i141-c675/README.md)

## 実行対照と検証

- 同じ AST エントリで、恒等関数、effect 付きの適用、handler、pair/field、二型で使う let を受理。純粋な受け手は未処理の effect を拒否。handler を外す改変、arm で再送出する改変、関数を整数にする改変、誤った payload は拒否。保護したままでは handler を通しても純粋にならず、同じ境界で解除すると受理した。生成制約の差し替えなし。
- Lean 4.35.0、`lake build --wfail +Yulang.I141ResolvedCore675:olean` exit 0、213 jobs。統合 Lean tree `2f04d99a36301dc5135cb54c0d37ccefd314a414` の対象211ファイルと設定を原本 blob で照合。専用 audit を `-j 1 --trust=0 -DwarningAsError=true` で通し、16件の実行・固定対照と4件の公理出力を確認。公理は許容三つの部分集合。[監査](https://github.com/momota1029/yulang/blob/8a359670a543066cfdd527d3f86e7e1ba8a49584/notes/design/i141-c675/strict-audit.txt)。
- 固定コミットから Lean 2本を Git blob として読み戻し、別作業領域で再コンパイル・監査し、出力は元と一致（211本の統合依存は今回同じ版で作った成果を使用）。全 package、全体 Audit、Rust/elaborator 一致は未確認。C672–C674 の固定ファイルに編集なし。新 Lean 2本、監査ログ・設計と既存集約の追記、心拍と周報だけを `work/dots-main` に公開。原稿・spec・統合枝には書いていない。

## 次の周

(1) 空局所量化の意味保存、(2) 正規化・実 solver の返却 scheme から clause のモデルを復元、(3) 独立 Typing へ接続して、固定した健全性を証明する。完全性・主型性は未固定。solver 方針の新しい選択が必要な点が確定したときは、例と推奨を書いて回答を待つ。
