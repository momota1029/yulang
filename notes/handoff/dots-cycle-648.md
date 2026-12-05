# C648 / I-131: 直下ファイルの可視性を固定

開始 2026-12-05T07:33:20.921Z、終了記録 2026-12-05T08:23:20.922Z（50.00 分）。C647 は報告・完了心拍あり。復旧なし。最新 `integration/m1-final` は `f8889d4d639f1186955d826661baccc3f2338c5e`。[C646 / I-132 の監督側独立監査](https://github.com/momota1029/yulang/blob/f8889d4d639f1186955d826661baccc3f2338c5e/notes/design/supervisor-audit-2026-12-05-c646/README.md) の七項合格を確認した。これにより I-131 が発効。旧い固定命題、修理、反証は変更していない。

## 固定の第1周

[固定 `26fcadd7fe91`](https://github.com/momota1029/yulang/commit/26fcadd7fe91d34473558e80cafeb562cb26a7f9) の `ScopedKnownDirectVisibilityI131648`。命題 blob `2cf4216d67ec1390cdc06cd261fb48d4b47bfdd3`、[全 guard 表](../design/i131-c648/guard-inventory.md)、[固定47パス](../design/i131-c648/freeze-files.txt)。入力は元ファイル群の内容・パスと元呼び出しの出現だけ。読み込み集合、可視候補、勝者・K2・型本体の位置・solver モデルは渡さない。この断片は同 band の一つの entry と直接 `mod name;` で読む子、限定した明示 `use`、単一 release／投影と普通の二位置である。既存の I-128 producer 唯一 head と、C645 の上段ファイル範囲二点を保持する。

## 証明と実ファイル

- **逆方向は証明済み**。受理された任意の報告・配線から、実の読込、スコープ、独立な書面関係、辞書、元ファイルごとのバイト窓を回収する。凍結した物理 solver の義務は C646／C640 を再利用。可視な子の `our` と `pub`、不可視の子の `my` を、body 内の `our` と区別する。
- **順方向の一般証明は未完**。[追加補題 `2acd7e8d6a47`](https://github.com/momota1029/yulang/commit/2acd7e8d6a47ef8d02db58783aad78a9c1904f6a) で `KnownAnswerAlignment648` に絞った。任意の実投影ブロックの内部窓について元ファイルへの復元を証明し、同じ字面・行番号でも別ファイルは別出典とする。元の role 配列との一致が得られれば、二つの引数、実 binding の読み、選出行と producer 行、保持した明示/default の型・本体、実際に到達した where の窓を整合させる補題も証明した。
- 実ファイルの [37対照](../design/i131-c648/runtime.txt)。同じ集合内の二つの呼び出し側は書かれた読込だけが異なると選択が変わる。未読込、`my`、`our`、`pub`、同 role の重複、曖昧・順反転、K2 の有無・順反転・遮蔽、明示 use、上の段の優先／衝突、where 供給を含む。元の型・本体・辞書や同じ綴りの別ファイル差し替えを退けた。
- [実ファイル2組](../design/i131-c648/instances.txt) は、選出を含む C631/C635 の元の書面証拠と、K2 の direct-right 書面証拠の両方を用いた。対応する固定命題への適用項は Lean で型検査。6本の原本、投影元バイト・出現と各結論は実行して照合した。リテラルから読込全体を一括でカーネル展開する別試行は時間切れで、これを通過とはしない。
- [配置ストレス](../design/i131-c648/layout-stress.txt) は 288 ケース。入口を通った 192 ケースは全て元の意味を再生し、元ファイルの trace も構成して受理された。有限の確認であり、順方向の証明ではない。

## 検証・範囲

公式 Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。GitHub から固定47パスと後続証拠を再取得して照合し、別領域で対象モジュールを再構築。実例・ストレス・公理ログも読戻し再生。[厳格公理監査](../design/i131-c648/axioms.txt) は 10 モジュール886宣言で標準公理だけ。[where の2照会](../design/i131-c648/where-axioms.txt) も標準公理のみ。`sorry`、新規公理、`native_decide` なし。既存の C646/C645/C643/C642/C635/C640 の 25/20/15/15/43/12 件は変更せず再生。全体 Lake、全体 `verify-lean.sh`、Rust は実行していない。Yulang2 監査資料は確認済みだが今回の複数ファイル実機は未照合。使用量枠は不明。

次は [順方向の切り分け](../design/i131-c648/alignment-progress.md)。最初の残りは `KnownAnswerAlignment648` の元のブロック配列同定。role 段の座とメタデータの対応・本体窓、上段の field／companion／衝突窓も閉じる。全体定理、一般 import・別 band・未知の受け手・複数 release はまだ主張しない。現在の指定に従えば固定から第3周が期限。公開先は `work/dots-main` のみ。固定47パス、追加証拠20パスに加え、報告・心拍を公開。
