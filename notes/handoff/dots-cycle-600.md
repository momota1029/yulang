# C600 | 案2 S3：元の宣言だけから型付き宣言表を確定

## 固定命題と意味

`unchanged_scoped_s3_original_declaration_lowering_holds :
ScopedS3OriginalDeclarationLowering600`。任意の元 UTF-8 バイト列と
その正準 A2 ファイルについて、元の構文・名前束縛・位置を与える
`AuthoredFile` だけから、実行する入口が型付き宣言表を返し、
同じ表が独立な `ExactTable` を満たす。呼出しも、呼出しの S2 出力も、
選出候補・Packet・適合モデルも入力に不要。呼出しのない実例、
同じ head が競合する実例、期待出力が後で一致しない実例にも適用。

- 原文の impl 文を漏れなく元順序で列挙し、順序番号は「手前の実 impl 数」と一致。
  型付き head と role/enum はその本来の宣言を指す。付随する where 句・
  where 方程式・impl の関連方程式の位置は原文のトークン開始位置。
- `DeclarationChecked` の全条件を証明。単項 role・関連出力欄の署名、
  ID と producer、入力からの出力 binder 分離、scope、constructor arity、
  Paterson の減少と保守条件、任意 capture のあとの減少を含む。
  元の enum は引数ゼロ、builtin list は一引数、未知キーには role も
  default も捏造しない。表全体の宣言 ID の重複もない。
- `original_S3_checker_iff_entire_written_table`：
  原文入口の検査器が受理することは、その原文から出る完全な型付き表であることと
  同値。`typed_rows_supply_exactly_the_I116_input_declarations` は後段の
  候補非依存の宣言列と一致する。後段の Packet を作ったという意味ではない。
- 本物の S2・S3 が同じ元バイトから同時に得られる。
  where の case は、S2 の予約の owner と同じ where 句の CST 鎖、句 ID、
  RHS のトークン開始 ID と raw 開始（空白一文字手前）を結ぶ。
  impl RHS は元の type 宣言の直接子。局所 binder には自分の句・方程式が付き、
  S2 の予約番号との等置や、別の宣言と共有する大域変数化はしない。
  実二重 where では一つ目の局所 binder 24 と次の宣言 ID 24 が同じ数字でも、
  本来の owner 7・8 と producer 列は別。

## 検証と反映

- 公式 Lean 4.35.0、固定依存の 4,425 ソースを照合。
  4,371 の固定キャッシュ再利用、残り 54 を厳格再ビルド。
  対象を絞って `lean -j 1 --trust=0 -DwarningAsError=true`。
  追加の主要15モジュール、監査59宣言は標準公理またはその部分集合のみ。
  別出力ツリーで再ビルドし、公開した内容も読み戻した。
  S4 の試験は別に20宣言を厳格監査（公開Cからの再生16と、別再生の追加4）。本体の aggregate Lake・全 verify-lean は未実行。
- 固定 C599 の実 Rust 1.100.1 / `yu-syntax::parse_file` の CST 記録を再取得し、
  Lean 側の AST とは別の Python 比較器で型付き行を生成。
  41ファイル・21,762バイト、136型付き宣言、33 where、95 impl 方程式、
  28出力 binder の全欄が一致。原文番号、表の削除・並べ替え、名前・位置・
  RHS、binder の開始位置などの改変2,294件をすべて拒否。
  今回 Rust を再ビルドしたのではなく、固定された前回の実行出力との照合。
- 41×41＝1,681順序付き組は独立な全表比較と一致（173受理、1,508拒否）。
  元バイトが異なる128組では、同じ宣言表なので受理した。
  宣言表はファイル全体の同一性の証明ではない。
  Rust が読める正準外3本と不正 UTF-8 はこの入口で拒否。Rust 本体の診断を主張しない。
- 統合 pin `c86329001bf87fb3d9283efadb07f925c7b97124`、作業元
  `7b6e584e5c4c1d58ee7aee349864313864912543`。
  A `706fe3d484b073548da868444e9e00304404e231`（固定命題と原文の位置）、
  B `751602617f0d5f7f36927a5969b88c82af407c2a`（全条件・実際の定理・検査 iff）、
  C `6c7900c81451525a88df3cefd5cbdd3ffc9aca51`（catalogue の逆向き、実 CST と S4 対照）。
  差分の全 53 パスは作業枝のみ。既存の集約は import の末尾追記だけ。
  既存監査ファイル、仕様、計画、Rust 本体、統合枝、案1・案2の固定最終命題は変更なし。
- [設計](../design/dots-cycle-600-scoped-s3-source-declarations.md) ·
  [再現手順](verification/c600/README.md) ·
  [公開版再検証](verification/c600/stage-c-published-replay.txt) ·
  [全組比較](verification/c600/cross-oracle.json) ·
  [次の S4 の設計](../design/dots-cycle-600-next-s4-principal-item.md)。

## 次の S4 への具体的な試験

実 Keep と Label の再帰呼出しは、選出前には同じ元の普通の問題を持つ。
戻り値40・RHS41・item47、順序付き制約 `41→40, 40→47, 47→40` のまま、
片向きの制約に逆向きの辺を足さず §10.21 の solver に通した。
この二つの実入力では、計算した三ノードの正則グラフを実 nominal carrier に
詰め直すと元の制約を満たし、戻り値・item の最小の一ループ record と
観測の深さすべてで同値。上側の `any` は適合するだけで同じ解ではない。

一方、同じ実原文で受け手全体を他の全適合受け手以下にする適合モデルは存在しない。
外側の nominal list の引数は不変で、同値でない二つの item から作る受け手を
両方下回れないため。別々の適合モデルから受け手と item を一つずつ取っても、同じ適合モデルの組にできない。実 S2 の任意の対象再帰 alias でも、他の再帰宣言の有無にかかわらず、全適合モデルに対するこの正則 item の下界を示した。再帰宣言二つの元ソースでも、選んだ二つ目だけが item と結ばれ、両方の RHS 下界は残る。[追加の相関試験](verification/c600/s4-correlation-note.md)。次の固定 S4 では、**item の最小解**と
**外側も含めて相関を保つ principal scheme** を混同しない。
この試験は実二例の範囲であり、全構文の S4、選出、K2、後段の出力書込みや
release は証明していない。設計判断の質問は追加なし。使用量の残枠は不明。

開始 2026-12-03T04:32:32.709053Z、封緘 50.75 分。
