# Yulang C672：原本の診断順と、行パラメータの物理スロット

開始 2026-12-06T11:33:59.213Z、周報 2026-12-06T12:27:13.503Z（53.24 分）。統合 `5000431825d0f1bb0aac32d4f765054f8a57eaa2`、standing `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、inbox `e71ce35adfc49da94e4ee878afe78d43a328586c` を読み直した。前周 `231a026a4ba78ea969edc2391d2ec9203147ac87` の完了を確認。使用量の枠は不明。公開先は `work/dots-main` のみ。旧バイト入力の I-137/I-134 の最終命題は固定していない。周末の変更は以下。

## 周末の I-138：AST に切り替え、狭い全解対応を固定

終盤に統合 `5c20b5c6b63c25d73d628cbeb1a9f3c309bdf29f` を読み直し、新 inbox `943d94419e520b977011c30efdac530ac3cf505c`、standing `7db3199e610a4cd97eea1a5ab55d7bbdb0387383` を確認。指示どおり型定理の入力を AST に変更し、I-137 の旧バイト入力側は限定モデルのまま終了した。

固定名 `ScopedAstRelayAllRowsI138C672`。非再帰・単相の一つの戻り行 field と既知受け手の一件の署名について、任意の元の字句 binder への `Common.Row` 割当てが独立な判断を満たす iff、返した `CommonRowHeadSolver` スキームの具体化がその全位置で割当てと等しい。型の形・可視宣言照合・直接 operation からの必須 effect を AST から読み、実戻り行から期待行への包含を生成する。候補、勝者、K2、辞書、solver の解、生成済み制約は入力なし。行の集合に有限性を仮定しない。生成と独立判断の対応、正例への固定定理の適用、真部分包含、純粋期待・未宣言 operation の負対照、純粋本体と非空未拘束行、無関係な宣言追加を確認。固定周の両方向を厳格 Lean で検証し、公開原本からの別出力は公理ログまで一致。追加13宣言（AST 上の対照の証明を含む）。完全な型推論や AST 変換の主張ではなく、この一件の範囲に限る。 [固定した命題・証明](https://github.com/momota1029/yulang/blob/3154f6ee55dd7b19733d73aa448cf1226579e815/lean/Yulang/I138AstRelayAllRows672.lean) · [公理監査](https://github.com/momota1029/yulang/blob/3154f6ee55dd7b19733d73aa448cf1226579e815/notes/design/i138-c672/replay.txt)

### I-137 の終了時点の Rust 実測

統合に追加された [実測原本](https://github.com/momota1029/yulang/tree/5c20b5c6b63c25d73d628cbeb1a9f3c309bdf29f/notes/verification/2026-12-06-i137-parser-observation) を照合。測定対象はこの周の開始時の正確な Rust pin。ビルド・元比較器実行・補助 CST 観測の三つの最終終了値は全て0で、補助の回復射影は19件すべて成功。元の正常行は root 21 の同一束縛から三窓を持ち、余分空白も同じ形。予約語引数では root 21 に Missing 1192、1196。一行二束縛では旧存在検査が true でも同一 owner 三兄弟はなく、引用内の `).` は実ドットではなかった。この精密 Rust 実測は別環境の記録を確認したもので、Dot 環境では再実行していない。I-137 の最終同値としては固定せず、追加の parser/lexer 作業は I-138 に従い終了。

## 受け取り前に検証した I-137 の限定モデル：順序と元バイト窓を含む診断

`ordered_static_source_iff_complete_archived_scanner_output`：任意の元ファイル束・出現・診断列について、固定旧静的スキャナがその列を返すことと、同じ束から独立に書ける順序付き関係が成り立つことは同値。読み込んだ impl の原本順に、成立する欠落を先に、余分な method を書かれた順に並べる。同じ束・出現の結果は一意で、各診断は原本の名前窓を保持する。旧命題の所属だけでは列の順序・重複は決まらないが、旧命題を反証したのではない。原本で欠落→余分、さらに別名の余分を二つ書いた対照と、逆順・重複の拒否を再現した。 [検証ログ](https://github.com/momota1029/yulang/blob/ffb310996817eb5d49159256caf33d02b50d1ee6/notes/design/i137-c672/ordered-faults-replay.txt)

`guarded_packet_iff_exact_order_and_native_condition` と `ordered_source_domain_and_accepted_original_output_are_equivalent`：固定の構文ガードが、元の非空の厳密な順序付き診断について独立な出現条件を反映するなら、受理された任意の診断はその元の列と同じ出現を持ち、その逆も成り立つ。正常側は実旧実装の結果・配線・出典を保つ。違う列は、ガードによらず拒否。空の診断提出は空の静的走査成功と別で、読み込み失敗も空診断に変換しない。照合不能は未確定。限定モデル中の一般的な出現条件の一致は仮定として残し、I-138 で終了した。 [条件付き照合](https://github.com/momota1029/yulang/blob/f3e48b39fee4229a10c4eaffd5e4af420e7aa561/notes/design/i137-c672/ordered-native-replay.txt) · [原本と正常経路](https://github.com/momota1029/yulang/blob/931db840c2971ad8659ab874a190a417b1784291/notes/design/i137-c672/ordered-domain-replay.txt)

一つの元クエリに対する複数提出は、同じ真正診断を含む場合に一度、含まなければ零回の取得で足りる。別のクエリは元の位置・バイト列・選択環境の同一性を落として併合しない。同じ生きた構文木内なら、完全な回復射影を各所有元の窓に照らし直す設計を検証した。外部から持ち込んだ数値ラベルや所有キーだけを、位置や完全性の証拠にしない。 [同一クエリ](https://github.com/momota1029/yulang/blob/ca2e482be631b645237642ddca342ae5c761bfa5/notes/design/i137-c672/batch-replay.txt) · [異なるクエリ](https://github.com/momota1029/yulang/blob/9465c7f04cde0c92134fb4b44076c955cb0d948c/notes/design/i137-c672/partition-replay.txt) · [回復射影](https://github.com/momota1029/yulang/blob/be2e36a63ab13684715bb1b5bd790e3535d66d6c/notes/design/i137-c672/shared-recovery-replay.txt)

## Rust の過去証拠と、まだない証拠

旧独立監査コミット `2920d13e` と今回の統合先端の間では inbox のみ変更。両版の Cargo・両クレート・tools のツリー、および8個の元入力、監査プローブ、周報の blob ID を別々に照合した。過去の実Rustによる粗い8例（原本、UTF-8前置、選出不能、余分空白が正、呼び出しなし・行コメント・開いたブロックコメント・不正引数が負）は、今回の統合パーサーと同じソースで行われた記録として使える。ただし旧プローブは末行内の二種類の子の存在を別々に調べるため、同一の直接 owner・receiver/field/MlArgument の厳密範囲・完全な回復照合を証明しない。 [固定リビジョンの照合](https://github.com/momota1029/yulang/blob/60013ac134c93fad93c7f2055c5286ab7ab673aa/notes/design/i137-c672/rust-history.md)

この環境でも完全な root 一覧と回復一覧を採る補助記録器、原本・範囲・個数の検査まで用意した。Python の8対照は人工ログのみ。この環境のプリフライトは Cargo 不在で終了77。上記の別環境の成功とは区別する。既存 [Core CI](https://github.com/momota1029/yulang/actions/runs/47583327097) の失敗と成果物なしも再確認。先行の実機比較依頼は重複させていない。 [記録器の範囲](https://github.com/momota1029/yulang/blob/b3bfdac855121695949072c3ec3f2579c63c8096/notes/design/i137-c672/native-snapshot-scope.md)

## I-134：原本の読み取り準備のみ

単純な `relay` 構築で、実ファイルの `mod`、元の関数と本文、読込済みの operation の `our/pub`、nominal と field をつないだ。原本から空の行と、効果族の名前だけでなく正確な operation を持つ非空行を区別し、失敗を空の行にしない。任意の行割当てについて、元の行から書かれた戻り行への包含と生成した一つの制約が同値。'e と同じ綴りでも異なる原本の宣言は別々の割当てを持ち、同じ宣言から来る構築は一つのスロットを共有する。これは対象の一つの共変戻り位置だけで、候補選出・役割の K2・値型側との全解対応・配線は未実施。 [構築](https://github.com/momota1029/yulang/blob/cbbfc56a8f9a69372383b1dac77e82c0186622f3/notes/design/i134-c672/relay-ingress-replay.txt) · [行の向き](https://github.com/momota1029/yulang/blob/fdb4bb04eba9af19972c659539bb5b48160d82f7/notes/design/i134-c672/relay-flow-replay.txt) · [物理位置](https://github.com/momota1029/yulang/blob/4ae79499917b4ac095915f39afe93832529fb69d/notes/design/i134-c672/scoped-binder-replay.txt)

前段の独立検算では、複数行コメントに入れた関数の綴りを実行モデルが拾う反例を再現。保守的な slash-star 除外はそのケースを拒否するが、三重引用符の文字列に同じ綴りを入れた原本はまだ誤って拾う。このため、前段の原本を実構文として扱わない。新しい最終命題は固定せず、次は原本の字句状態と実 owner の境界を接続する。 [コメントの対照](https://github.com/momota1029/yulang/blob/17a146cb7ddc3e8bf6fe6c4e74d220610d8caf11/notes/design/i134-c672/relay-opaque-boundary.md) · [複数行文字列の反例](https://github.com/momota1029/yulang/blob/94b690ee2af5f4aa48108b6556576bace73fc149/notes/design/i134-c672/quoted-opaque-scope.md)

## 厳格検証と次の一手

Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true` で局所の各モジュールを検証。独立読み戻し・別出力再実行と公理リストの照合で、新規 **125 宣言、139 Lean実行対照**。公理は `propext`、`Classical.choice`、`Quot.sound` の範囲。初期16組は、同一の原本ソースから作り直した一つの Effects オブジェクトを両方の検索文脈に選ばせても同じログ。固定版の既存依存を使った集中検査であり、現行全 Lake や `tools/verify-lean.sh` 全体は実行していない。Yulang2 実機の今回の照合はなし。新規の意味選択・質問ノートなし。 [最初の独立検証](https://github.com/momota1029/yulang/blob/1bbe699b25a2fe33cd163d1f34c971ec000058d6/notes/design/i137-c672/independent-focused-replay.txt) · [共通 Effects の再検証](https://github.com/momota1029/yulang/blob/0c10b73a8c69f342a53951d5255cdc5d5f581b2e/notes/design/i137-c672/unified-effects-replay.txt) · [診断追加分の検証](https://github.com/momota1029/yulang/blob/02d5d6329b7e7c44e3ae39706e0e53e566a9e4b2/notes/design/i137-c672/ordered-addendum-independent.txt) · [コメント範囲の検証](https://github.com/momota1029/yulang/blob/5dcdb7cbe2afaf5e0ea6f8f7a2799a0b0c90648f/notes/design/i137-c672/opaque-independent-audit.txt)

I-138 の今回の狭い固定命題の報告をもって次の inbox を待つ。上記の型定理と別に行った検証は125宣言・139実行対照で、I-138 は追加13宣言。この周の前周との差分は新規 151 ファイル、既存変更は心拍1件のみ。
