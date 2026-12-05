# I-134 C652 — 読み込んだ通常引数の戻り行 (固定前)

C650 の独立監査が統合枝 1258475e に存在し、I-134 は有効。
このサイクルは小部品を検証する。候補・辞書・配線までを含む I-134 本命題を
固定したことにはしない。既存凍結ファイルは変更しない。

## 先に切り分けるもの

- 実際の入力はファイル名・UTF-8 bytes・末尾 call の ordinal。
  C648 の原本 loader を再利用して exact LF block windows を得る。
  行の実引数は record constructor の束縛で、field の単相関数の本体は
  引数なしの宣言済み operation call か純粋な true。注釈を effect の出所にしない。
- relay の宣言時の `'e` と child impl の fresh `'e` は別の binder。
  行 kind と正極性は field の関数戻り行の一回だけの使用から得る。
  名目型が同じことと row 値が同じことは別。実 argument の anchor と
  物理 argument slot の等式、物理 head slot と head binder anchor の等式、
  argument slot から head slot への包含を区別する。
- source 側は候補・checker とは独立に、同じ nominal の source 読みと
  宣言済み operation/純粋 body から行を読む。解関係は各 anchor の値と
  元包含を条件にし、実行側の edge list の計算を条件にしない。
- C572 の正の row は fixture が渡す state/endpoints で動く。今回はそこへ
  実 UTF-8 から運ぶ。先に局所的な exact source/solver relation を閉じる。
  C640 の値位置・C650/C651 の静的診断・C649 の選出/辞書と結合するまでは
  本命題ではない。row に解があるかを source fragment の判定に使わない。

## Guard の設計

|欄|独立な source で見るもの|
|---|---|
|entry path / LF blocks / direct mod / ordinal|C648 loader, terminal written call|
|宣言名・row kind・正極性|単相の非再帰 struct の宣言 binder と同名一回の戻り行|
|callee と実 effect|指定の callback binding, exact act family/operation declaration, 実 call の body。純粋 true なら空|
|実 argument|同じ nominal の field construction と terminal call に出る実束縛|
|candidate head の row|loaded child の同じ nominal と宣言 binder、可視性は top-level own modifier|
|静的側|private child も読む。candidate 側のみ my を外す。C650/C651 の行対応の静的拡張自体は別|
|二つの物理 slot|arg/head token の別 origin、row kind の独立名前空間|
|等式と包含|actual/binder の各 origin equality は双方向、covariant position の比較は lower→upper の片方向|
|K2 / 優先順位 / 全候補 / 辞書 / release / wire|既存の C649–651 を土台に保持。今回の局所定理からは出さない|

§4.4/4.6/4.7b、§5.1/5.5、§6.2/6.4/6.5、§10.21/10.24/10.26。
handler、一般 effect 探索、rank 2、signed/native、新しい保護や解除は対象外。

## この試作で実際に成立したこと

- `Lex652` / `Written652` は、ASCII の名と型構文を切り分ける。
  通常 call、act と直接 operation の本文に各 round-trip 補題がある。
  `Read652` は C648 の同 band / direct-mod / LF 原本読みを保持し、
  callback・宣言の binder と field の row・constructor・call 実引数・
  effect family と operation 宣言をそれぞれ原本の別の半開窓で照合する。
  `operation_source_exact` は読み込んだ対象 family が一意で operation 名が
  合うことを回復する。純粋 body に effect を取り付けない。子の候補を
  当てたかどうかは読取条件にしない。
- 実例の `entry.yu` の末尾は ordinal 20、[1055,1104)。field 行は
  [872,874) の `'e`、本文は [933,945) の `flip::coin()`、引数は
  [1097,1103) の `packet`。子 `rowgood.yu` の head binder は
  [32,39) の `'effect`。この literal の窓とモジュール束の読取は Runtime で検証する。
  Lean カーネルでは一般の窓検査の健全性と、実データを明示した行モデルを別に検証する。純粋版は同じ
  head に余分な effect を要求しないが、head 全解を空行へ固定しない。
- `declared_shape_mode` は、非再帰な `() → ['e] bool` の resolved field
  形から既存の宣言 variance compiler が row/covariant を返すことを示す。
  一要素の局所表の key は 0。実際の宣言 identity は元ファイル・窓。
- `source_computed_scheme_exact`: 任意の読み取った局所パラメータと
  任意の集合行割当てについて、別々に書いた lower requirement・同一元の
  等式二つ・片方向包含の全解と、実 `RowFlowSchemes.solve` の instance
  （種を実本文に固定）が等号で一致。全解を保持する補題で、単一の
  fitting witness によるモデル選好ではない。reverse または equality へ
  変えると、実 `flip` と head `flip, other` を持つ有限の解を失う。
- `checked_receipt_origin_and_all_models` は、任意に受理した行 receipt から元の直接読込・実引数窓・子 head 窓・kind・極性・別端点と当該行問題の全解を回復する。選出を入力にも結論にも入れない。
- `roster_model_exact`: 複数の読み込んだ head 間で実引数の行を共有し、
  binder は元の file site ごとに別のキー。私的な head も出典付きで読める。
  任意の実 lower を含む actual row は、対象 head 全部に同時に延長可能。
  これは行の可解性だけで候補を選ばない理由であって、役割候補が全て
  適用可能だという主張ではない。
- `no_new_strict_value_return`: この新しい行フローが型で分離された値グラフ
  に追加された場合、値頂点に関する strict return は増減しない。
  `joint_rows_keep_every_value_model` は任意の既存の独立 value 対応に
  対する積の全解補題。実 C640 グラフがこの値グラフであることと、実 K2
  実行器がその strict return を判定することは、この補題の結論ではない。

## 合成試作と残り

`Shadow652` は通常第2位置の nominal *shape* を衝突しない一時 atom に
換え、他の保持対象を維持して旧 C651 を再生する対照だけを提供する。
`Origins652` は copied block・改変 head の共通 prefix/本体 suffix・
実 call の保持部分を区別して、元窓へ読み戻す。実 entry の selected /
no-match / ambiguity / K2 と非公開子の静的 fault の対照があるが、
旧報告内部の synthetic atom を元 row/wire として返す本入口ではない。
原本 C651 を直接使っても新 row の bytes は受理されない。
C645 の二制限、C650/C651 で延期された child role と bare child impl、
明示 use / 同 band / direct-mod、唯一の producer head/window、
一件の release/projection を緩めたという主張もしていない。

固定候補の前に閉じるもの（順番）:

1. **`OriginalRelaySliceWritten`**（仮名）を元ブロックの scoped syntax
   と binding uniqueness だけで書く。型・構築・callback・binding と実
   call の対応、当該 nominal family を参照する全候補・非候補・静的宣言の
   無脱落を、原本の reader とは別に述べる。残っている read guard
   （一時 atom 衝突、元の遮蔽と binder の種類、保留条件）をこの関係に
   整理し、結果で scope を切らない。今回の projection の guard を
   理由なしに新仕様領域の拒否へ格上げしない。
2. **`RelayShadowSeatExact`**（仮名）: 原本の independent role/upper result
   と、旧 C649/650/651 を再利用する shape adapter の一対一対応。
   ここで名目 shape と行の違い、関連出力で候補を絞らないこと、K2 の
   値辺だけの回収、元の全可視候補と static fault の組を処理する。
   malformed binder・異名 nominal・ordinary/non-rowとの混在も scope を明示。
3. **`RelayOriginalTypedWire`**（仮名）: exact 複合 wire で value 側の actual —
   demand — anchor と row 側の source / actual / head / binder を分離。
   新第2位置の synthetic id/span を原本として採用しない。
   C640 の補正済み価値側への実適用、C572 の元深読みに必要な declared
   row capture、元 binder における全解対応を、パケットの所与にしない。

旧版照合: 統合枝 `notes/audit/x-oracle.md` の X23 に、直接 operation の
family 行を補う旧実機の出力がある。X25 は明示注釈付き高階呼出しの別の
不一致で、本試作はその注釈や handler capture を使用しない。
`y2-claims-effects-types.md`・`x21-field-quantification-boundary.md` の
旧結果を参照。今回の全リレー例への Yulang2 実機対応は未確認。

## 追加: 書かれた行宣言と構築の round-trip

`Surface652` の `declaration_written`・`callback_written`・
`construction_written` は、ASCII 名と記載の狭い字句文法の任意の
元宣言・純粋/operation 本文・構築が読取で同じ名前と内容に戻ることを示す。
`" { "` の前の宣言 binder には空白が一つあるため、先頭空白だけを delimiter
とせず、実際の brace を含む区切りを使う。独立な元関係の順方向に進むための
小部品で、全文字列の構文解析の完全性でも、選出・配線の固定命題でもない。
`Audit/I134C652Surface.lean` はこの3補題と原本の4断片への型付き適用を監査する。
