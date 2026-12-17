# 辞書を選ぶ型と実際の値

例えば片方の枝が `int`、もう片方が `float` を返すと、結果の型は `float` になる。
`int` の枝を通ったときにも、次の呼び出しが使う辞書は `float` のものになる。
辞書ごとに返り値や効果が違うので、この判断が外れると公開型の保証が崩れる。
一方、数値の表現を必要とする前に、値を一律に変換する必要はない。

## 1　解を列挙しないための仕様

1. [AssociatedBounds](Yulang/AssociatedBounds.lean) の `Fixed` は、許されるすべての子辞書の
   出力に対して同じ型になるという判断。`Capped` はすべての出力が指定の上界に収まるという判断。
   例えば `value=float` と公開されていても、子の実際の出力は `int` のことがある。
   `universal_iff` と `covariant_iff` はこの差を保ったまま、比較を端点に帰着する。
   同じ変数が複数箇所に出ても、代入のたびに値は一つに決まる。
2. [AssociatedRows](Yulang/AssociatedRows.lean) と [RowScan](Yulang/RowScan.lean) は行を扱う。
   整列した操作の列について、共通の許可・包含・一致をカーソルで検査できる。
   [PendingOutputs](Yulang/PendingOutputs.lean) の `stable` は、未解決の生成元に依存しない
   読み取りが次の解決後も同じであることを示す。依存先の変更範囲を `Wave` の条件で明示する。
3. [DispatchRepresentation](Yulang/DispatchRepresentation.lean) は、受け手の型を決める前に
   残す情報を述べる。`float` と `rat` のそれぞれに対して、選べる根拠と選択を妨げる根拠を集める。
   [DispatchProgram](Yulang/DispatchProgram.lean) は呼び出しを任意個つなげる。
   具体化位置を結ぶ辺、共有する変数、各本体の循環を含めて、一つの代入に対する意味を定める。

## 2　同値性と計算量

| 定理 | 検査が置き換える計算 |
|---|---|
| [OutputScan.fixed_iff と capped_iff](Yulang/OutputScan.lean) | 到達する生成元を一度集計。上界だけ必要な箇所で単一の辞書を要求しない |
| [PackedReach.linear と solve_iff](Yulang/PackedReach.lean) | 四つの事実をまとめてスタックで伝播。頂点数 `V`、辺数 `E` に対して pop は高々 `V + 4E` 回 |
| [PackedDispatch.group_iff](Yulang/PackedDispatch.lean) | 事前に計算した本体の情報と各呼び出しの情報を合流。四つの独立な探索と各ビットが一致 |
| [DispatchMachine.total、sound、exact_iff](Yulang/DispatchMachine.lean) | 有効な配線と添字の範囲で呼び出し列を処理。終了性と結果の両方向。中間の答えが正しいという仮定は不要 |
| [NumericExecution.execution](Yulang/NumericExecution.lean) | 辞書の選択から必要な表現への変換まで。実行時の値は型に適合するものを任意に取る |

`float` への変換は [Binary64Cast](Yulang/Binary64Cast.lean) の丸めを基準にする。
[Binary64Plan](Yulang/Binary64Plan.lean) は有理数の除算を高々一回にする。
[Binary64Integer](Yulang/Binary64Integer.lean) は整数の上位の桁と捨てた部分の非零性だけを使う。
ちょうど中間の丸め、非正規化数、符号、無限大を含むビット列が一致する。
桁の読み取りや多倍長の演算そのものを定数時間とは仮定しない。

## 3　受け手を決める根拠

[GroundedDispatch](Yulang/GroundedDispatch.lean) が元の候補と届いた選択結果を扱い、
[DispatchRegisters](Yulang/DispatchRegisters.lean) が選んだ位置と実際の引数を結ぶ。
[PendingTuple](Yulang/PendingTuple.lean) はまだ要素数が決まっていない積での射影を扱う。
`Local.close_iff` は局所の部分適用を閉じるとき、`Allocation.plan_iff` は
必要な要素だけに新しい位置を割り当てるときの条件を与える。
[InitializerInputs](Yulang/InitializerInputs.lean) が、束縛の右辺も型の入口に含める。
例えば `my w = pick` の `pick` が未注釈の引数と `1` を合流させて辞書を使う場合、
整数が既に供給されていても、後から `w` を通して浮動小数が届き得る。
`BoundaryShape.root_exact` は記録に含まれる位置と経路が一致することを、
`no_early_dictionary` は照合に通った選択でこのような負の入力を待つことを示す。
[表示の制約](UPPER.md) では、一般化できない束縛について合流前の根拠を保存する。

## 4　共有した位置に後から入力が届くとき

タプルを分解しても、射影を繰り返しても、弱い束縛の同じ位置は同じ辞書を使う。
[PendingTuple.Shared](Yulang/PendingTuple.lean) は、どの使用がその位置を参照するかと、
異なる位置を誤ってまとめない条件を示す。共有した要求は未解決のまま次の成分に渡せる。

[WeakKeys](Yulang/WeakKeys.lean) は、具体的な使用が届いた後で単純な値の辞書を
決定できるかを調べる。負の位置に残る変数のそれぞれについて、その変数から到達できる
入力位置と、その位置への供給を調べる。隣のリテラルをそのまま元の入力の根拠には使わない。
`pin_iff` と `decision` は判定と経路による規則の対応、`least` と `stable` は
選んだ上限の最小性とその制約を守る追加入力に対する安定性を与える。
`Late.both` で、辞書が決まった後に判明した効果についても改めて許可を検査する。
前段が集める入力位置や保留の原因が全てそろっていることは別途確かめる必要がある。

## 5　Rust 側との境界

| 実行する検査 | 出力と観測 |
|---|---|
| [check-outputs.sh](check-outputs.sh) | [上界の判断表](../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/prerequisites/outputs.rs) と [実際の出力候補](Yulang/OutputReplay.lean) |
| [check-stored.sh](check-stored.sh) | [束縛と射影](Yulang/StoredReplay.lean)。関数を取り出すたびに独立に開く位置と、共有する前提を検査 |
| [check-dispatch.sh](check-dispatch.sh) | [伝播](../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/representations/packed.rs) と [引数](../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/representations/arguments.rs) の生成結果、[呼び出し列の再検査](Yulang/ChainReplay.lean) |
| [check-binary64.sh](check-binary64.sh) | [丸め](../crates/yu-core/src/interval/rational/round.rs) の生成結果と、Rust が実際に渡した分子・分母・結果ビット |

証明は、公開した上界と依存グラフ、配線が表す問題に対するもの。
全プログラムからこれらを取り出す処理、辞書を実行する実際の VM、機械整数の容量やメモリ確保までの保証は残る。
[実測値](../notes/verification/2026-12-18-outputs/README.md) は伝播、丸め、コンパイラ全体を別々に記録している。

## 6　既定値と共有した引数

`my own {u=(1,2)}=u.0.f` と `my w=id own` を考える。
`w {}` と `w {u:(2.0,1),}` では同じ `w` の入力を使う。
既定値だけで `int` の辞書を決めると、後者の呼び出しで必要な辞書の効果が前者で消える。

1. [DefaultTuple](Yulang/DefaultTuple.lean) は `u.0` に対する要求を、既定値の辺を加える前の
   グラフでたどる。明示した引数と既定値の両方に同じ直積の形を要求し、各成分の上界を保つ。
2. [WeakFields](Yulang/WeakFields.lean) は保存した関数型の負の位置を所有者とスロットで引き、
   使用時に判明した直積の成分にまで広げる。`pinned` と `applied` は、共有した入力のうち
   実際に下限の根拠がある位置に限って選択した制約がかかることを示す。
3. [WeakTail](Yulang/WeakTail.lean) はファイル末尾の連続した式にも同じ選択を渡す。
   辞書環境を固定し、各式の検査が独立なら、先に検査を済ませても先の式の実行と
   最初の失敗の順番は変わらない。任意のフロントエンドの純粋性は結論に含めない。

[回帰](../crates/yu-core/tests/script_rows/products/positions.rs) と
[照合](check-outputs.sh) で確かめる。元の束縛から所有者とスロットを取り出す処理、
[符号付きの探索](UPPER.md) で得た入力位置をこの検査へ渡す配線は、独立の前提として残る。
