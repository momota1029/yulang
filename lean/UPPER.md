# 型の上界と一般化できない表示の制約

§6.3 の `my p = id render` を例に取る。`render` が `x : list _` を受け取り、
`x.debug` と `(if true: x[0] else: 1).debug` を使うとする。
`1` から後者に `int` が流れても、前者の要素型は決まらない。
この時点で両方の辞書を選んではならない。後続の `p [2]` を含めて判断する。

以下で `V` は型を記録する場所の数、`E` は値の供給側から使用側への辺の数を表す。
上界は逆向き、下限は順向きに伝わる。

## 1　何を解くか

[UpperJudgment.original](Yulang/UpperJudgment.lean) は各使用箇所の要求を独立に扱う。
その箇所に到達するすべての供給元の値型の和が、要求を満たすかを問う。
一方、実装は同じ場所に届く上界をまとめてから伝播する。

- `ground_iff` はスカラーの衝突判定が元の問いと一致することを示す。
- `structural_iff` と `assignments_iff` は任意の構造型にも同じ結論が成立する
  必要十分条件を与える。各場所に要求がないか、その場所へ届く要求の中に
  他のすべての要求以下のものがあることが条件となる。
  構造型の共通部分をスカラーのマスク一つで常に表せるわけではない。
- [WeakDisplays](Yulang/WeakDisplays.lean) の `ready_iff` と `accepted_iff` は、
  表示に必要な各位置で、既存の上界があればそれを使い、なければ**その位置へ流れ込む**
  下限から候補が得られるかを調べる。全要求に同じ初期グラフを使う。
  `publication` は成功したときの全位置の上界を、`consistent_iff` は供給元と
  の整合性を決める。`order` は同じ要求の列挙順や重複に依存しない。

## 2　一度に伝える

| 証明 | 操作と上界 |
|---|---|
| [WeakLower](Yulang/WeakLower.lean) | 元の下限を10ビットで同時に伝える。使用側へのスタックからの取り出しは `V + 10E` 回以下 |
| [UpperCost.linear](Yulang/UpperCost.lean) | 初期の高さが `k` 以下なら取り出しは `(k+1)V` 回以下、隣接辺の読み取りは `(k+1)E` 回以下 |
| [RustUpper](Yulang/RustUpper.lean) | 可変配列に相当する一回の更新と、最後に得る配列の一致を示す |
| [WeakExecution](Yulang/WeakExecution.lean) | `execute_iff` で基準の成功・診断と一致し、`bounded` で下限の上記の回数と、上界の `12V` 回・`12E` 回を保証する。`independent` は異なる列挙順でも結果が一致することを示す |

表示の制約を一つ処理するたびに上界を書き戻すと、先に解いた合流先の型が上流の根拠に
化けてしまう。全要求が通った場合に限り、次の上界を一度だけ伝える。
必要な位置の収集、要求の列の読み取り、前段の制約生成は、表の操作回数に含まない。

## 3　何を実機で確かめるか

[RunRustUpper](RunRustUpper.lean) と [RunRustWeak](RunRustWeak.lean) が
[上界の伝播](../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/upper.rs) と
[表示の判定](../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/weak_displays.rs)
を出力する。[check-upper.sh](check-upper.sh) で生成結果との一致を調べ、次の照合を行う。

1. [UpperReplay](Yulang/UpperReplay.lean) が実際の上界の変化と取り出し順を検査する。
   [UpperHistory](Yulang/UpperHistory.lean) で複数回の伝播をまたいで各上界の由来をたどる。
2. [UpperPublication](Yulang/UpperPublication.lean) が公開した型の負の位置と
   不変のリスト要素の上界を検査する。公開名が同じでも読む位置は個別に決まる。
3. [WeakReplay.verified](Yulang/WeakReplay.lean) がモジュール末の元の制約、
   下限の表、処理回数、上界の更新順、診断と公開しない位置も含む最終結果を結ぶ。

実測から元のグラフや表示すべき位置を取り出すコード、すべての型からその制約を
過不足なく生成する処理、任意の role 辞書の存在と選択は、この証明の前提の外にある。
[型を選ぶ側の証明](DISPATCH.md) と [核の契約](ASSURANCE.md) も参照。
