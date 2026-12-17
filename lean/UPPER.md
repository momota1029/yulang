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
上の表は表示すべき位置を決めた後の回数である。位置を決める探索も合わせると次の上界を得る。

## 3　判定に必要な位置を求める

[Exposure.Edge](Yulang/Exposure.lean) は、関数の入力で向きを反転し、積の負の位置では
外に見える項目だけをたどる。正の葉では、代表点からさかのぼった各点に付く積の制約を
もう一度正の向きで開く。この定義で個々の葉から同じ部分を何度もたどることがある。
`interface_iff` は [公開される位置の判断](Yulang/BoundaryShape.lean) との同値を示す。

計算用には正・負に加えて、制約をさかのぼるだけの状態を一つ持つ。
この状態では途中で見つけた関数の引数を公開しない。状態ごとに `Display` と `Debug`
に一つずつビットを与える。両方を要求する根や、複数の経路から見える型も一つの表で扱える。

1. [prepare_eq](Yulang/ExposureSeed.lean) は、実際に混在して届く要求から始めて、
   役割ごとに分けた定義と同じ初期スタックが得られることを示す。
2. [move_eq](Yulang/ExposureMoves.lean) と [selected_iff](Yulang/ExposureDisplays.lean)
   は隣接辺の読み方と最後に選ぶ位置をそれぞれ保証する。
3. [equivalent と accepted](Yulang/ExposureExecution.lean) で、表示位置から
   最終判定までの三段階が基準の判断と双方向に一致する。解けない位置も判断に含む。

[linear](Yulang/ExposureCost.lean) は探索二つと上界伝播のスタックから取り出す回数に、
上界で読む辺の数を加えた量を `16V + 2D + 22E` 以下とする。`V` は頂点数、`E` は
前の点を指す辺の数。`D` は `E` に積の制約の本数と形ごとの値を足す。
葉は1、矢印は4、単一の子は2、積は全項目数と負の位置で見える項目数の和である。
重複した辺も数える。推移閉包の大きさを使わず、元のグラフを一度見れば上界が分かる。
この式には入力の列の読み取り、連想表からの取り出し時間、前段の制約生成は含めない。

## 4　何を実機で確かめるか

[RunRustExposure](RunRustExposure.lean)、[RunRustUpper](RunRustUpper.lean)、
[RunRustWeak](RunRustWeak.lean) が
[位置の探索](../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/exposure.rs)、
[上界の伝播](../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/upper.rs) と
[表示の判定](../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/weak_displays.rs)
を出力する。[check-upper.sh](check-upper.sh) で生成結果との一致を調べ、次の照合を行う。

1. [UpperReplay](Yulang/UpperReplay.lean) が実際の上界の変化と取り出し順を検査する。
   [UpperHistory](Yulang/UpperHistory.lean) で複数回の伝播をまたいで各上界の由来をたどる。
2. [UpperPublication](Yulang/UpperPublication.lean) が公開した型の負の位置と
   不変のリスト要素の上界を検査する。公開名が同じでも読む位置は個別に決まる。
3. [WeakReplay.verified](Yulang/WeakReplay.lean) がモジュール末の元の制約、
   下限の表、処理回数、上界の更新順、診断と公開しない位置も含む最終結果を結ぶ。
4. [Exposure.Replay](Yulang/ExposureReplay.lean) は混在した根と元の辺を入力に取り、
   表示されない経由点の印を含む探索結果が、そのまま下限・上界の入力になることを検査する。
   `decision` はその結果が未解決の位置を残したかどうかを基準の判断に結び付ける。

実測から元のグラフと要求を取り出すコード、すべての型からその制約を
過不足なく生成する処理、任意の role 辞書の存在と選択は、この証明の前提の外にある。
[型を選ぶ側の証明](DISPATCH.md) と [核の契約](ASSURANCE.md) も参照。

## 5　入力位置の集合を求める

関数 `f` の型から、別の呼び出しで初めて決まるかもしれない入力位置を拾う場合を考える。
矢印の左側へ入るたびに正負を反転する。同じ点に正の向きで来たことは、
その点の負の向きを調べ終わった根拠にならない。さらに、積を供給する点を探す途中で
出会う関数の引数まで開くと、元の関数にない要求が混ざる。

1. [基準](Yulang/Exposure.lean) は型を見る正負の位置と、供給元を探す位置を区別する。
   [Report](Yulang/ExposureSparse.lean) は各位置を高々一度報告し、報告する条件を
   基準の経路が存在することと同値にする。[入力位置の定理](Yulang/ExposureTrial.lean)
   `waited` では、元からある要素の位置と負の向きで到達する位置の和集合を取る。
2. [探索](Yulang/SccRegion.lean) はすべての起点で訪問記録を共有する。
   スタックから取り出す回数は、起点の延べ数と、初めて訪れた状態から出る辺の延べ数の和に等しい。
   積の下限が一つもなければ、[供給元の探索を省ける](Yulang/ExposurePrune.lean)。
   これで変わってよいのは内部の訪問順と報告順である。
   [順序に依存しない集計](Yulang/ExposureObserve.lean) に限ってこの置換ができる。
   先頭の一致を使う呼び出し側には従来の順序を保つ。
3. [訪問記録](Yulang/RegionSwitch.lean) の表現を変えても、同じスタックでは
   取り出し回数と発見順が等しい。頂点数を `V` とし、三つの向きに `S = 3V` 個の位置を使う。
   起点が `⌊S/64⌋` 個を超えれば最初から配列にする。そうでなければ集合で始め、
   初めてこの数を超えたときだけ配列に写す。初期化と転記の合計は順に `S`、
   `S + ⌊S/64⌋ + 1`、最後まで集合なら `0` である。係数 64 は実装の選択である。
4. [Rust の出力器](Yulang/RustExposure.lean) は `mark_interface` と二つの役割を
   同時に扱う `collect` に同じ分岐を使う。[照合](Yulang/ExposureTrial.lean) の
   `switched` が、実際の記録から表現の切り替えを含む実行と転記数の一致を導く。
   [再現手順](check-upper.sh) には元の探索との Rust 内の比較もある。

上限は探索の操作数と配列への書き込み数についてのもの。ハッシュ衝突、メモリ確保、
供給元を引く関数の所要時間は数えていない。実測は [検証記録](../notes/verification/2026-12-18-positions/README.md) に分けた。
