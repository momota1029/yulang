# shallow handler で解を一つずつ取り出す

[§5.2–5.5](../../spec/05-effects.md) の試験例。操作を処理した後、継続は同じ handler に
自動では包まれない。継続を二度呼べることに加え、後でもう一方を呼べる形で返す必要がある。
[LogicT の論文](https://okmij.org/ftp/papers/LogicT.pdf) の `msplit`、公平な選択と結合、
`once`、`ifte` を目標にする。以下は Yulang で書く使用例で、言語仕様や標準 API の追加決定は含まない。

```yulang
act search:
    our pick: () -> bool
    our reject: () -> never

my empty () = search::reject()
my pure x () = x
my bind(xs: () -> [search] _, f: _ -> [search] _) () = f(xs())

my append(left: () -> [search] _, right: () -> [search] _) () =
    if search::pick(): left() else: right()

my msplit(action: [search] _) = catch action:
    search::reject(), _ -> :none
    search::pick(), k -> case msplit(k true):
        :none -> msplit(k false)
        :some (x, rest) -> :some (x, append rest (\() -> k false))
    x -> :some (x, empty)

my interleave(left: () -> [search] _, right: () -> [search] _) () = case msplit(left()):
    :none -> right()
    :some (x, rest) ->
        if search::pick(): x else: interleave right rest ()

my fair_bind(xs: () -> [search] _, f: _ -> [search] _) () = case msplit(xs()):
    :none -> empty()
    :some (x, rest) -> interleave (\() -> f x) (fair_bind rest f) ()

my once(xs: () -> [search] _) () = case msplit(xs()):
    :none -> empty()
    :some (x, _) -> x

my ifte(test: () -> [search] _, yes: _ -> [search] _, no: () -> [search] _) () = case msplit(test()):
    :none -> no()
    :some (x, rest) -> { my v = append (pure x) rest (); yes v }

my naturals n () = if search::pick(): n else: naturals (n + 1) ()

my numbers_and_marker = interleave (naturals 0) (\() -> 99)
my first = msplit(numbers_and_marker())
my second = case first:
    :none -> :none
    :some (_, rest) -> msplit(rest())
```

`msplit` は左の計算だけを包み直す。解が得られた時点では `k false` を呼ばず、
左の残りの後ろに thunk として置く。左が尽きたときに初めて右を包み直す。
通常の `bind` は左から順にすべての解を試す。`fair_bind` は各解からの探索を交互に進める。
`ifte` は条件の先頭を保存するので、条件中の外部操作を再実行しない。
条件が成功してから `yes` が全て失敗しても `no` に戻らない。

`numbers_and_marker` では最初の解が 0、次の解が 99、以後が 1, 2, … となるのが期待値である。
左の残りを先に列挙し切ろうとすると 99 は出ない。外部の操作で停止したときは
その要求を先に外へ渡す。切り替えは解を一つ観測した時点で行うので、
次の解を返す前に停止しない計算には公平性の保証が及ばない。

## 証明の範囲

- [LogicSplit](LogicSplit.lean) は要求に対する全ての返答を含む木の上で
  `msplit` を定義する。`msplit_exact` は先頭と残りを再結合した木が、
  初めから全解を集めた木と一致することを示す。順序、重複、外部操作も含む。
- [LogicRest](LogicRest.lean) は二つの thunk から選択を作る。`split_alternative` は
  左を分解して右を残りの末尾に置いた結果を再結合すると、元の選択を分解して
  再結合した結果に等しいことを示す。外部操作の応答ごとの残りも含む。
  対象は木の上の観測であり、Yulang の closure への変換は含まない。
- [LogicMachine](LogicMachine.lean) は保留した枝を配列区間の継続、handler の有効・無効、
  返答の組で持つ。`execute_exact` は観測が得られた全予算について、次の解と残り、
  終了、または外部操作と各応答後の探索が対応することを示す。
  [eventually](LogicTotal.lean) は有限の保留列について、各 VM 呼び出しの予算を十分に取れば、
  次の観測までの仕事の取り出し回数が `pending` 以下で済むことを示す。
  `pending` は選択の左右に潜む木の節点を数え、外部操作以降を数えない。
  入力の命令数に対して指数的になり得る。実行時にはこの数を計算しない。
- [from_source](LogicTotal.lean) は [型検査](NativeCombined.lean) を通ったアクションと
  純粋な再帰関数群について、単相化した関数を使う探索と元の評価の最初の観測をつなぐ。
  元の行と値の上界、後続の枝と要求の全応答に対する対応を含む。
  スカラー関数の深さ切れは結果の一種で、探索の失敗とは区別する。
- [LogicFair](LogicFair.lean) は各解を順番に取り出せる列についての別の定理である。
  0 から数えた左の i 番目は合流後の 2i 番目まで、右は 2i+1 番目までに現れる。
  `diagonal` は有限個の行に対し、i 行目の j 番目が 2^i × (2j+1) − 1 番目までに現れることを示す。
  行ごとの解は無限でもよい。これは解の位置の上限で、評価時間の上限ではない。

## 通常の CLI での観測

[interleave.yu](../../examples/playground/interleave.yu) は上の `msplit`、
`interleave`、`naturals` を含み、最初の3解を表示する。
[ScriptFair](ScriptFair.lean) の `exact` と `fair` は、引数の位置を入れ替える操作と
`LogicFair` の列の対応を扱う。[照合の手順](Coverage.md) では、空列や重複を含む
有限列と無限列を組み合わせ、通常の実行器の出力と比較する。

[fair-bind.yu](../../examples/playground/fair-bind.yu) では `fair_bind` に外側の
無限列と、各解から別の無限列を作る関数を渡す。先頭8解は
`0, 10, 1, 20, 2, 11, 3, 30` となる。[ScriptBind](ScriptBind.lean) の
`stable`、`unfold`、`fair` は各行に少なくとも一つ解がある場合、
`diagonal` と同じ位置の上界が無限行でも成り立つことを示す。
空行を含む有限行は `bindRows` で別に照合する。

[再帰呼び出し](../../crates/yu-core/src/effect/nominal/syntax/script/effects/tail/invoke.rs)
では、同じ定義の同じ引数配置に戻るとき、途中の処理と引数を保存する。
[復帰処理](../../crates/yu-core/src/recursive/branch/vm/handlers/call.rs) は、
再開する継続の中に同じ関数が含まれる場合、その関数が復元する範囲も退避する。
[ScriptCall](ScriptCall.lean) は退避範囲が十分な場合の復元と、呼び出しと要求の
位置が経路上で互いに排他的な場合の要求回数を扱う。

この再帰呼び出しには、スカラーとスカラーを要素とするリストを渡し、返せる。
[命令の選択](../../crates/yu-core/src/effect/nominal/syntax/script/layout.rs) は
再帰の復帰先と引数に必要な表現を集め、コピー、分岐、`+`、表示を確定する。
[ScriptLayoutRun](ScriptLayoutRun.lean) の `compiled` は与えられた有限の操作列を
扱う。[ScriptLayoutReplay](ScriptLayoutReplay.lean) の `compiled` はさらに、
同一の復帰処理を持つ呼び出し元を順に復元し、任意の有限回の再開で
返す値と最後のレジスタを比較する。復帰処理と各段の判定結果を与える。
ソースからの経路の抽出、退避範囲の計算は含まない。

新たな handler をまたぐ場合、
呼び出し先の本体からその handler が見え、外に出る要求が元の handler で扱う
親の範囲に収まることを検査する。内側で包んだ callback が持つ許可は別に追跡し、
再帰の復帰先を越える時点で保護された要求を転送する。要求が繰り返される可能性を保守的に残すため、
実際には一度しか要求しないコードでも拒否することがある。列の公平性の定理から
高階再帰のコード生成の正しさや評価の停止性は導けない。

## 実装との境界

[検査用の入力](../RunLogic.lean) は bool を送り自然数を返す命令を使う。
この試験に限り `pick` の返答 0 が左、1 が右で、`reject` は再開しない。
二つの印には親、操作、衛生性を表す符号付きの座標を含める。
[照合](../../crates/yu-core/examples/check_logic.rs) はソースの全解と、
[Rust の分割](../../crates/yu-core/src/effect/logic.rs) を繰り返した結果を比較する。
同じ外部要求に 0, 1, 7 を答え、保留した枝を含む結果を毎回比較する。

[関数を返す handler](EscapeInference.lean) は、継続を捕捉する単引数関数の型と行を
[呼び出し位置](EscapeCall.lean) から検査できる。上の例ではさらに組の中に関数を格納する。
この表現と命令の接続、再帰的な高階関数の単相化、[§5.8](../../spec/05-effects.md) の
`.logic` などから同じ関数への解決は、この試験だけでは検証できない。
