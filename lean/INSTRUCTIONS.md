# 命令配列を使う実行と観測の対応

[核の保証](ASSURANCE.md) の実行を一段ずつ置き換える。
型の前提が要るのは安全性を導く箇所である。実行を置き換える過程では、
失敗、予算切れ、外部の応答を拒否する経路も比較する。

## 何を比べるか

例えば一回目の実行で要求が出て、応答後に同じ継続を二度使うとする。
最後に返る数だけを比べても、違う場所で捕捉したり、途中の要求が抜けたりしたことは分からない。
[Replay](Yulang/WindowByteReplay.lean) は各回の予算と外から渡す応答を入力に取り、
その回の停止位置で見える結果と、読み取った命令数の対を比較する。
答えを返す以外にも、結果の関数や要求の引数、再開用の関数を呼ぶことができる。

| 読む順 | 基準から変えたところ | 証明の結論 |
|---|---|---|
| 1 | [木を子から順に配列へ置く](EXECUTION.md#命令の番地を使って同じ計算をする) | `Bytecode.sound` は辞書のリンクを含む。応答列とリンク失敗の一致は型付けによらない |
| 2 | [命令を読む箇所を分離する](Yulang/WindowByteFetch.lean) | 評価、関数適用、復帰、応答が次の命令を必要とする場合を特定する |
| 3 | [一回の命令読取りで分岐を選ぶ](Yulang/WindowByteControl.lean) | `tree_drive` と `prefix_iff` が基準の遷移と安全性に結び付ける |
| 4 | [保存した配列の範囲と書込み用のバッファを使う](Yulang/WindowByteStack.lean) | 復元・切出し・取り出しが、平坦なスタックでの操作に一致する |
| 5 | [スタックを直接使って評価と応答を行う](Yulang/WindowBytePhysicalReplay.lean) | `Trace.sound` が任意の安全な環境から、全深さの安全性と検査された記録の一致を導く |
| 6 | [復帰先を命令選択時に積む](Yulang/WindowByteEager.lean) | 保留中の復帰先を展開した状態を比べれば、各回の実行、応答、費用が等しい |
| 7 | [保留用の分岐を省く](Yulang/WindowByteEagerDirect.lean) | 実際の表現で到達する状態では `direct_advance` と `direct_measure` によりこの処理を省ける |

[測定値の上界](Yulang/WindowByteReplay.lean) で、各回の命令の読み取りは
`extra + 1` 以下、外部からの応答処理ではさらに 1 以下となる。
予算の列が長すぎても、計算が終われば残りは使わない。
関数探索や継続のコピー、確保、解放を含む総実行時間の上界ではない。

## どの安全性定理を使うか

* 外から核の任意の仕事を持ち込むときは
  [Eager.sound](Yulang/WindowByteEagerAssurance.lean) を使う。
  宣言の妥当性、推論成功、スキームの具体化、外部環境との関係の四条件でよい。
  すでに復帰先を包んでいる仕事も扱う。
* [Eager.direct_closed と direct_sound](Yulang/WindowByteEagerLink.lean)
  は、復帰先を積む前の中間表現を保存しない実行器に対応する。閉じた起動なら
  外部環境は空である。開いた起動では、入力の表現が `BareEnv` を満たすことを要する。
  応答も同様に `BareFeed` を要求する。[不変条件](Yulang/WindowByteEagerData.lean)
  は閉包と継続にも及び、保持中の配列では現在の窓の外まで調べる。
  保存された継続を一度しか使えないという条件はない。
* [Reading.verified](Yulang/StructuralSourcePhysical.lean) では
  [構文・推論結果・命令の検査](STRUCTURAL_SOURCE.md) が成功すれば、
  厳格な引数の列について入力表現の条件を内部で導く。`Verified.directSafety` が
  全深さの実行を扱う。実測値の検査 `inspectLog` には型が合わない入力も渡せる。

## Rust のどこが対応するか

[RunRustWindow](RunRustWindow.lean) で
[制御表](../crates/yu-core/src/effect/bytecode/control.rs)、
[命令型、読込み検査、命令選択](../crates/yu-core/src/effect/bytecode/decode.rs)、
[呼び出しと復帰](../crates/yu-core/src/effect/bytecode/call.rs) を生成する。[オペランドの位置](Yulang/WindowBytePattern.lean)、
[不正な参照を返す順と走査回数](Yulang/WindowByteValidate.lean)、
[直接スタックへ積む操作](Yulang/WindowByteTransfer.lean) を同じ命令の定義で結ぶ。
[Native](Yulang/WindowByteNative.lean) は文字列として出力する箇所を分けている。

[check-bytecode.sh](check-bytecode.sh) は生成したファイルの一致と
[実行器](../crates/yu-core/src/effect/bytecode.rs) の配列・記録を検査する。
[WordPort](Yulang/WindowByteWordPort.lean) は試験で使う単純な引数・応答を扱う。
[check-source.sh](check-source.sh) は通常の行推論から採取した命令についても同じ機械を使う。
動作が一致する定理は Lean 内の各機械間で成立する。Rust の記録を読み出す処理、
メモリ管理、手書きの分岐、コード生成器の文字列出力とコンパイラは別に検証する必要がある。
通常のスクリプト VM は [独自の命令](../crates/yu-core/src/recursive/branch/vm.rs) を使う。

## 関数や継続を応答として渡す

[Higher](Yulang/WindowByteHigherProof.lean) は外部の供給元も有限個の命令列で与える。
同じタグの関数でも本体や保存された環境、再開先が異なり得る。
[Calls](Yulang/WindowByteCallProof.lean) は引数の取り出しから次の状態を作るまでを
分解し、`tick_eq`、`loop_eq`、`measure_eq` で失敗や実行予算を含めて状態と読み取り回数を
比較する。[check-higher.sh](check-higher.sh) がネイティブの添字幅に対して
`Higher.certified` と `Physical.Calls.certified` を検査する。
同じ印の別の関数や継続への差し替えも試している。

## 衛生性とスタックの切り出し

[Routing.sound](Yulang/WindowByteRouteSound.lean) は、重みの非零の成分を数える
[疎な更新](Yulang/WindowByteSparse.lean) で式の処理と再開を進める。`cancel_iff` は
最初の重みを任意に取り、通過した境界の分を加え終えたときに各座標が 0 になる条件を示す。
捕捉候補ではこの判定に加え、親と操作の一致が必要である。

通常の VM で同じ位置が選ばれるかは [Script.same_iff](Yulang/WindowScriptSparse.lean)
を参照。実測した経路に対して、開始時の全座標が 0 なら選択が一致する。
0 から始めない場合に一致するのは、通常の探索で見つからず、
重みを相殺して受け取れる候補もないときに限る。
例えば最初が −1 で境界によって +1 になる場合は、重みを捨てて比較できない。

[Script.replay](Yulang/WindowScriptRestore.lean) が、一つの送出について、
操作の出所、経路、切り出した領域、複数回の再開が共有する保存部分、符号付きの重みでの比較を結ぶ。
[切り出しの検査](Yulang/WindowScriptCuts.lean) はバッファの識別子、両端、所有者と
各セルの種別を調べる。全レジスタの値や送出前に失われた履歴は復元しない。
両機械が無条件に一致するとは主張しない。

## 通常のスクリプト VM の飛び先

ここからは上記の命令列とは別の、通常の VM の `WordPlan` を扱う。

- [JumpPair](Yulang/JumpPair.lean) と [JumpLayout](Yulang/JumpLayout.lean) が
  命令の融合に使える入口と、移動先と復帰先の対応を与える。
  例えば値を積んだ後に二つ目の値を読み出す命令では、最初の値を積む前後で
  有効な位置が変わり得る。融合時にも同じ値を読む条件が要る。
- [JumpTable](Yulang/JumpTable.lean) で、前進する分岐を逆順に調べて得た表と、
  各地点から飛び先をたどる判断を比較する。[JumpRust.all_sites](Yulang/JumpRust.lean) は
  長さ `n` の適格な配列で数える読み取りが `5n` 以下と示す。
- [check-jump.sh](check-jump.sh) が生成した Rust と、実際の飛び先と融合を照合する。
  次節の検査はさらに、各命令を実行して得る値を扱う。

## 通常のスクリプトで値を読み書きする

**一つの関数**については [Typing.public_safe](Yulang/JumpContract.lean) から読む。
対象は `WordPlan` に変換できるスカラー値で、公開関数に外部セルの読み出しがない場合は
入力の上界を満たす任意の引数と、任意の再帰の深さを選べる。宣言の入力ごとの入口、
命令表の変換、各地点の型を検査する。特定の引数の実行に成功したという仮定はない。

| 段階 | 主張 |
|---|---|
| [入力と演算](Yulang/JumpOperand.lean) | 元の値とワード表現の読み出し・演算が対応する |
| [関数本体](Yulang/JumpBody.lean) と [継続](Yulang/JumpFrames.lean) | 命令の融合、呼び出し、復帰を比較する |
| [実行](Yulang/JumpExecution.lean) と [全域性](Yulang/JumpTotal.lean) | 設定した深さの下で同じ結果を得る。元の命令の実行数を `n`、変換後を `m` とすると `m ≤ n ≤ 3m` |
| [型保存](Yulang/JumpSafety.lean) | 途中で不正な状態に陥らず、通常の戻り値は許された型を持つ。中断と深さ制限の到達を区別する |

**初期化からの全経路**については [Script.script](Yulang/JumpControl.lean) を使う。
検査を通るスクリプトなら、空のストアから任意の有限ステップ進めた時点で
元の機械と変換後の機械が同じ状態に到達できることが同値になる。終了前なら
同じ次状態を両方で作れる。`Valid.load` は読んだ値が実際に以前の評価に現れ、
宣言上の型とその場所での型の両方を持つことも示す。後ろへ戻る分岐を持つ
ループも含む。前にしか進まない制御列なら `finished` が終了までの上界を与える。

[Script.observed](Yulang/JumpScriptReplay.lean) は通常の VM で得た評価順、セルの値、
飛び先、終了状態をこの実行に照合する。命令列から検査した範囲と、入力となる
コードを作ったフロントエンドの正しさは区別する。外部への出力や割り込みは対象外である。

## 解決後の式を起点にする

[Expr.public_inputs](Yulang/JumpExprSound.lean) は、公開した入力上界に入るすべての
スカラー値について、式の評価、通常の命令、変換後の命令が同じ結果を出すことを示す。
結果の型は公開した下限、または引数をそのまま返す経路での入力型である。
呼び出しの深さは任意に選べる。深さを使い切る実行も比較し、再帰の停止は要求しない。

| 読む順 | 検査と保証 |
|---|---|
| [解決後の入力](Yulang/JumpExprInput.lean) | 変数の位置から引数、局所束縛、モジュールのセルを区別する。`verified` で検査した式からスクリプトの同じ命令表を復元する |
| [数値の精度](Yulang/JumpPrecision.lean) | `selected_iff` が精度を選んだ根拠を、元の依存辺と具体的な数値の位置からの経路で特徴付ける |
| [基準の命令列](Yulang/JumpExpr.lean) と [生成器](Yulang/JumpExprBuilder.lean) | 木をたどりながら長さを記録し、後続の列に各命令を一度ずつ足す。`exact_body` と `check_eq` は命令列と判定の一致を、`size` は節数を N とすると命令と行き先が合計 2N + 1 個以下であることを示す |
| [局所状態](Yulang/JumpExprFrame.lean) と [全実行](Yulang/JumpExprScript.lean) | 束縛を保持する領域と一時値を分ける。`script` で空のストアからの任意の長さの実行を双方向に比較し、`safe_prefix` が停止前の次の一歩を保証する |

これらの式は `Program::closed` へ渡す段階のものである。[照合](check-jump.sh)
ではスカラー用のコードを適用できること、公開署名、各地点での初期化を別々に検査する。
一般のソースからこの式と署名を取り出す処理、別の機械で動く高階の式はこの定理の範囲外である。

## 保護を重ねた経路を調べる

[反例](Yulang/WindowScriptOffers.lean) `inadequate` は、すでに共通部分を取った
許可だけでは一般の初期重みからの可視性を決められないことを示す。
全許可から同じ拒否を一度通った履歴と二度通った履歴は、どちらも空の許可になる。
出発時の重みが −1 なら、一度の側だけが 0 になる。初めから許可がない場合とも区別が要る。

- [送出時の履歴](Yulang/WindowScriptSend.lean) が残っていれば `raw_exact` により、
  通常の検索と履歴を投影した検索が一致する。再試行の経路も含む。
- [符号付きの検査](Yulang/WindowScriptWitness.lean) `dispatch_exact` では任意の初期重みに
  境界の寄与を足し、捕捉時にすべての座標が 0 であることを調べる。
  [実機の照合](check-visibility.sh) で与えた追加の重みは検査用の入力である。
  通常の VM がすべての送出でこの履歴を保存するとは仮定していない。
