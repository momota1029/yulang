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
  任意のネイティブ命令列を実行した結果全体の同値まではここから導けない。
