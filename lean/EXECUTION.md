# 再帰・捕捉・再開の証明を読む

[統合推論の目標 §6](../notes/design/2026-12-15-unified-inference.md#6-健全性の目標と照合)
のうち、名前と依存先が解決した核を扱う。再帰の有限展開との比較は
[SequentialLink](Yulang/SequentialLink.lean) の `Linked.closed`、
関数を含む要求・応答と共有辞書の実行は
[WindowArrowAssurance](Yulang/WindowArrowAssurance.lean) の `Windows.sound`、
関数表まで含めた閉じた実行は
[WindowArrowImageClosed](Yulang/WindowArrowImageClosed.lean) の `Closed.sound` から読む。
最初の三節では定理名の先頭の `Yulang.UnifiedInference.SequentialExecution` を省く。

## 打ち切りと実行の区別

[SequentialExecution](Yulang/SequentialExecution.lean) の `next` は元の再帰コードを
一歩進めるか、値または要求を返す。再帰を開いたときは深さをラベルに残す。
実行中に展開予算を調べる箇所はない。

`Linked.closed` は空の自由変数環境で、宣言の整合性、推論の成功、具体化、
環境の適合という四条件から、辞書をリンクした一つの逐次実行 `j` を構成する。
`Linked.Adequate` はどの展開予算 `k` でも同じ `j` と有限展開の結果 `seq k` を結ぶ。
`k` は再帰の深さの上限で、実行の総ステップ数や観察する要求の個数とは独立である。

- `Adequate.events` は宣言した型に合う任意の有限応答列をたどった先で、値・要求・打ち切りの
  観察が両方向に一致することを示す。返された関数の適用は
  [SequentialTyping](Yulang/SequentialTyping.lean) の `Related` で扱う。
- `Adequate.cut_iff` によれば、打ち切りを観察できるのは、実際に深さ `k` の
  再帰を開く一歩の直前まで到達できる場合に限り、その逆も成り立つ。
- `Adequate.infinite_after` は到達した状態からの無限の内部実行と、同じ応答列で
  ある深さ以降の展開がすべて打ち切られることを結ぶ。停止性は仮定しない。
  一回の打ち切りから発散を判定することもできない。

## 自由変数を渡す場合

| 入口 | 同じ逐次実行を構成できる条件 |
|---|---|
| [SequentialProviders](Yulang/SequentialProviders.lean) の `Feeding.programs` | 空の環境から順に型検査済みの供給元を接続する。再帰と高階関数も扱える |
| 同じファイルの `Feeding.first_order` | 外部の計算が一階のデータを返し、型に合う応答列の先に外部由来の打ち切りがない |
| [HostPrimitives](Yulang/HostPrimitives.lean) の `Primitives.sound` | 外部環境を `Imports` で構成する。この範囲では元の四条件で足りる |
| `Linked.sound` | 一般の環境について各展開の安全性を示す。逐次実行との対応には全予算で [Packets.Inputs](Yulang/SequentialPackets.lean) を満たす同じ入力が要る |

`Imports` の関数は引数を一度評価し、積のデータを読み、要求を出し、応答を使って
さらに関数を返せる。要求木は各経路で有限で、外部から打ち切りを作れない。
引数に含まれる関数は不透明で、呼び出せない。
[PrimitiveArguments](Yulang/PrimitiveArguments.lean) の `primitive_exact` が
引数を扱う手順を既存の逐次機械に落とし、`Primitives.jobs_view` が
全予算で元の外部環境と一致することを示す。

[ExternalSequential](Yulang/ExternalSequential.lean) の `External.unrestricted` では、
型の合う外部関数が展開の打ち切りを検知し、単一の逐次実行が存在しない。
`External.monotone_boundary` は展開の単調性 `ExtEnv` があっても、
外部関数がコールバックを定義域外で試すと `Packets.Inputs` を構成できない反例である。

## 窓を共有して捕捉する

[WindowMachine](Yulang/WindowMachine.lean) はスタックを境界で窓に分ける。
内側から境界をたどり、対象の操作を扱い、かつその地点で要求の重みが
全座標ゼロになっている最初のハンドラーが捕捉する。再開時は飛び越した窓を
再開先のスタックに積み直し、その内側で応答から実行を続ける。
捕捉したハンドラー自身は自動で戻らない。同じ保存内容から何度でも再開できる。

[WindowSimulation](Yulang/WindowSimulation.lean) の `Windows.simulate` は窓の機械の
一歩が、有限個の通常遷移に続く逐次機械の一歩に一致することを示す。
[WindowPaths](Yulang/WindowPaths.lean) の `events`、`cut_iff`、`infinite_after`
が上の結果を窓の機械に移す。`Windows.budget` が数えるのは訪問した境界と
保存した窓の記述子の個数である。物理メモリの共有や実時間の上界は含まない。

## 関数を含む要求・応答と共有辞書

この節の名前空間は `Yulang.UnifiedInference.ArrowPackets.Windows`。
[ArrowPackets](Yulang/ArrowPackets.lean) の `next` が比較対象となる。
この機械は再帰の打ち切りを持たず、値と計算とフレームを相互に定義する。
たとえば要求の引数が関数で、その関数の環境に別の要求の継続が含まれていてもよい。

- [WindowArrow](Yulang/WindowArrow.lean) の `read_load` と `read_encode` は、
  そうした入れ子も含めて元の計算・値を復元できることを示す。
  [WindowArrowMachine](Yulang/WindowArrowMachine.lean) は通常のフレームを窓ごとの
  リストにまとめる。捕捉時は一致したハンドラーの内側を残し、再開時は保存した
  窓の列を再開先のスタックの内側に積む。`dispatch_cost` は探索する窓の数を抑え、
  保存する窓の増分が探索数と同じか一つ少ないことを示す。
  [WindowArrowDescriptors](Yulang/WindowArrowDescriptors.lean) の `cut_iff`
  は捕捉位置と探索数を、元の窓の列を分割する条件だけで特徴づける。
  `shallow_order` は同じ継続を任意の再開先に置いたときの窓の中身と順序を保つ。
- [WindowArrowSimulation](Yulang/WindowArrowSimulation.lean) の `tick_exact` は、
  一回の `tick` が零回以上の内部遷移に続く一回の `next` に対応することを示す。
  [WindowArrowObservations](Yulang/WindowArrowObservations.lean) の `dialogue_iff`
  は任意の有限のやり取りを双方向に照合する。応答を渡すほか、結果や要求の
  引数を関数として呼び、計算を継続に渡せる。観測には要求の重みと保存した
  継続全体を含む。型の合わない応答も比較の対象になる。`failure_iff` は実行時の
  失敗を、`silent_iff` は内部遷移だけが続いて有限の観測を得られない場合を扱う。
- [WindowArrowLink](Yulang/WindowArrowLink.lean) は補助関数の環境を順に延ばし、
  バッチ全体の依存先を集めて各辞書の計算を一度ずつ組む。`Shared.independent`
  は単独でリンクした各結果を変換した列との一致を示す。失敗した位置も残る。
  共有するのは計算で、実行結果のキャッシュについての主張は含まない。
- [WindowArrowAssurance](Yulang/WindowArrowAssurance.lean) の `sound` は
  [ArrowAssurance](Yulang/ArrowAssurance.lean) と同じ四条件で、各依存先と対象の
  プログラムを高速側で構成する。型に合うどの応答経路でも、同じ到達状態で
  公開スキームのすべての適合する結果型を同時に保つ。
  [WindowArrowSafety](Yulang/WindowArrowSafety.lean) の `SafeState.future` は、
  結果・要求の引数・継続を型に合う計算に適用して得た先でも進行できることを示す。

任意の外部関数は計算の内部表現を検査できる。このため外部呼び出しでは元の表現に
戻して渡し、返された計算を変換する。この変換のコスト、物理的な共有、
Rust VM 全体との一致は上の探索数や同値の定理に含まれない。

## 外部関数の本体まで同じ機械で動かす

この節の名前空間は `Yulang.UnifiedInference.ArrowPackets.Windows.Image`。
[WindowArrowImage](Yulang/WindowArrowImage.lean) では
`external` が再帰プログラムの配列の位置を持つ。関数本体のスロット 0 に
未評価の引数を、その後ろに自分自身を含む関数表を渡す。例えば先頭の関数から
二番目を呼ぶときはスロット 2 を使い、二番目から先頭へはスロット 1 で戻れる。
`prepare` はこの表を一度作る。`enter_body` は引数の内部にある継続もそのまま
本体へ渡すことを示す。呼び出しのたびに元の表現へ戻す処理はない。

| 入口 | 型を検査するもの | 実行について仮定するもの |
|---|---|---|
| [Image.sound](Yulang/WindowArrowImageAssurance.lean) | クライアント、補助関数、必要な辞書 | §6 の四条件のうち `Outer` が、外から渡す各計算について全観測深さでの型適合を含む |
| [Image.Closed.sound](Yulang/WindowArrowImageClosed.lean) | 上記に加えて関数表の全本体。未使用の本体も含む | 入力計算は自分で作る。宣言の整合性、コンパイル成功、公開スキームの具体化から `Outer` を導く |

開いた入口では任意の入力計算を受け取れる。外から渡すアドレスを関数型で
使えることは `Outer` が要求し、その前提だけから表全体を検査したとは言えない。
閉じた入口では各アドレスの引数・結果に値型と行を指定し、その矢印を全本体の
環境で共有する。相互再帰の型は宣言する。
[WindowArrowImageTyping](Yulang/WindowArrowImageTyping.lean) の `check_iff`
は各本体で `inferGroups` が作る制約と型判断の一致を示す。`Checked.member` は
観測深さへの強帰納で全アドレスの関数としての適合を導く。停止性は仮定しない。
`Closed.compile` が成功しても、制約に解があるかは `Instance` の条件に残る。
`Closed.compile_iff` はその解を本体・クライアントの型判断と双方向に結ぶ。

閉じた実行は `Closed.boot` で開始する。
[WindowArrowImageRuns](Yulang/WindowArrowImageRuns.lean) の `drive R m` は
最大 `m + 1` 回進め、途中なら `step` に次の状態を返す。`split` により途中から
続けても一度に進めた場合と一致する。`feed` で同じ要求に複数の応答を試せる。
`Closed.failed_iff` は起動時のリンク失敗を、`Closed.observation_iff` は起動後の
失敗を含むやり取りを参照機械と照合する。どちらも型適合を前提にしない。
[WindowArrowImageSafety](Yulang/WindowArrowImageSafety.lean) の
`SafeState.response` は型に合う応答・適用の先に安全な状態が存在することを示す。

配列の位置の符号化や基本値 `Word` はこの Lean 実行器の表現である。
Rust の値表現、アドレス割り当て、ネイティブ関数の実装はこの証明の対象外となる。

## 命令の番地を使って同じ計算をする

[統合定理](ASSURANCE.md) から実行側だけをたどるときは
[WindowByteAssurance.sound](Yulang/WindowByteAssurance.lean) を読む。
名前空間は `Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode`。
`Certified.infer` で得たコードに `lower` を適用した機械の安全性を同じ四条件から示す。

1. [ArrowByteCode](Yulang/ArrowByteCode.lean) と [ArrowByteProgram](Yulang/ArrowByteProgram.lean)
   は子から順に命令を置く。元の項に戻る向きはすべての項、逆向きは正準な配置が対象。
   `compile_size` と `build_size` は構文の大きさと命令数の関係を与える。
2. [WindowByteLink](Yulang/WindowByteLink.lean) は補助関数と辞書の実装を先に命令化して共有する。
   `table_eq` は辞書要求ごとに元の計算と結果が等しいことを、`link_eq` は起動失敗も含む一致を示す。
3. [WindowByteMachine](Yulang/WindowByteMachine.lean) で閉包と継続が持つのは命令を指す番地。
   [WindowByteSimulation](Yulang/WindowByteSimulation.lean) は `tick_eq`、`drive_eq`、`feed_eq`
   から、任意の対話、失敗、内部で進み続ける計算まで元の機械と対応させる。
4. `prefix_iff` は正しい型の応答を与えて観測を繰り返したときの安全性を両方向に移す。
   `observations` と `link_failed` は型の前提を使わず基準実行に直接つながる。
   `resume_twice` では同じ番地と継続から二つの応答を独立に再開できる。

ここでの命令は Lean の配列上のデータである。
一つの命令が使う環境やスタックの長さ、Rust でのメモリ配置と転送費用は命令数に含めない。

## 読み取り回数を含む実行

[命令配列](INSTRUCTIONS.md) では上の機械に対応する実行の配置をさらに具体化する。
応答のたびに予算を変えても、応答そのものを拒否しても、観測と回数の対応が保たれる。
通常の VM で生成している飛び先の表についても同じ章にまとめた。

## Rust から検査する範囲

リポジトリのルートで [lean/check-visibility.sh](check-visibility.sh) を実行する。
このスクリプトはテスト用 VM の
[探索記録](../crates/yu-core/src/recursive/branch/vm/handlers/observations/search.rs)
を Lean に渡す。探索前の全候補列に加え、実際に切り出した窓ごとに
ハンドラーが有効だったかを記録する。
[WindowDispatch](Yulang/WindowDispatch.lean) の `Windows.Bridge.visits` は
この列と探索前の列を照合し、有効なハンドラーだけを数えた捕捉位置を検査する。
たとえば活性の列が `[true, false, true]` で三つ目の窓で捕捉したなら、
有効なハンドラーの二番目を選ぶ。再帰で二つが同じ識別子を持つ場合も区別する。

[WindowOrigins](Yulang/WindowOrigins.lean) は、要求を発行する前の入力から
各候補を保護する理由を計算する。入力は許可で絞り込む前のハンドラーと
呼出元の列、許可の一覧、保護範囲、コールバックの候補と引渡し履歴、
浅い再開で通る窓である。`Origins.projection` は、捕捉位置より外の
未訪問の候補も含め、各候補の操作の有無と可視性が
[DispatchKernel](Yulang/DispatchKernel.lean) の探索に渡す状態から計算した結果と
一致することを示す。実測したマスクや捕捉結果を仮定しない。

[WindowInputs](Yulang/WindowInputs.lean) は各候補の直前で理由ごとに
保護を加え、直後で逆順に解除する比較用の窓を構成する。
`Origins.balance` と `signed` は要求がもともと持っていた任意の重みを扱い、
次の候補に移る前にその重みに戻ることを示す。発行直後の重みゼロの要求では
`aligned` が全候補の一致を導き、`kernel` が捕捉位置を逐次機械に結ぶ。
`measured` は実測した入力と出力が `Origins.check` に通ることを唯一の前提に、
実行時に選んだ窓とこの比較用の窓での捕捉位置を照合する。

## 許可を合成する前の境界

[WindowPermissions](Yulang/WindowPermissions.lean) は `Window::visible` の
合成ループを扱う。以前の窓の許可が優先され、呼出元から加える窓は同じ
識別子のうち最初に残るものを使う。`Hidden` は落とすが `Only []` は残る。
`source` はこの結果を上の送信時の許可判定に結ぶ。`forward_exact` と
`backward_exact` は境界ごとに保護し、設置範囲を抜けた分を解除する経路と、
必要な境界だけをたどる経路の一致を、任意の初期重みで示す。

元の重みが −1 なら、一度の保護で 0、二度で 1 になる。合成した許可は
どちらも `Hidden` になり得るため、許可だけでは判定できない
（`mask_insufficient`）。[WindowPayments](Yulang/WindowPayments.lean) は
保護と逆輸送を個々の境界と許可で記録する。`selected_transfer` と
`transfer_tree` は実際に消す組でだけ許可の一致を検査し、
引数と結果の輸送を符号付きの要求と高階の値に結ぶ。
同一識別子に対する許可が常に同じだという仮定は置かない。

[WindowRecovery](Yulang/WindowRecovery.lean) の `Recovery.measured` は、
保留した窓の復元を許可の記録とともに検査し、任意の設置範囲について
保護と逆輸送の作用が保存されることを示す。
[テスト用の観測器](../crates/yu-core/src/effect/nominal/syntax/script/effects/callback/certificate/grants.rs)
は合成・引渡し・復元の各地点で元の入力と実際の結果を取得する。

これらは各地点の局所的な検査である。送信の照合は合成後の許可から始まり、
比較用の窓には任意の型付きの腕を与えられる。ソースから全境界と履歴を
過不足なく生成したこと、実機の命令アドレスと腕の本体の対応、
保存したレジスターを含む Rust VM の全遷移と逐次機械の一致には
未証明の部分が残る。
