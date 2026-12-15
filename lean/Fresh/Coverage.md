# 型推論から実行までの対応範囲

2026-12-13 時点。[言語仕様](../../spec/README.md) の章ごとに、型推論と単相化に何が届くかを示す。
仕様の「仮採用」「未定」の扱いは各章に従う。Lean の欄は再利用できる断片の所在を示す。
断片ごとに入力、型の意味、証明の前提が異なる。[Fresh の検証](check.sh) は
[別の核](../README.md) の全定理を検証するものではない。

## 実行できる入口

- [yu-syntax](../../crates/yu-syntax/src/lib.rs) が構文木を作る。[構文例の受理](../../spec/parser-gaps.md) は型付けの範囲を表さない。
- [yu-core](../../crates/yu-core/README.md) の [Definitions::compile](../../crates/yu-core/src/recursive.rs) は、
  名前を番号に解決した純粋な再帰関数群と [Client](../../crates/yu-core/src/mono/client.rs) を受け取る。
  [入力例](../../crates/yu-core/examples/identity.json) からは真偽値と整数の二つの入口を持つ命令列が得られる。
- [run_scalar](../../crates/yu-core/examples/run_scalar.rs) は Yulang で書いた単引数の相互再帰、
  整数と真偽値の束縛、入れ子の呼び出しをこの推論器に渡す。[生成物](ScalarCallsImage.lean) は
  呼び出し側も含む。[Lean との照合](../RunScalar.lean) は保存後に VM と Cranelift で実行する。
- [run_program](../../crates/yu-core/examples/run_program.rs) は単引数の再帰群で整数、真偽値、文字列の
  [union と never](UnionInterval.lean) を推論する。`if`、真偽値の `case`、非末尾呼び出し、
  文字列補間、`builtin::abort` を [VM](../../crates/yu-core/src/recursive/branch/vm.rs) で実行する。
  [リストの添字](UnionIndexBinding.lean) は、構築済みのスカラー束縛の範囲に対する
  読み出しを同じ型判断と命令列に含める。複数の読み出しと一つの不変な型引数の関係、
  生成した命令による順次評価、範囲外の異常終了を扱う。
  [型注釈](UnionAnnotation.lean) は別名を介した要求と各要素・各読み出しの制約を結ぶ。
  変換を必要としない注釈を命令列から消せる。[Rust の変換](../../crates/yu-core/src/effect/nominal/syntax/branch/lists.rs)
  は読み出しと別名だけに使うリストを連続したローカル変数に置く。CST からの変換と
  Rust のキャッシュの正しさは未証明である。
  [初期化順](Initialization.lean) では計算する束縛から呼び出す関数の探索結果を再利用し、
  `EvaluationOrder.Ordered` との同値と探索回数の上限を示した。
  [スカラー値の捕捉](UnionCapture.lean) は初期化の順序、各入口の型付け、保存と復元、
  再帰中も読み出しが初期化式を再実行しないことを扱う。
  [Rust](../../crates/yu-core/src/effect/nominal/syntax/branch/initialization.rs) は
  スカラー、タグ付きの値、リストを参照する関数を検査する。空リストを返す呼び出しも含む。
  [実行時](../../crates/yu-core/src/recursive/branch/vm.rs) に初期化済みの値を共有する。
  [Captured.verified](UnionCapturedProgram.lean) はリストを捕捉した場合について、
  全要素の下界を共有する読み出し規則、伝播回数、推論専用の宣言を除いた命令列の保存と復元、
  実行結果の一致を示す。一般のクロージャは対象外である。
  [名前付き enum の構築と分解](UnionCase.lean) では、同じ宣言の型引数を共有するタグを一つの区間で扱う。
  [Rust の変換](../../crates/yu-core/src/effect/nominal/syntax/branch/dispatch.rs) は各腕を関数にし、
  構築時に選んだタグから対応する腕を呼ぶ。再帰群と同じ型判断と保存形式を使う。腕の関数への変換は未証明。
  [Rust の実行器](../../crates/yu-core/src/recursive/branch/vm.rs) は関数から返すタグを保持し、
  一度束縛した値を複数の `case` で使える。[照合](../RunUnion.lean) は保存前後の実行に加えて各入口の全列を比較する。
  [Returns.Heads.Source.end_to_end](UnionHeadProgram.lean) は、位置の番号、タグの宣言、
  各腕の呼び出し先を与えた式から戻り値の親を推論する。引数はスカラーで、各タグは引数なし、
  または型引数一つを運ぶ。各位置でスカラーの集合か一つの enum の親を扱える。
  その範囲で親の最小解、[再帰群の公開する呼び出し関係の一意性](UnionReturnProgram.lean)、
  各入口の最小の戻り型、ロード後の実行と評価の一致を結ぶ。型引数ごとの射影には
  [全引数に共通の解](UnionReturn.lean) がある。番号と本体を固定すれば、宣言の順序を変えても
  [各入口の命令列まで一致する](UnionHeadOrder.lean)。費用は親と区間の伝播で作業リストから取り出す回数、
  および[親の索引の構築と伝播](UnionHeadCost.lean)で読み書きする木の節点数に上限がある。
  [出力量](UnionHeadSize.lean) は、単相な入口、命令、分岐表の宛先、全ての戻り型の列を含めて
  式の大きさと結果の列数の和に対して線形である。
  [Returns.Cells.end_to_end](UnionReturnStartup.lean) は同じ単引数の言語で、初期化順を与えた
  モジュール内の束縛をスカラーまたはタグ付きの値として捕捉できる。初期化前の参照は
  [全ての腕と再帰呼び出しをたどって検査する](UnionCaptureOrder.lean)。各初期化式と主入口を
  型付けできる条件、親と区間の推論、探索回数の上限、出力サイズ、実行結果の一致を結ぶ。
  [初期化専用の入口](UnionReturnPrivate.lean) はダミーの真偽値を受け取る一つだけを残す。
  [保存した値](UnionReturnCells.lean) の読み出しは呼び出し深さを消費せず、
  タグと中身をそのまま分岐に渡す。Lean の読み出しは専用の呼び出しを実行時に識別する。
  直接読み出しへの置換は Lean の式単位で示した。Rust の命令列との対応は実例で照合する。
  再帰本体に置ける [閉じた計算](UnionAction.lean) では、[act の method](EffectMethodChain.lean) が
  操作の真偽値を調べ、自然数で再開するか外側へ転送する。
  [ソースの変換](../../crates/yu-core/src/effect/nominal/syntax/branch/methods.rs) は
  型引数のない act と単引数の handler を扱う。
  [腕からの複数回再開](EffectReply.lean) は、局所束縛、分岐、計算した値の受け渡しを含め、
  [型検査と実行](EffectReplyTyping.lean) を示す。名前を変数番号に変換した後の式から始まる。
  [局所式](UnionActionInput.lean) は未解決の role と act の列を受け取り、
  [同じ入力に対する呼び出し側の選択との一致](UnionLocalMethod.lean) を示す。
  [各出現の型付けと命令生成](UnionActionProof.lean) は `Tail.Package.end_to_end` の
  `locals` で取り出せる。タグの中身、初期化式、使われない分岐も含めた
  [型の親を決める前の位置](UnionHeadEffects.lean) については、
  `Returns.Heads.Source.end_to_end` と `Returns.Cells.end_to_end` の `methods` で取り出せる。
  [role と act を含む列](EffectRole.lean) では、入力が具体的な一引数の role について、
  名前つきの出力を全メソッドで共有し、受け手の行を保ったまま値の本体を継続に積む。
  `Mixed.Chain.compile_exact` は閉じた列の受理条件、`end_to_end` は型と命令、実行結果を結ぶ。
  [同じ入力を取る別の role の前提](EffectRoleRequirements.lean) を足したとき、
  `Mixed.Chain.compile_iff` は各メソッドが要求する全ての role で同じ入力への
  `impl` が一意に決まることを追加条件とし、もとの命令列を保つ。
  `compile_congr` は同じ含意を持つ二つの前提グラフで成否と生成物が一致することを示す。
  `Catalog.indexed_eq` は前提を満たさない role から逆向きに探索する判定との同値性を示す。
  `reverse_work` によるキューの取り出し回数は、入力型ごとに前提の辺数の 2 倍以下である。
  隣接先と候補の検索、診断用の走査はこの回数に含めない。
  [Rust の宣言の収集](../../crates/yu-core/src/effect/nominal/syntax/branch/methods/role.rs)
  と再帰群の出口への配置はこの証明の範囲外である。
  [呼び出し側での処理](../../crates/yu-core/src/effect/nominal/syntax/branch/producers.rs) は、
  相互再帰とその呼び出し後の[比較・分岐・操作列](../../crates/yu-core/src/effect/nominal/syntax/branch/producers/frames.rs)
  から要求を集め、そこで選んだ role の本体と handler を各末尾に置く。
  [選択](UnionMethod.lean) は一つの呼び出しに一つの列を決める。
  [各出口の実行](UnionTailEffects.lean) は、継続を含む操作の列への直接適用、
  十分なステップ数での分割スタックの結果、出口ごとの命令数の上限を結ぶ。
  この保証は `Tail.Package.compatible` の `original.methods` に含まれる。
  [文脈の有限性](UnionFrameBound.lean) は、辺ごとに固定の継続を持つグラフで判定できる。
  構文木からのグラフの抽出と文脈別の関数番号の割り当ては Rust で行い、この二段階は未証明である。
  [統合定理](UnionTailProgram.lean) は文脈別に番号を付けた式から role・act の選択と SCC 分割を行い、
  [全ての引数型の入口](UnionMono.lean)を生成して、本体を共有した表からの実行までを扱う。
  [Rust の読み込み](../../crates/yu-core/src/recursive/branch/image.rs) には元のソースが要らない。
  [宣言順の独立性](UnionOrder.lean) と [異常終了と handler の関係](UnionFatal.lean) も同じ入力で示す。
  [Tail.Package.compatible](UnionReturnBridge.lean) は handler 選択後のスカラー式を同じ親の推論に渡し、
  生成に成功する条件、入口で使える型、実行結果を結ぶ。
  [Returns.Program.end_to_end](UnionProgramProof.lean) は、操作を転送する再帰関数と
  その結果をタグに包む呼び出し側を同じ関数群に入れ、モジュール初期化も扱う。
  [元の式の型判断](UnionProgramJudgment.lean) は、再帰群とその全入口で method の選択と
  公開する型の関係を共有する。[初期化の検査](UnionProgramStartup.lean) も同じ式を使う。
  `linked` は通常の出力と[初期化専用の入口を絞った出力](UnionProgramEntries.lean)の全入口に
  この関係を使い、残った入口の命令列と初期化を含む実行の一致を示す。
  呼び出し側の handler の実行ステップ数は型付けに影響しない。
  [参照実行](UnionProgramRun.lean) は転送先の要求を呼び出し側で処理し、
  生成した表での実行と任意の呼び出し深さで一致する。
  [入力](UnionProgramSource.lean) は文脈ごとの番号と可視な宣言を受け取る。
  handler 自体の結果は整数か真偽値であり、腕から任意の enum を直接返す場合は未接続である。
  [WordProgram.end_to_end](WordProgram.lean) はこの入力から、単相化した各入口を
  [機械整数と任意精度整数を併用する命令列](WordMachine.lean)に変換する。
  連続する純粋な読み出し二つと二項演算を一命令にまとめる。符号付き 64 ビットの
  加減乗算があふれたときは、その演算の二つのオペランドを任意精度で扱う。
  公開型の必要十分条件、任意の深さでの参照実行との一致と安全性は通常の入口と
  初期化用の入口の双方で成立する。命令数は変換前以下で、バイト数は数えていない。
  `Budget` は生成に成功した同じプログラムについて、method 探索、結果の形を解く
  キューと索引、区間推論のキュー、変換後の出力を合算する。区間推論単独の
  [上限](WordProgram.lean)は失敗時にも成立する。訪れた SCC の入力数の和を N、
  初期制約数と禁止制約数と辺数の 2 倍の和を W、辺数を E、最大 SCC の関数数を K とすると、
  キューからの取り出しは N + 5W + KE 回以下である。5 は現行の基本型数である。
  W と E は role 需要の共有による辺も含む。構文解析、グラフ構築、SCC 分割、
  任意精度演算のビット計算量、プログラムの実行時間はこの上限に含まない。
  [FlowProgram.end_to_end](FlowProgram.lean) はこの区間推論を
  [入力を最大 64 個ずつまとめる処理](FlowBatch.lean)に差し替える。
  入力から結果への個別探索でたどった辺の累計がその群の辺数を超えたら、
  残りの入力に [64 ビットの到達性判定](FlowBits.lean)を使う。
  関数の SCC 内で、型変数どうしの相互到達性によって変数をまとめる。
  [逆向きの探索](FlowOrder.lean)の終了順を使って
  [元のグラフを探索](FlowComponents.lean)する。異なる成分を結ぶ辺に沿って
  番号が必ず小さくなる。辺に現れない変数にはそれぞれ固有の番号を与える。
  [成分番号で辺を分類](FlowBuckets.lean)し、番号の大きい順に取り出す。
  戻り道がある辺は除外する。残る辺は入力 64 個の組ごとに
  上流から順に一度ずつビット和を伝える。重複した辺も個別に数える。
  どの入力がどの返り値の位置に届くかは元の個別探索と一致し、初期化の有無を問わず
  生成したファイルも一致する。キューからの取り出しと転送の合計の上限は
  N + 5W + min(K, 2 + ⌈K/64⌉)E である。統合定理ではさらに、型変数の
  SCC 分割で 2 回の深さ優先探索が取り出す頂点の延べ数を最大 7E 回と数える。
  成分間の辺数を F とすると、別の上限 N + 5W + 9E + ⌈K/64⌉F も成立する。
  統合定理は二つの上限の小さい方を使う。すべての辺に戻り道があれば
  F は 0 になり、K に依存する転送は発生しない。実際に推論した群を数え、
  不整合で停止した群を含む。関数の SCC 分割、隣接表の構築、
  索引の内部操作、番号による辺の分類と抽出、入力ビットの初期化、
  結果の取り出しは数えていない。Rust の反復版の Kosaraju 法は
  [個別探索との比較](../../crates/yu-core/src/recursive/branch/infer/tests.rs)で検査し、
  Rust 自体は形式検証していない。
  [WordControl.end_to_end](WordControl.lean) は同じ推論結果を
  [制御ブロック](ControlCode.lean)から使う。対象はスカラーセルの定数、読み書き、
  二項演算、許可された単引数関数の呼び出し、条件分岐、ラベル付き脱出と反復である。
  閉じたブロックの正常終了が与えられると、配列上の実行で全セルの値が一致する。
  制御命令数の上限はコード長に、各ステップで次のアドレスから戻った距離
  `max(0, pc + 1 − 移動先)` を合計して足した値である。関数呼び出しは一命令として数える。
  静的な反復回数の上限や任意のプログラムの停止性を仮定しない。
  [CLI との照合](../RunWords.lean)では整数の境界値と二重ループを扱う。
  ソースからこの制御ブロックへの変換、Rust の平坦な命令列の再配置と
  実行器自体の正しさはこの定理の範囲外である。
- [Prelude::compile_consumer](../../crates/yu-core/src/effect/nominal/syntax/branch.rs) は、
  単引数の enum 関数を一度推論して複数の型で呼べる。
  [Consumer.Definition.end_to_end](UnionConsumerProgram.lean) は各腕の関数番号と
  タグ表から始め、型引数ごとの主型、実行時検査、命令列の実行をつなぐ。
  [照合](../RunConsumers.lean) はすべての基本型の部分集合の組を使う。この VM は `int`、`rat`、`float`、`bool`、`str` を扱う。[数値の順序](Primitive.lean)は[入口の公開型](UnionPrimitiveView.lean)に反映する。[単引数のスカラー式](UnionNumericProgram.lean)では SCC ごとに数値演算の精度も選ぶ。enum と handler を含む統合定理では精度を入力に含む。
- [リストそのものを返すプログラム](../../crates/yu-core/src/effect/nominal/syntax/list.rs) は別の入口である。
  [空リストと要素の追加](UnionOpenSpine.lean) は任意の型名に対して、末尾から一つの中心を引き継ぐ。
  [宣言から得る不変性](UnionOpenVariance.lean) と [構築位置の変換](UnionOpenBoundary.lean) は、
  それぞれ[開いた型名の呼び出し](UnionOpenCall.lean) に接続されている。
  [Weak.end_to_end](WeakProgram.lean) は一般化した `[]` と計算済みのリストを区別し、
  解決済みの単引数呼び出し、別名、具体型の注釈を含む宣言列の型付けと単相の命令列を結ぶ。
  [Rust の入口](../../crates/yu-core/src/effect/nominal/syntax/list/file.rs) は変換本体を
  呼び出し側から受け取る。[照合](../RunLists.lean) はソースを構文解析して生成した命令と実行結果を比べる。
  任意の式の弱い中心の割り当て、注釈と変換を含むリストの一般の VM やネイティブ実行系への統合は残る。
- `syntax` feature では [prelude](../../lib/std/prelude.yu) を構文木から読み、
  [run_enum](../../crates/yu-core/examples/run_enum.rs) は名前付き enum の構築と一つの
  `case` を VM で実行する。`opt` と `result` の constructor は公開された glob から解決する。
- [run_dynamic](../../crates/yu-core/examples/run_dynamic.rs) は enum の引数を取る関数を
  [複数の呼び出しから単相化](CaseInstances.lean) し、実行時のタグで腕を選ぶ。
  返り値と異常終了のメッセージに引数を使える。
- [run_local](../../crates/yu-core/examples/run_local.rs) は局所参照一つ、別名、スカラーの更新と
  最後の読み出しを扱う。[定義の照合](../../crates/yu-core/src/effect/nominal/syntax/local.rs) には
  handler と構築関数の指定が必要である。[Lean の命令生成](FoldImage.lean) は解決済みの操作から始まる。
  [VM と Cranelift との比較](../RunLocal.lean) では同じ更新列から Yulang のソースも構成する。
  [異常終了](Fatal.lean) は独自の field のコールバック呼び出し列とリストリテラルへの整数添字で
  [検査する](../../crates/yu-core/tests/fatal.rs)。
  [list の Index 実装](../../lib/std/list.yu) はビルド時に [専用の変換](../../crates/yu-core/build/index.rs)
  で Rust の分岐にする。任意の `.yu` を推論・実行する入口はない。
- [effect::Instr::run](../../crates/yu-core/src/effect/vm.rs) は、[Lean が検査・出力した命令](EffectMachineCompile.lean) で
  浅い handler と case を実行する。真偽値を渡し自然数を受け取る操作について、衛生性の印の照合、
  guard の中断と転送、[不変の配列](EffectStackDeck.lean) を共有した複数回の再開に対応する。
- [外側の handler](../../crates/yu-core/src/effect/arm.rs) は純粋な関数群の入口をまとめて検査し、
  真偽値または整数の関数を呼び、結果に応じた自然数で再開する。関数群は Cranelift でも実行できる。
  [探索](Logic.md) は継続を保存して解を一つずつ返す。対応する Yulang の高階関数の例は構文確認まで。
- [Call::compile](../../crates/yu-core/src/effect/call.rs) は、継続を捕捉した単引数関数を返す
  handler と入れ子の値渡しの呼び出しを扱う。[型推論と命令生成](EscapeCall.lean) と
  [実行](EscapeCompile.lean) の入力を共有する。印、名前、内側の許可は解決済みとする。

## 仕様と実装の差

| 仕様 | Lean にある判断や計算の例 | Rust で未実装、または単相化まで届かない部分 |
| --- | --- | --- |
| [§1](../../spec/01-lexical.md)・[§2](../../spec/02-declarations.md) | [呼び出し側の impl 可視性](../Yulang/RoleVisibility.lean) | モジュールをまたぐ名前解決、一般の演算子定義と優先順位を含む式の型付け、`mod`・`use`・companion・可視性を反映した環境、ファイル間の初期化順 |
| [§3.1–2](../../spec/03-expressions.md) | [literal](../Yulang/LiteralValues.lean)、[Fold](../Yulang/FoldTraversal.lean) | 文字列の入口はタグ付き VM で実行する。文字列のネイティブコード生成、浮動小数点の演算と実行、文字、タプル、一般のリスト、spread、Index 辞書の選択、修飾した dot の展開 |
| §3.3–5、§3.9 | [引数の判定](EffectArgsCall.lean)、[既定値](EffectArgsDefault.lean)、[部分適用](EffectArgsApply.lean)、[評価順](EffectArgsEval.lean)、[保留後の再検査](EffectArgsResume.lean) | スクリプトでは形が既知の引数をまとめてカリー化された関数に渡す。一般のラムダ、クロージャ、パイプ、未知の形を保留して再検査する処理の統合、Rust の部分適用と Lean の対応は未検証 |
| §3.6–8・[§3b](../../spec/03b-patterns.md) | [case と catch](EffectCasePrincipal.lean)、[開いた variant](EffectOpenSolve.lean)、[pattern の束縛](../Yulang/ScopedCasePatterns.lean) | スカラーの `case` は [整数範囲](UnionIntegerCase.lean) と真偽値のパターン、名前、ガード、[選択と別名](PatternChoice.lean) を扱う。handler 用の命令では tag、真偽値、束縛、or、guard、操作の転送を実行できる。真偽値の分岐を超える条件式、同じ tag の payload の合流と網羅性の推論、分割代入、pattern default、外側の変数を使う handler と再帰群の統合は未接続 |
| [§3c](../../spec/03c-control.md) | [ループの有限実行](../Yulang/LoopEffects.lean)、[反復と脱出のコード生成](ControlCode.lean)、[状態の区間](EffectStorage.lean)、[読み出しと再開](ShallowFold.lean) | [スクリプト](../../examples/README.md) では整数範囲、静的に決まる label と局所変数、[スカラーの `case` の再帰](UnionAgain.lean) を扱う。一般の `Fold`、`labeled` の型推論と cast、`catch` の `again`、一般の `sub` と `do`、参照を渡す関数と外部の effect は未接続 |
| [§4.1–6](../../spec/04-types.md) | [正則な型](../Yulang/RegularSchemeInference.lean)、[型構築子](IntervalNamedSolver.lean)、[rank 2](IntervalRankTwoUse.lean) | [有限木の区間](../../crates/yu-core/src/interval.rs) は変数、any、[数値の順序を持つ基本型](IntervalNumeric.lean)、単一 field、矢印。基本型の集合と空集合を超える union・intersection、再帰型、多引数の構築子、record 合成と省略可能 field、複合 payload を持つ enum、構文木と[親を推論する Rust のグラフ](../../crates/yu-core/src/recursive/branch/shape.rs)の形式的な対応、任意の struct の構築、多相 field と一般の式・辞書との接続が残る |
| §4.7–8 | [入れ子の let](IntervalLetContext.lean)、[SCC 再分割](IntervalOnlineSolver.lean)、[多相再帰の抽象引数の消去](ScriptPoly.lean) | 関数群の一般化とスカラーの単相束縛はある。一般の値制限、弱多相、計算値の循環検査、型引数の内部表現を必要とする多相再帰のコード生成が残る |
| [§5.1–5](../../spec/05-effects.md) | [親と出現](EffectOpen.lean)、[起動と衛生性](EffectActivation.lean)、[多相操作](EffectTwiceSolver.lean)、[一般化前の行検査](EffectBlock.lean) | `act` 署名補完、operation ごとの多相性と辞書、行の推論と許可、通常関数の起動時の変換、任意の引数と応答の表現、呼び出し元の局所変数を参照する継続、再帰ごとに増えるフレームの動的な捕捉 |
| **§5.8・[§6.4](../../spec/06-roles.md)** | [三段の選択](EffectMethodExact.lean)、[明示呼び出しとの一致](EffectMethodCall.lean)、[再帰中の選択と一般化](EffectMethodScc.lean) | [行を使う探索と参照の固定](../../crates/yu-core/src/method/feedback.rs)、[一引数の再帰群の型検査](../../crates/yu-core/src/recursive/effects.rs) は、先行する段の候補と行制約が入力。閉じた計算と固定の継続を含む呼び出しでは、値と行をともに推論し、選択した handler を命令にする。再帰中の選択が値と行に与える影響の統合、混在する role・field 制約の解決は未接続 |
| §5.6–7、§5.9・[§8](../../spec/08-errors-std.md) | [error の変換](../Yulang/ErrorEffects.lean)、[junction の短絡](../Yulang/JunctionEffects.lean)、[行による挿入とド・モルガンの法則](EffectCondition.lean)、[選択のスタック](ConditionStack.lean) | `act` の copy と private helper の参照の付け替え、`error` 宣言からの生成、`from`・`wrap`・`up`、一般の effect 行に基づく Rust の handler 挿入 |
| [§6.1–3](../../spec/06-roles.md) | [共有変数による需要の併合と同じ入力の前提](RoleDemand.lean)、[署名と関連型](IntervalRoleSolver.lean)、[再帰する where](IntervalWhereSolver.lean)、[辞書](IntervalImplDictionary.lean) | ファイル先頭の role・impl、単一の関連型とその既定値、同じ入力の前提を扱う。複数入力・出力の[併合](RoleDemandGraph.lean)は変数番号を受け取り、`Returns.Program.end_to_end` で SCC ごとに入力と関連型の制約を区間推論に渡す。併合で分かった入力・出力の等式は同じ SCC の他の入力の判定に使う。ソースからの一般の需要生成と外部の等式解決との反復、メソッド本体の既定値、モジュールをまたぐ可視性、残余 where の一般化、辞書生成と呼び出し側での選択が残る。任意の再帰規則への停止性の拡張は別途検証が必要 |
| §6.4–5 | [union と変換境界](../Yulang/Methods.lean)、[有限な cast 探索](../Yulang/CastGraph.lean) | union 内で選んだ所有型への変換、`ref _ int` などに特化した method の解決、ユーザー定義の純粋な cast と高階 wrapper、期待型に応じた挿入 |
| [§7](../../spec/07-display.md) | [制約付きの報告](IntervalReport.lean) | 変数の共有、残余制約、保護された行、弱多相、再帰、非公開名の扱いを保つ公開型表示と診断 |
| [§9](../../spec/09-parser-dsl.md) | 構文の受理はパーサ側 | `rule`・短縮形の型付け、capture、全体照合と prefix 実行。§9.5 には最短反復、途中の `..`、二種類の複数項目の制限もある |
| [§10](../../spec/10-inference-core.md)・単相化 | [再帰群と呼び出し側](EffectLinkRecSource.lean)、[スカラー用コンパイラ](ScalarCompact.lean)、[出力サイズ](IntervalPairOutputSize.lean) | 共通の入力に対する全機能の健全性・完全性、全段階の費用上限、辞書・クロージャ・handler を含むコード生成と評価の一致、Rust 実装の形式的対応 |

## 接続の依存関係

1. dot の位置ごとに、値の下界と、保護・解除・捕捉を反映した残余行を同じ式から生成する。
   選択で増えた呼び出し辺が別の未解決箇所へ影響する場合、SCC を再計算してから一般化する。
2. 選択先の型、行、必要な辞書を呼び出し側の制約へ渡す。一般化の前に確定した参照を保存し、
   具体化で受け取る辞書と区別する。ここで既定値や引数に由来する effect も同じ行に入る。
3. handler からスカラー関数への呼び出しを、関数値の受け渡しや継続を含むデータへ広げる必要がある。
   構文木からの変換の検証と合わせて、同じ入力から型判断と実行までたどれることを確認する。

## 接続を見分ける例

1. 同じ effect に属する二つの operation に対して `.list` の候補は一つ。判定時に異なる二つの親が同名の method を持てば曖昧となる。先の回で固定した選択は変えない。保護された出現だけの親や処理済みの親は数えない。
2. `my f {x = 0} y = x + y` で `f(2)`、`f({x: 1,})` の部分適用、`f()` を区別する。既定値が effect を起こす場合は評価回数と残余行も調べる。
3. `ask::choose true` だけを処理する arm では `false` の要求と継続が外へ渡る。再開後に起きた同じ操作も、自動では同じ handler に戻らない。
4. 一般化した `x.size` が role を選んだ場合、同名 field を持つ値を渡しても選択を変えない。利用側の impl がなければ拒否する。

各例で必要なのは、元の式からの選択・型・行と、生成した命令列の実行を同じ入力で検査することである。
選択だけ、または解決済みの式の評価だけを検査した場合は、その範囲を区別する。

## 構造体に付ける impl

[IntervalImplAttached](IntervalImplAttached.lean) の `Program.attached_exact` は、
外側の型と明示したキーの型を順に受け取り、関連型を返す method を扱う。
辞書の解決成功を、宣言の妥当性、辞書の導出、入力からの一意な選択、
関連型に従って型付けされた本体の存在と結び付ける。
`Projection.check_exact` は型引数を代入する前にフィールドの型と関連型の定義を比較する。
`Projection.read` は、解決と検査に成功し、受け手の各スロットが代入後の型を満たすとき、
選んだスロットの値が辞書の返す関連型を満たすことを示す。
構文から辞書への変換、任意の本体とスロット読み出しの等価性、Rust の索引の構築は範囲外。

## スクリプトの順序と中断

[UnionScriptJoin](UnionScriptJoin.lean) の `ScriptJoin.demand` は、分岐結果の
union が要求を満たすことと、両腕の型がそれぞれ要求を満たすことが同値だと示す。
`live` は条件と選択側のスロットの値が分かれば、他方のスロットの値を仮定せずに
結果を決められることを示す。

[ConditionStack](ConditionStack.lean) の `Stack.equivalence` は一つの条件について、
捕捉対象の三操作と通常の戻りだけからなる整礎な計算木で、保留中の選択を積む
機械の結果と `wrap` の結果が一致することを示す。`Stack.all_any` は任意の二つの
有限リストと比較関数を扱う。`Backup.snapshot` は区間内の最初の書き換え時だけ
旧値を記録すれば、その区間の値を復元でき、区間外の変更は残ることを示す。
`Delimiters.resume` は条件内で積んだ handler がスタックの先頭に連続し、
境界で区別できるとき、その部分だけを再開先の上に戻せることを示す。
これらは Rust の構文からの変換や、ジャンプを含む VM 全体の正しさまでは含まない。

[UnionScript](UnionScript.lean) の `Returns.Cells.script` は、コンパイルに成功して
指定の入口があるとき、各初期化が成功した時点の値の列と最終結果が、元の式と
単相化後のファイルで任意の実行予算について一致することを示す。
`trace_prefix` はこの列が初期化順の先頭部分であることを示す。中断した式は含まない。
`erase_trace` により観測を捨てると従来の `startup` に戻る。
[UnionObserve](UnionObserve.lean) の `compiled_observe` は、任意の状態と
更新関数について、VM が成功のたびに状態を更新した結果が、元の式の観測列を
先頭から畳み込んだ結果と一致することを示す。`count` は更新回数の上界を
初期化の件数で与える。個々の式の評価や更新自体のコストを含まない。
対象は `Heads.Source` からの変換で、構文の展開、値の表示形式とホストの入出力は範囲外。

## 分岐結果のリスト

[ScriptList](ScriptList.lean) の `all_paths` は任意の要素型と有限な effect trace に対し、
分岐結果のリストをチャンクの木として結合し、最後に展開した結果が
[Logic.collect](LogicSplit.lean) と一致することを示す。選択と失敗以外の要求と
各応答後の継続も比較する。`center` は連結したリストを一つの不変な中心で型付け
する条件を、両側がその中心で型付けできることに帰着する。
`Chunk.linear` は要素数が正なら、展開で訪れる頂点数が要素数の2倍未満であることを示す。
`Chunk.seek_exact` は添字を使った直接の読み出しと展開後の読み出しが一致し、
訪問数が木の高さ以下になることを示す。高さが対数になる保証はない。
解の個数自体、探索全体の計算量、Rust のカーソル、キャッシュや参照カウント、ソースの
型推論から VM への変換は含まない。

[ScriptCollect](ScriptCollect.lean) は、二択と失敗の二つの操作を扱う
[標準の `nondet::list`](../../lib/std/control/nondet.yu) の再帰に対し、
上のチャンクによる実行と [行の求解](ScriptRowPermissions.lean) を結ぶ。
通常終了では単要素リスト、失敗では空リストを返す。選択の腕では裸の継続を
二度再開し、各々に handler を掛け直してから結果を連結する。`table` を
[腕の制約生成](ScriptRowClauses.lean)に渡し、二つの再開から計算引数へ、
再帰の戻りから選択の腕へ辺を加える。推論した行は各利用時に任意の符号付き行で
具体化できる。

`residual` はこれが許可された二つの生の操作だけを引いた行になることを示す。
`open_tail` は同じ親を許可したとき、開いた残りの行に同じ操作が含まれていても
捕捉可能な出現だけが消えることを示す。`shielded` は保護された要求が残ることを示す。
`sound` はこの行と全要素の型を同時に保証する。`exact` は入力の値型が空でないとき、
許された全ての trace に対して結果の行と要素型の上界が正しいことと、推論した行と
入力の値型がそれぞれの上界に収まることの同値である。対象は上記の制約表と
`Trace` で表せる計算に限る。Yulang の構文からこの表を生成する部分、任意の
再帰的な腕、Rust の実行器との対応は含まない。

[ScriptListFlow](ScriptListFlow.lean) は同じ表にリストの形と要素の制約を加える。
`forced` は独立した根拠から辺を両向きに辿って到達できる位置と、全ての解で
リストになる位置の一致を示す。`append_forced` は呼び出し例を仮定せずに、
通常終了の腕から再帰的な連結の形を決める。`append_interval` は左右に共通する
型引数が存在することと、下界の和が上界の交わりに収まることの同値を示す。
`fixed_append` では両側が確定していれば同じ型のときに限り連結できる。
`invariant` と `projection` は
中心の制約を消去し、`execution` は上記の `exact` と同じ条件で行と要素の
制約を実行に結ぶ。`unique_tail` は同じ親の二操作について、任意の入力行から
見えている二操作だけを除くという条件が [§7.3](../../spec/07-display.md) の
`[nd, 'r]` の残りの行を一意に定めることを示す。`empty_tail` は残りが空になる
必要十分条件を示す。Rust の構文からの変換と表示器の正しさは対象外である。

[ScriptListIndex](ScriptListIndex.lean) の `read_exact` は、リスト用の
`Index` が選ばれた後の読み出しを扱う。全ての許された受け手と整数の添字で
結果の上界が成立する必要十分条件は、通常終了の上界が要素型を含み、行の上界が
両方の評価の行を含むことである。受け手が先に異常終了すれば添字は評価されない。
負の添字と範囲外は [Fatal](Fatal.lean) の回復不能な失敗に従う。
一般の role の選択、Rust のリスト表現との対応は含まない。

[ScriptIndexRole](ScriptIndexRole.lean) は、二つの関数から受け手と添字を
得る式について、値と行の包含グラフを検査する。`Report.reopen` は検査済みの
グラフと任意の候補集合に対し、解が存在する条件を、受け手・添字の二つの
入力制約と関連型の出力制約に帰着する。候補の存在や一意性は仮定しない。
`Report.flow` は部分適用時にどちらの行も要求されず、最終段で両方の符号付き行が
合流することを示す。`Report.list` は list の実装を選んだ場合に、この制約と
`read_exact` の実行上界を結ぶ。

[ScriptAttachedRole](ScriptAttachedRole.lean) の `Index.Report.call_exact` は、
検査済みの包含グラフと、受け手とキーを入力に、関連型を出力に持つ method を扱う。
指定した辞書で呼び出せる必要十分条件を、宣言の妥当性、入力だけによる実装の
一意な選択と辞書の導出、二入力の型制約、関連型と本体の型制約、二つの計算の
行の合流に分ける。各入力の上界は選んだ型の単集合である。`read_field` は
さらに、フィールドの射影が検査に通り、実際の値が宣言に適合するという条件で、
読み出した値が結果の上界を満たすことを示す。

[Rust の検査](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/index_role.rs)
では `(f()).pick (g())`、多相関数を介した呼び出し、子モジュールでの定義について、
具体的な使用例を加える前後でグラフが変わらないことと、二つのキーでの実行結果
`(7, false)` を調べる。`AttachedChecks.field0` から `field2` は出力した各グラフを
Lean で検査し、上記の仮定のもとで `read_field` を適用する。Rust が構文から
正しいグラフを生成することや、選んだ辞書がこの仮定を満たすことは未証明である。

[ScriptMethodBody](ScriptMethodBody.lean) の `MethodBody.exact_check` は、
一つの抽象型にどの型を代入しても制約が解けること、どの閉じた値の割当てでも
結果がその抽象型に収まること、本体から出る全ての操作が宣言の上界に収まることを
検査する。`row_exact` は辞書から受け取る行が最終段だけに届くことを示す。
`registered` は解決した実装の番号で行を引く。`invoke` は本体の実行が
検査した制約を満たすという仮定のもとで、受け手、キー、本体を順に評価した結果の
値と行を保証する。Rust の二つの呼び出し方から生成する `MethodChecks.call0` と
`call1` はこの仮定を残している。

`MethodPermission.exact_check` は、有限の親の列に関連行を加える署名を対象とする。
将来の辞書も含め全ての代入で捕捉判定が不変となる必要十分条件は、
反変の位置に関連行が一つも現れないことである。
[ScriptMethodPermission](ScriptMethodPermission.lean) の `total` と `exact_tree` は
この判定を署名の構文木に結ぶ。矢印の入力に入るたびに分散を反転し、
矢印の直前に置いた行も入力側として数える。スタックによる検査はノード数以内の
手順で判定を返す。子を逆順に訪問しても、記述順の全ての位置に対する検査と
結論が一致する。
[Rust の照合](../../crates/yu-core/src/effect/nominal/syntax/roles/certificate.rs)
では、関連行が二重、三重の反変位置にある場合を含む署名 12 件から、
子の並びと行内の名前を保った木を出力する。Lean 側で分散を計算し直し、
Rust が返す捕捉許可の判定と照合する。構文解析と名前から番号への変換、
署名の値型や辞書の可解性はこの定理の対象外である。

[ScriptMethodRecursion](ScriptMethodRecursion.lean) の `sound` は、選択済みの
全メソッドの本体が互いの署名を使った局所検査を満たすとき、どの有限の深さで
実行を観測しても、送出済みの要求と返った値が署名の上界に収まることを示す。
末尾呼び出し、戻り先のある呼び出し、相互再帰を扱う。`run_prefix` は観測を
深くしても既に見えた要求と全ての再開先を保つ。`stable` は打ち切りのない
観測の不変性を示す。一般の停止性は主張しない。`invoke` は `Index.Report` の
辞書選択と接続し、引数を順に評価する。選択結果と本体の入出力及び行との
対応は仮定に残る。`Frame.agree` は新規フレームと末尾ジャンプの実引数の一致、
`Frame.skip_self` は同じセルへの書き戻しを末尾ジャンプで省けることを示す。

[ScriptRecursiveMember](ScriptRecursiveMember.lean) の `checked` は整数の
フィールド一つ、整数のキーと結果、単位を渡して自然数を受け取る操作を扱う。
呼び出し先の存在と行の包含を有限表で検査し、上の局所検査を導く。
`sum_trace` は、引数を一ずつ減らしてゼロで操作を送り、戻りに各引数を加える
本体の実行を、任意の自然数の引数とそれを超える観測深さで決定する。
`sum_replay` は同じ継続を二度再開した結果、`sum_forward` は保護された要求を
転送した後の継続まで含む等式である。

[Rust の照合](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/recursive.rs)
は本体と辞書から作った表、VM の引数転送、実行結果を四例で出力する。
生成した `RecursiveChecks.all_replays` と `all_forwarded` は四例目の表に
上の等式を適用する。Rust の構文木から表への変換の正しさ、任意の VM 命令列と
Lean の実行との等価性は未証明である。

[ScriptPrerequisites](ScriptPrerequisites.lean) は [§6.3](../../spec/06-roles.md)
の `where` の導出木に関連行を結び付ける。対象は
[IntervalWhereResolve](IntervalWhereResolve.lean) の有限の入力型と、
操作列または子の一つの関連行を指定する表である。`descend` は導出木の
各子で入力の大きさが減ることを示す。`project_exact` と `query_exact` は
その大きさから定まる深さでの探索と、同一の辞書による値と行の導出の同値を示す。
`query_unique` は二つの導出の辞書、値の型、操作列が全て等しいことを示す。
`delegate` は親の全条件が成立し、値と行が共に指定された子の出力であるとき、
同じ環境でその子を解決しても同じ答えになることを示す。`handle` は選んだ辞書と
再帰本体の契約との対応、戻り値の腕と操作の腕の上界を仮定し、浅い handler の
結果の行に、未捕捉の操作と各腕の行を含めれば十分であることを示す。

[ScriptPremiseInputs](ScriptPremiseInputs.lean) はスクリプトの構造体の型引数を
宣言順の積にする。子の入力が受け手のパラメータと、primitive またはもう一つの
パラメータである場合を扱う。`universal_iff` は範囲内の異なる位置を使う検査と、
任意の有限の代入後に子の入力が真に小さくなることの同値を示す。`input_eq_iff` は
二つの子の入力が全ての代入で一致する条件を role と両入力の一致に帰着する。

[ScriptSiblingEvidence](ScriptSiblingEvidence.lean) の `shared_exact` と
`same_answer` は子の関連型の等式が成立するには両方の答えが存在し、一致する
必要があることを示す。`redirect` は二つの代表の等式を残したまま一方へ検査を
集めても、欠けた出力による失敗を含めて `Rule.produce` の結果が変わらないことを示す。
`siblings` は親の導出から二つの子の要求と、それぞれの行を取り出す。親は一方から
値の型、もう一方から行を読む。`column_exact` と `column_independent` は、
同じ引数に寄与する primitive の下界の和が単一の primitive で表せる条件と、
その答えが出現順によらないことを示す。

[ScriptRowEquations](ScriptRowEquations.lean) は各条件の関連行の等式を扱う。
等式の両辺は子の出力または閉じた操作集合である。`RowEq.check_exact` と
`query_exact` は、名前なしの入力から得た導出木の全節点で等式が成立し、同じ辞書から
値と行を読めることと、有限の検査の成功が同値であることを示す。呼ばれない子も検査する。
`redirect` は等しい行の一方への付け替え、`substitute` は操作の順序や重複によらず
同じ出現を許すことを示す。`handle` は条件を満たした辞書に対して
`Prerequisites.handle` の仮定と結論を引き継ぐ。行の共有は捕捉許可を共有しない。

[Rust の照合](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/prerequisites.rs)
では九つのプログラムから実装表と解決済みの要求十件を出力する。
各要求の型と行を一組として Lean で再計算し、末端の実装を除くと同じ検査に
通らないことも確かめる。共有する子の答えを一方だけ変えた表では解がなく、
その等式を除くと元の組が再び得られる。`nestedRows` と `unusedRow` は、
親の出力に採用されなかった行だけを変更し、関連行の検査を省くと誤って通る
二つの表を検査する。

[ScriptDictionaryDispatch](ScriptDictionaryDispatch.lean) は各実装が一つの
method と関連行を持つ場合に、検査済みの委譲と整数の本体をたどる。
`Dispatch.select_exact` は導出木の子と受け手の field を別々の位置で指定する。
`exact` は行の等式、値の型、行の射影、本体の選択と検査を合わせた
判断と計算の同値を示す。`sound` は任意の整数引数、観測の深さ、二つの自然数の
応答について、浅い再開後の出現が同じ辞書の行に収まることを示す。
`observed` は結果を返した計算にその判断の導出を与える。
`dispatch5` と `dispatch7` は Rust が記録した条件、行、委譲の位置、末端の
整数式を使う。両方とも最初の条件から行を取り、二番目の条件から method を選ぶ。
受け手の二つの値を 0 と 7 とし、4 と 5 で再開した和は、選んだ field に応じて
VM が返した 23 と 9 に一致する。`dispatch8` では委譲ごとに別の field から
キーを読むため、最初の引数 1 は 3、次に 5 に置き換わる。結果は 33 になる。
三例とも特殊化時に記録した整数リテラルと構造体から受け手、キー、辞書の入力型を
作り、型推論が別に記録した要求と突き合わせる。再開の式と観測の深さは例で与える。

[ScriptReceiverJoin](ScriptReceiverJoin.lean) の `column` は二つの枝ごとに得た
primitive の上界を併合した結果と、全出現から一度に求めた上界の一致を示す。
`exact` は同じ宣言順に並べた整数と積の受け手について、合流に成功する条件と結果を
形の一致と選んだ枝の値で特徴付ける。`dispatch` はこの結果から辞書の選択を導く。
`Tag.equal` は両方の実行時表現が同じ既知の型のときに限り、その表現を使えることを示す。
`Tag.column` は各枝の上界が決まっているとき、表現が異なっても辞書の選択に使う
上界が列全体の上界と一致することを示す。

[ScriptReceiverPort](ScriptReceiverPort.lean) は shallow handler の戻り値を
整数の定数、レジスタの読み出し、入れ子の積で表す。`packed` は保存先を
[ScriptEscape](ScriptEscape.lean) の closure に対応付ける。`transfer` は、
表に選んだタグがあり、各読み出しの変換先が元のレジスタを指すなら、
復元した受け手が保存前の値と等しいことを示す。複数の field が同じ位置を参照してよい。
`dispatch` は復元後に選んだ辞書と保存前の値に対する導出を対応付ける。
`handler` は通常終了と捕捉の各腕が指定した辞書を選べる値を返し、
残余行を守るという仮定のもとで、転送とその後の method 実行を合わせた行の上界を示す。
捕捉した腕が受け取るのは裸の継続である。

`PrerequisiteChecks.Normal` と `Caught` では、同じ二段の委譲に対して
Rust が記録した保存前と保存後の式、`Pack` の配置、`Open` の転送先、
辞書を呼ぶ直前の各 field の分岐式を照合する。`restoredJoin` はこの二例の
各配置について任意の整数のレジスタ値を扱う。`vm` は実際の入力で公開した操作と
VM の出力（通常終了は 41、捕捉時は 33）を検査し、`evidence` は選んだ受け手が
辞書の条件を満たすことを導く。どちらの腕が実行されるかは、分岐のない二例の
action の命令から Rust 側で求める。再帰的な再設置の全配置、
Rust のソースから表への変換や VM 全命令との対応、構築時の入れ子の数値変換、
開いた条件の一般化の完全性は未証明である。

[ScriptDictionaryRows](ScriptDictionaryRows.lean) は一つの関連行を参照する
空でない有限個の呼び出しと、操作を差し引く辺を含むグラフを扱う。
`Report.principal` は全ての出現を同時に覆う解の存在と、出力行の包含を結ぶ。
`compression_iff` は、全ての符号付き入力行で同じ結果になる差し引き集合が、
各経路の集合の共通部分に限られることを示す。
`execution` は一致時に定数を返して再開しない腕について、入力行を満たす任意の
本体を順に実行したときの上界と解の存在の同値を示す。`drive_safe` は各呼び出しを
状態付きの shallow handler で包む。腕から新たな操作を出さない範囲で、
継続の再開、状態を変える再設置、複数回の再開を扱う。`handlers` は自然数を値と
状態に使い、検査を通る全ての腕と本体に対して安全な上界であることと、グラフに
その上界を満たす解が存在することの同値を示す。特定の腕が毎回その上界に
達するという主張は含まない。

[ScriptArmRows](ScriptArmRows.lean) の `Decl.least` は、外側の handler を
[ScriptStateSource](ScriptStateSource.lean) の一つの宣言に固定する。
腕には加算、操作の送出、裸の再開、状態を渡し直す再設置を組み合わせられる。
入力行を満たす全ての整礎な実行木に対する最小上界 `live` は、入力行の残りと、
実際に腕に入れる場合の腕からの送出の和である。
`precise` は腕に現れる送出とグラフの局所行の一致を検査し、
捕捉が許可され、裸の再開がない場合に、対象の操作が入力行から引かれることを検査する。
必要性には、同じ操作を二回続けて要求する実行木を使う。
一回目を捕まえた腕に裸の再開があれば、二回目の要求がその腕の外に出る。
`upper` は静的な行が常にこの最小上界を含むことを、`active` は腕に入れる
入力行では両者が一致することを示す。`shared_live` は別名による入力行の共有も扱う。

`DictionaryRows.Report.joint` は複数の呼び出しの結果を純粋な関数で一つの
自然数にまとめ、全体を上記の固定した handler で包む。
一つの中間解から計算した `live` が指定の上界に収まることと、許された全ての
内側の腕と本体に対して実行結果がその上界を満たすことが同値である。
[Rust の検査](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/dictionary.rs)
は `ask::get` を左だけで捕捉する場合、右だけ、両方、どちらも捕捉しない場合の順にグラフを出力する。
Lean の計算結果は順に `[23, 7]`、`[7, 23]`、`[23, 23]`、`[7, 7]` となる。
外側に `other::read()` を送り二回再設置する腕を置くと、順に `14`、`14`、
`2`、`41` となる。どちらも VM の値と照合する。
両方で捕まえた場合、静的な行に残る `other` が実行時には出ないことを
`DictionaryChecks.quiet` が示す。`StateChecks.shield` は保護された要求だけでは
腕が起動しない場合を扱う。Rust の構文からの抽出全体、内側の腕による新たな送出、
任意の分岐や発散を含む腕への一般化は未証明である。

[ScriptIndexResume](ScriptIndexResume.lean) の `Report.twoShot` は、読み出しを
囲む shallow handler が `k 0 + k 1` を返す場合を扱う。受け手と添字の計算が
許された行を満たす全ての場合に、結果の上界が成立する必要十分条件を示す。
通常の要素を含み、対象の操作が行にある場合は任意の二要素の和も含む。
再開先から同じ操作が再び外へ出るため、出力行は両方の入力行を含む必要がある。
値のモデルは自然数で、固定幅整数のオーバーフローは含まない。

[Rust からの照合](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/index_role.rs)
では、`(f())[g()]`、`(f()).index (g())`、別の関数で添字を取る式の三通りで、
呼び出しを加える前後のグラフが等しいことを調べる。各グラフで上の定理を適用し、
受け手と添字を取り違えたものと、部分適用の行を最終行に置き換えたものを拒否する。
リスト `[7,9]` の添字を一度要求したときの `16` と、再開先の二度目の要求に
外側が `1` と答えたときの `18` を、VM と Lean で照合する。構文からの抽出、
任意の `impl` の選択や VM の実装全体の正しさはこの検査の対象外である。

[ScriptCollectorCheck](ScriptCollectorCheck.lean) は、Rust の
[制約の出力](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate.rs)
を Lean で検査する。対象は計算引数が一つで独立した発生源のない行と、
引数からリストの要素に至る、具体型の制約を持たない値の包含辺である。
`rows_exact` は、検査を通った操作の除外集合が任意の符号付き入力行について
制約の全解に共通する結果と一致することを示す。`elements_exact` は値の辺の
充足可能性を要素型の包含に帰着する。`Report.execution` は同じ親の二操作を
捕捉する場合に、入力の値型が空でないという条件で、これらの制約と
[二択と失敗の実行](ScriptCollect.lean) に対する上界が同値であることを示す。

`Tree.run` は自然数、二択、失敗からなる任意の有限木について、成功した値を
左から順に重複も含めて返すことを示す。[照合](check.sh) は自作の再帰関数、
`nondet::list x`、`x.list` の各ソースを Rust で処理し、出力した制約と
捕捉結果を Lean のカーネルで再検査する。それぞれ四つの木で VM の返した
数列を `Tree.run` と照合する。除外集合、値の辺、捕捉を迂回する辺を変える
負の検査も含む。構文解析と制約抽出の正しさ、Rust が同じ木を両言語に出力する
こと、任意の命令列を VM が正しく実行することは証明していない。

[ScriptCollectorIndex](ScriptCollectorIndex.lean) はこの三つの収集器を
`our first(x:[nd] _)=(collect x)[0]` の形で包む。`Indexed.stages` は外側と
収集器の二回の許可・解除を通した計算を、同じ親の可視な二操作だけを処理する
探索に帰着する。結果が一つ見つかった後も、他の枝の要求は評価される。
`Indexed.handling` は `reject` の再開に値を要求しない `Once.Action` の下で、
推論した行と値の制約が実行の上界になるための必要十分条件を与える。
値型が空でも成立する。トレースの表現には使わない継続を埋める値が一つ必要になる。

[Rust 側の検査](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/indexed.rs)
は呼び出しのない宣言の制約を読み、各入力を加えても同じことを確認する。
添字のリテラルを評価する `Eval` と `Read` のレジスタ配置も抽出する。
`Indexed.Read.exact` はこの配置を検査し、任意の初期レジスタと符号付き行について、
リスト全体を平坦化せずに先頭を探す機械に上の同値を移す。各収集器で四つの木を
照合し、全て失敗した場合は範囲外の異常終了と照合する。異常終了の文面は
Rust 側で照合する。抽出処理、収集器の全命令、一般の添字式の変換は未証明である。

[ScriptEach](ScriptEach.lean) の `exact` は、通常終了または捕捉される
`return` の値が一つ以上あるとき、両者の合併と未捕捉の行が、有限の
トレースに対する `sub` の最小の上界になることを示す。同じ操作でも
保護された出現は残る。`forwarded` は、有限の自然数列を走査し、二択の
片方で `return`、最後に失敗する計算を上の木に帰着する。`run` は検査に
通った収集器がその列を順に返すことを示す。任意の `Fold` 実装が
この走査に従うことや無限の走査は対象に含まない。

[ScriptIteration](ScriptIteration.lean) は `(each xs).list` について、
引数の行に加えて走査自身が発生させた要求の出発点も検査する。
`Iteration.residual` は、局所の出現が結果に届かない場合に、局所の要求を
加える前後で制約の全解に共通する結果行が変わらないことを示す。
`Iteration.execution` はその行の分解と、`Fold` の要素からリストの要素までの
包含制約が上の走査に対して必要十分であることを示す。`Iteration.full`
は引数の評価も任意の整礎的なトレースとする。引数の値を自然数の有限列に
限定すると、結果行と要素型の上界を同時に満たすことが、すべての入力の
実行がその上界に収まることと同値になる。要素型が空でもよい。
Rust からの照合は計算引数に `[nondet]` を許した一つの定義、四つの列、
引数の評価中に二択を送る例について、VM の結果を含む。
どの変数に `Fold` を課すかの推論と、辞書の選択は証明の前提に残る。

[ScriptColumns](ScriptColumns.lean) は各タプルを固定個のフィールドで表し、
同じ長さのチャンク列をフィールドごとに持つ。`unpack` と `combine` は、
各列に分けた後で行を復元すると元のタプル列に戻り、列ごとの連結は行の順序と
重複を保つことを示す。`lookup` は任意の添字に対する各列の読み出しと、
行からの射影の一致を範囲外も含めて示す。`all_paths` は一つの探索で全列を作り、
他の要求を転送した場合の継続を含めて `Logic.collect` と同じ結果になることを示す。
フィールド数と要素の集合は任意。Rust のレジスター割り当てや文字列への表示は範囲外。
通常の実行器ではスカラーの組を対象にする。`--columns` では下記の探索木で
各解 `n` を `(n, 7)` として収集し、`each` と分割代入で両列を取り出す。
二つの列から計算した整数列、総和、探索中の書き込みを照合する。

[RunScriptLists](../RunScriptLists.lean) は葉を二つの異なる値または失敗とした
深さ2以下の全147通りの探索木から、Yulang の入力、解の列、出力順を生成する。
[照合器](../../crates/yu-core/examples/run_program/script_lists.rs) が通常の
スクリプトとして実行し、さらに解の列を `for` で集計した結果も検査する。
`--state` は同じ木を [ScriptHandlerState](ScriptHandlerState.lean) の
`run` と通常の実行器に渡す。根を 1 とし、左の枝には `2 * path`、右には
`2 * path + 1` を渡す。両方の再開から戻ると `100 + path` を出力し、
解に添えた経路、親の状態の復元、出力順を照合する。
`--state-pipe` は同じ期待値を使い、左右の再開を `k true | paths` と
`k false | paths` で先に部分適用する。左の再開から戻った後に、右の再開に
経路をパイプで渡す。どちらの書き方でも、計算は引数が揃った時点で始まる。
`--once` は [ScriptQueue](ScriptQueue.lean) の `once` による探索と
[標準ライブラリ](../../lib/std/control/nondet.yu)を同じ木で照合する。
外部への書き込みに毎回応答し、最初の解か解なしに至るまでの出力順を検査する。
深さ 2 では書き込みが最大 7 回なので、終了を含めて 8 回まで観測する。
`--msplit` を付けると、同じ木に [msplit.yu](../../examples/playground/msplit.yu)
の定義を適用する。最大4解と終了の観測を含む5回分について、各頂点の出力に加え、
解や終了を観測した位置に印を出して Lean の `Logic.msplit` の順序と照合する。
これは有限な入力による実装の検査である。

```sh
(cd lean && lake build Fresh.ScriptList Fresh.ScriptFair Fresh.ScriptBind Fresh.ScriptHandlerState Fresh.ScriptQueue --wfail)
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptLists.lean) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-lists
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptLists.lean --columns) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-lists
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptLists.lean --state) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-lists
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptLists.lean --state-pipe) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-lists
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptLists.lean --once) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-lists
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptLists.lean --msplit) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-lists
```

さらに `--interleave` は 1 と 2 からなる長さ 0〜3 の全15列と、開始値が異なる
二つの無限列を左右に選ぶ。各組について最初の7回の観測を
[ScriptFair](ScriptFair.lean) から計算する。解を生成した時点と呼び出し元が
解または終了を受け取った時点の出力も照合する。

[fair-bind.yu](../../examples/playground/fair-bind.yu) の `--bind` 照合は、
外側の有限列を同じ15通りから選ぶ。各値 1 と 2 から始める列はそれぞれ、
長さ 0〜2 の7通りと無限列1通りから選び、`Logic.bindRows` と比較する。
さらに外側も内側も無限列の3通りを [ScriptBind](ScriptBind.lean) の
`infinite` と比較する。全963通りで、先頭8回の観測、生成時と観測時の出力順、
解のリストと合計を検査する。

```sh
(cd lean && lake build Fresh.ScriptFair Fresh.ScriptList Fresh.ScriptBind --wfail)
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptLists.lean --interleave) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-fair
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptLists.lean --bind) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-bind
```

## 再帰の結果とレジスタの表現

[ScriptLayout](ScriptLayout.lean) はスカラーとリストのどちらかを格納する
レジスタについて、表現を固定する制約と表現の同一性を扱う。`complete` は
検査が成功することと、全制約を満たす表現の割り当てがあることの同値を示す。
`forced` はリストと判定したレジスタがどの解でもリストになることを示す。
制約で決まらない成分にはスカラーを割り当てる。`exact` はこの割り当てと
コピー、加算、分岐、表示に対する命令の選択を結び付ける。

`bound` は、リストの指定数に同一性の制約数の2倍を足した数が作業リストからの
取り出し回数の上界であり、さらにスカラーの指定数と命令の選択箇所数を足せば
その二つの走査も含められることを示す。Lean のリストの探索時間、ソースからの
制約生成、要素型と値制限の検査、VM での実行はこの定理の範囲外。

[ScriptLayoutRun](ScriptLayoutRun.lean) の `infer` は、これら4種の操作の列から
生成した制約について、命令の生成に成功することと、初期制約と全操作を満たす
割り当ての存在が同値であることを示す。`cost` は上の計数の増加を操作数の5倍
以下とする。`compiled` は、生成した命令列を対応する初期レジスタから実行すると、
スカラーと平らなリストで計算した全レジスタの結果が、スカラーと共有木を使う
実行の結果に対応することを示す。分岐の判定結果を与えた有限の操作列が対象で、
各入力に値があると仮定する。スカラーの加算と表示は共通の全域関数で与える。
呼び出しや継続からこの列を取り出す処理、未初期化の分岐、数値変換は含まない。

[ScriptLayoutReplay](ScriptLayoutReplay.lean) は、同じ関数の復帰処理を保存した
有限の呼び出し列に [ScriptCall](ScriptCall.lean) の `deliver` を適用する。
`infer` は戻り値の転送元と転送先の表現が等しいという条件を含めて判定する。
`compiled` は任意の有限回の再開で、各回の結果と最後のレジスタが平らなリストでの
計算と対応することを示す。各段で保存した局所領域を復元し、共有領域は前回の
実行から引き継ぐ。`budget` の上界は上の計数に転送の等式1本分の2を足したもの。
呼び出しの深さと再開回数は命令数にもこの静的な上界にも現れない。
同じ復帰処理を各段で使い、最内の呼び出しの結果、各段の判定結果、初期化済みの
退避領域と共有領域を与える。要求の探索、退避領域の切り出し、途中で別の要求を
発する経路、実行時の総コストは含まない。

[RunScriptLayout](../RunScriptLayout.lean) は、再帰の底で捕捉した継続を2回呼ぶ
プログラムを生成する。底で返す値は整数か長さ1のリスト、再帰の戻り値への
型注釈はなし、`int`、`list int` の3通り。深さは0から6までとし、
値をそのまま返す段を一つ選ぶか、すべての段で `v + v` を返す。
2種類の入力対を使い、336件で型の矛盾による拒否、表示順、最後のリストと総和を
[通常の実行器](../../crates/yu-core/examples/run_program/script_lists.rs) と比較する。
さらに `--shared` では各段で共有変数を2倍し、復元した深さを加える336件を調べる。
最後の値を結果のリストに追加する。期待値の計算には `Replay.replay` を使い、
継続を呼ぶ順番と深さを外部で与えている。

```sh
(cd lean && lake build Fresh.ScriptLayoutReplay --wfail)
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptLayout.lean) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-layout
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptLayout.lean --shared) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-layout
```

[ScriptListPort](ScriptListPort.lean) の `infer` は、リストの構築時に各要素を
目標の基本型にでき、同じ弱型変数に対する要求がすべて一致することと、
[UnionOpenList](UnionOpenList.lean) の `Weak.use` を満たす割り当ての存在が
同値であることを示す。空リストを一般化できる場合は使用ごとに別の中心を与える。
`empty_calls` は任意の要素型と任意の有限個の要求に対し、計算した空リストの
各束縛に一つの中心を割り当てると、同じ中心への要求がすべて一致する場合に
ちょうど解が存在することを示す。再帰する定義から各中心を抽出する処理は含まない。
`receives` は要素の型が下界に含まれ、基本型の変換が指定した表現を返す場合に
全要素がその表現になること、`forward` は同じ型での再転送で共有木を保つことを示す。
`replies` は複数の返答が `Replay.compiled` のリスト入力に必要な対応を満たすことを
示す。数値変換の丸め、操作の名前解決、Rust の全命令の検証は含まない。

`invariant` は確定した二つのリストの型引数の一致を検査する。
`spread` は `[..xs]` のように新たなリストを構築するとき、元の要素型が
目標の要素型の部分型であれば、かつそのときに限り、許されるすべての
入力リストの要素が目標に収まることを示す。

[ScriptListExchange](ScriptListExchange.lean) は、操作の引数、返答、通常終了を
それぞれ別の要素型のリストとする。対象は一つの操作を捕捉する handler で、
通常終了の値をそのまま返す。腕では任意の有限回の再開、再設置、外への送出を
順に行い、再開した計算の結果を連結する。転送された要求への返答は全称で扱う。

- `sound` は検査を通った行グラフの上界で、任意の符号付き入力行について
  すべての許された計算の出力行と要素型を保証する。`untouched` は対象の操作が
  見えない場合に、継続も含めて計算がそのまま残ることを示す。
- `exact` は転送された要求と、対象の操作が入力で見える場合の腕からの送出を
  合わせた行が実行上の最小の上界であることを示す。`principal` は、腕からの
  送出がないか、対象の操作が入力行で見える場合に、これが開いたグラフの
  最小解と一致することを示す。届かない腕からの送出は静的な行に残り得る。
- `activation` と `call` は、保護のない有限個のキーで具体化した結果を検査する。
  `call` は対象の操作が入力に含まれるとき、具体化した行が全実行を覆うための
  最小の行であることを示す。

[構文からの抽出](../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/state/exchange.rs)
と [Rust の検査](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/exchange.rs)
では、`list int` の8通りの腕について、許可、操作、送出、継続の再開、再設置を
読み、呼び出しを加える前後のグラフの一致を調べる。各例で Lean が具体化した
行と Rust の出力行を照合し、二度の要求に対する VM の結果も Lean の計算と照合する。
検査用の入力と外側の handler は固定している。構文の抽出器、整数表現全体、
任意のガードや VM の全命令の正しさはこの証明の範囲に含まない。

[ScriptCenters](ScriptCenters.lean) は、handler の各腕や値の転送で同じリストの
型引数を保つ必要がある位置を無向辺でつなぐ。`complete` はすべての型指定と
辺を満たす割り当てがある場合に限って探索が成功することを示す。`sound` は
返した割り当てが全制約を満たすこと、`least` は決めた型がすべての解で
必要になることを示す。型を指定していない連結成分は未確定のまま残す。
`bound` は、矛盾がある場合も含めた取り出し回数の上界を型指定数と辺数の
2倍の和とする。隣接リストの構築、検索、ソースからの辺の抽出は含まない。
[Rust の実装](../../crates/yu-core/src/effect/nominal/syntax/script/centers.rs) は
スカラーかリストかを確定した後で、リストの位置に限って探索する。

[RunScriptListPorts](../RunScriptListPorts.lean) は、5種類の基本型を使う
リストを送り、`list int` を返す操作を検査する。受け取った値と独立の
返答、継続への引き渡し、腕からの直接の返却、左右と条件を変えた4通りの
分岐に4組の整数を使う。各例の辺を与えて `ScriptCenters.solve` で
受理を判定し、140件について通常の実行器の診断、結果、出力順と照合する。
表示する `100` は要求より前の処理で、継続を複数回呼んでも1回だけ現れる。

```sh
(cd lean && lake build Fresh.ScriptCenters Fresh.ScriptListPort --wfail)
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptListPorts.lean) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-ports
```

## 通常関数を経由する操作の検査順

[ScriptReferences](ScriptReferences.lean) は、名前を使う位置と、明示的な
field 名や名前つき引数のキーを区別する。省略形 `{x,}` は `x` を読み、
`{x: f,}` は `f` を読む。隠れる field の右辺も読む。`defaults` は各既定値で
それより前の束縛だけが有効なことを、`Source.members` は SCC の成員が
実際の参照から互いに到達できる宣言と一致することを示す。
[ScriptReferenceInference](ScriptReferenceInference.lean) は宣言の範囲と
可視性を検査し、純粋な単引数関数の区間推論に渡す。各参照の引数と結果の型項、
宣言の局所制約、名前ごとの探索範囲は入力とする。`Source.principal` は
未使用の宣言と全ての利用を同じ外側の割当てで検査する型判断との同値、
`sound` と `complete` は返した割当ての正しさと解の存在の同値を示す。
`same_inference` は型項と制約を固定し、依存関係の入力にある明示キーだけを
書き換えたときの結果の一致である。レコードの型そのものを変える改名、
構文木からの分類、method の選択による辺の追加、effect 行との同時求解は含まない。

[ScriptDependencies](ScriptDependencies.lean) は検査順を決める参照グラフを扱う。
例えば `wrap` が通常関数 `forward` を介して `send` に依存するとき、
`forward` を出力対象に含めなくても `send` の検査を先に行う必要がある。
辺は参照元から参照先へ向く。全ての辺の両端が宣言されていると仮定する。

`compile` は、既存の SCC 検査順から対象の宣言だけを残すと各対象がちょうど
一度現れ、別の SCC にある対象への任意の依存経路で参照先が先に現れることを示す。
同じ SCC 内での順序は指定しない。対象を起点とする探索が訪れるのは、出力に
残る宣言から到達可能な頂点の全体である。キューから取り出す回数は起点数と辺数の
和以下。名前解決、隣接表の検索、SCC の構築、本体の型検査はこの上限に含めない。
Rust の構文木からの辺の抽出と SCC 実装の同値性は別途検証が必要である。
呼び出し後の要求を共有する成分は解決済みの呼び出しから求める。

## 同じ命令位置に集約する要求の順序

[ScriptOrder](ScriptOrder.lean) は §5.3 の浅い再開で、先に起きた操作ごとに
継続の要求を区別する。[ScriptSuffix](ScriptSuffix.lean) の正の長さの経路に、
呼び出し先で成立する順序と同じ強連結成分への再帰呼び出しを加える。
成分内の呼び出し位置では、同じ成分の任意の要求が起こり得る。
例えば、二つの操作を排他的に選ぶ関数を一つの命令で呼び出しても、
片方の操作からもう一方への順序は生じない。

`least` と `compile` は、任意の深さの有限な抽象実行で現れる操作の順序を
すべて保ち、報告した順序には二つの要求を持つ抽象実行があることを示す。
辺数を E、問い合わせる操作数を K としたとき、到達可能性探索でキューから
取り出す回数は 2KE 回以下。制御フローグラフの構築、行の統合、隣接表の検索、
ガードの同時充足性、具体的なプログラムから実現可能な経路の判定は含まない。

[ScriptOrigin](ScriptOrigin.lean) は再開後に残った出現の位置を、外側から
内側に向かう命令位置の列で表す。`query` は共通経路上で各領域の到達可能性を
調べる手順と二つの位置の順序の一致を示す。`exact` は任意の段数の浅い再開後に
残る要求を特徴付ける。捕捉の根拠は直前の段に残っていた可視の要求に限る。
`depth` は順序がランクを厳密に増やす場合の段数の上界、`compile` は一つの
位置を問い合わせるときの探索の取り出し回数が、その経路上の領域の辺数の和の
2倍以下であることを示す。Rust が元の位置を残すか有限の順序表にまとめるかの
判定と、入れ子のグラフの構築は証明の範囲に含まない。

[ScriptSlice](ScriptSlice.lean) は複数の呼び出し位置で同じ行を共有し、
子の異なる項目を親の一つの項目に写す場合を扱う。各項目の内側には、
その項目に到達する元の経路が残る。`paths` と `exact` は任意の段数の再開について、
各段で可視の起点が残り、そこから後続するという元の経路上の条件と、
切り出した行の経路および公開項目の一致を示す。`absent` は起点がない部分の
省略、`reuse` は同じ操作・同じ行で選ばれた項目の集合が同じ場合の再利用を支える。

`compile` の入力は行と選択項目で区別した問い合わせの依存グラフである。
到達した各問い合わせを一度処理するとき、探索キューからの取り出し回数は
起点数、依存辺数、各問い合わせの制御フロー辺数の和の2倍の三項の合計以下。
グラフ間で共有されない異なる選択集合の個数、集合の構築・照合、経路の配列の
構築コスト、Rust のグラフからこのモデルへの対応はこの上限に含めない。

[ScriptReinstall](ScriptReinstall.lean) は §5.3 の明示的な巻き直しを扱う。
`test` は再開後の行に捕捉候補がないことと、残る経路上に可視の対象がないことの
同値を示す。`summarize` はこの検査が通り、再開中に送る全ての要求をその行が
含むと仮定したとき、正常終了経路で外側に届く要求列が、再開部分の要求列に
値の腕の要求列を連結したものと一致することを示す。`sequence` と `follows` は
二つの命令位置で連結を表したときの順序、`width` は公開項目数の上限を与える。
再捕捉の可能性がある場合の腕の再帰実行や、VM の具体的なセルの復元は含まない。

[ScriptTransfer](ScriptTransfer.lean) は一つの関数呼び出しの途中で要求を
捕捉した後、同じ呼び出しから別の腕に移る経路を扱う。例えば
`more::get() + ask::get() + more::get()` では最初の `more` から `ask` の腕へ
移れるが、最後の `more` からはその経路に入れない。`enabled` と `reached` は、
子の行にまだ存在する捕捉対象から腕へ移る経路と、通常の後続経路の和を求める。
別の命令からこの位置に入り直すときは `restore` により元の経路を使う。
`work` は一領域の二つの探索でのキュー取り出し回数を、制御フローの辺数の
3倍と追加で調べる捕捉候補数の和で抑える。子の行の検査は別に数える。
実行器からのグラフ抽出や、グラフ全体の再帰的な構成の証明は含まない。

[RunScriptOrigin](../RunScriptOrigin.lean) は二種類の操作からなる長さ1〜4の
全列を、直接、関数内、別の関数からの転送の三通りで試す。操作数と同じ段数の
handler を置いた90本は出力と戻り値を照合し、一段減らした90本は
`Unhandled` による拒否を照合する。

```sh
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptOrigin.lean) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-origin
```

[RunScriptSlice](../RunScriptSlice.lean) は二種類の操作を組み合わせ、
同じ関数を二度呼ぶ場合と、同じ継続を二度再開する場合を比較する。
どちらも直接の呼び出しと分岐の左右を試す。各入力について実際に送られる順で
切り出した行が空になる段数と、一段足りない場合の残りを検査する。
通常の実行器では78本の出力324回・結果78個と、78本の未処理要求による拒否を照合する。

```sh
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptSlice.lean) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-slice
```

[RunScriptReinstall](../RunScriptReinstall.lean) は捕捉前、捕捉後、操作の腕、
値の腕で異なる番号を外側へ送る。同一関数内からの転送、裸の再開と巻き直しを
組み合わせ、64本の出力192回と戻り値64個、64本の未処理要求による拒否を照合する。

```sh
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptReinstall.lean) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-reinstall
```

## 文字列の埋め込みと整形

[ScriptFormat](ScriptFormat.lean) は §3.1 と `yulang2-oracle:lib/std/core/fmt.yu`
の基本型を扱う。`complete` は表示の種類ごとに、入力のすべてのタグで
実装があることと入力型が許容範囲に入ることの同値を示す。`correct`、
`allocation`、`size` は本文の切り詰め、符号と基数の接頭辞、左・内側・右の
埋め草の量、出力の文字数を検証する。`simulate` は各式の要求と継続を含め、
結果を逆順に蓄積して最後に連結する評価と参照評価の一致を示す。
入力は解析済みの書式と各 role が生成する本文であり、数値から数字列への変換、
バイト数、任意のユーザー定義の role 解決と Rust の実装自体は対象外。

[RunScriptFormat](../RunScriptFormat.lean) は符号、基数、幅、精度、文字揃えを
変えた360行を生成する。文字列の本文と埋め草には複数バイトの文字も含める。

```sh
cargo build --locked -p yu-core --features syntax --bin yulang
(cd lean && lake env lean --trust=0 --run RunScriptFormat.lean) | target/debug/yulang run - > target/format.out
(cd lean && lake env lean --trust=0 --run RunScriptFormat.lean --expected) | diff -u - target/format.out
```

## 設定ファイルの検索

[ScriptConfig](ScriptConfig.lean) は `yulang2-oracle:lib/std/text/config.yu` の
`parse` と `get` を扱う。`exact` は任意の文字列、節名、キーを量化する。
各節の項目を逆順に調べた結果と、読み込み順の三つ組を前から調べて最後の
一致を残した結果は等しい。節の再開、空の節名や値、欠けたキーを含む。
両側は行の分類を共有する。UTF-8 のバイト列からの復号、Rust の文字列命令、
節一覧の公開表現とファイル入出力は証明の範囲外。

[RunScriptConfig](../RunScriptConfig.lean) は 245 通りの入力を一つのループに渡す。
各入力を実行時に解析し、7 件ずつの検索結果を節ごとの参照実装と照合する。

```sh
cargo build --locked -p yu-core --features syntax --bin yulang
(cd lean && lake env lean --trust=0 --run RunScriptConfig.lean) | target/debug/yulang run - > target/config.out
(cd lean && lake env lean --trust=0 --run RunScriptConfig.lean --expected) | diff -u - target/config.out
```

## 注釈による多相再帰と抽象引数の消去

[ScriptPoly](ScriptPoly.lean) は §4.2 と §4.7 に従い、抽象引数を一つ持ち、
残りの引数と戻り値の表現が定まった関数群を扱う。抽象引数はそのまま渡すか、
組を作って別の呼び出しに渡せる。具体的な値との組み合わせや、作成途中の
要求と異常終了も含む。抽象値を検査して分岐する命令は持たない。

`complete` は、渡す型が元の rigid 変数と同じか、呼び先の値の注釈が
揃っているときだけこの呼び出しを許す規則と判定の同値を示す。
`argument` は、呼び出しに到達した引数の形が呼び出し元の型を代入した形に
なることを示す。`compile` は未使用の定義も含めた検査、定義当たり一つの
コード、構文木のノード数が元の2倍以内であること、任意の呼び出し深さでの
要求、戻り値、異常終了、深さ切れの一致をまとめる。深さは実行時にだけ使う。

注釈の抽出、他の引数と返り値の型検査、単相の再帰型を求める一般の制約解決、
複数の抽象変数の共有、Rust の命令への変換と推論時間の上界はこの定理に含まない。

[RunScriptPoly](../RunScriptPoly.lean) は `machine (entry p)` の要求を
[shallow handler](EffectTrace.lean) で処理する。各段の出力の直後に要求を送り、
同じ継続を二つの応答で再開する。直接再帰と相互再帰、宣言順、呼び出しの深さ、
引数の形、戻りがけの加算を変えた192本を [通常の実行器](../../crates/yu-core/src/effect/nominal/syntax/script/effects/shared.rs)
と照合する。比較対象は出力順、二つの入口の戻り値とその合計である。

```sh
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptPoly.lean) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-poly
```

## 操作の引数にある組とレコード

[ScriptPacket](ScriptPacket.lean) は §5.1–5.5 の一つの操作に対し、
評価済みの各フィールドを不変のベクトルに格納するモデルを扱う。
各要求は自身の値を指す添字を持つ。組では位置、レコードでは名前で
フィールドを選ぶ。格納順は要求ごとに異なってよい。`criterion` は
全てのフィールドを元に戻すための配置の必要十分条件、`slots` は格納幅を示す。

`compile` はその配置条件の下で、引数を復元して既存の浅い handler に渡す計算と、
直接フィールドを読む計算の一致を示す。guard が外れた要求は外に転送し、
一致した腕には巻き直していない継続を渡す。再開回数に制限はない。
`exact` は結果の行と戻り値の条件を元の要求木の条件に対応させる。
Rust の格納領域の割り当てや共有、配置を作る処理の正当性と実行時間は含まない。

[RunScriptPackets](../RunScriptPackets.lean) は二つの送信箇所のレコードの
フィールド順と値を変えた144件を照合する。内側の guard が一致したら
裸の継続で再開し、外れたら外側に渡す。二番目の要求で内側の handler が
残っているかどうかで、出力順と答えの数が変わる。

```sh
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptPackets.lean) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-packets
```

## エラーの捕捉と再送出

[ScriptError](ScriptError.lean) は §5.7 と §8.1–4 に基づき、`Trace` の
要求の payload を型付きの値への添字として扱う。通常の戻りは `some`、
回復不能な終了は `none` で区別する。`Errors.compile` は
`wrap` の動作が既存の浅い handler による捕捉と一致することを示す。
`exact` は元の要求列に課す条件と、捕捉後に残る行および戻り値の条件の同値。
捕捉したエラーの継続に条件は課さない。`forward` は一致しない出現を、
再開後の捕捉を保ったまま転送する。

`fusion` は各 `from` の変換先が対象表にあるとき、直接の一括捕捉と
`up` の後の捕捉が一致することを示す。`size` は直接の各操作とリンク元の
各操作につき一つの腕を数える。型付きの値の格納、宣言からの表の構築、
実行器の命令ごとの対応、探索時間はこの証明に含まない。

[RunScriptErrors](../RunScriptErrors.lean) は外側の `choice` から同じ継続を
二度再開する。各枝の正常終了、二つの `from` 元の操作、変換先の操作を
組み合わせ、直接捕捉と `up` を経る場合をそれぞれ三つの初期値で比べる。
96 件で、入れ子の `case` が選ぶ腕の出力順、答えのリストとその合計を照合する。

```sh
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptErrors.lean) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-errors
```

## 操作固有の型変数と再開

[ScriptEcho](ScriptEcho.lean) は §5.1 の `echo : 'a -> 'a` で、
`'a` を親に宣言しない場合を扱う。呼び出しごとに値の型が変わり得る。
腕が再開に使う式を payload、リテラル、局所変数、let に限ると、
[EffectEchoRank](EffectEchoRank.lean) により、各式が rank 2 の検査を
通ることと payload に由来することが同値になる。
`Script.rank` は分岐の両側とすべての再開にこの検査を行う。

`Script.compile` は、評価済みの値を呼び出し側に保存し、腕には `()` を
渡す変換を扱う。任意の共有状態と継続について最終状態が一致し、
一経路での再開箇所数の上界も変わらない。状態更新と分岐条件は
抽象値を直接参照しない。任意の Yulang 式からの抽出、複合型の中にある
局所型、Rust の保存領域の正しさは含まない。

[ScriptLocal](ScriptLocal.lean) は値の制約グラフ上で、腕ごとに新しく導入した
型変数を検査する。`Scope.universal` は、外部の値からこの変数への経路も、
この変数から観測や持ち出しへの経路もないことと、任意の値の集合上で
局所型と外部の値の型をどう選んでも解が存在することの同値を示す。
後者の解では観測先に流れる値は外部の値の型のいずれかに収まる。
`Scope.minimal` が最小解を与え、`Scope.reply` が任意の解で再開引数の型を保証する。
`Scope.simultaneous` は、各腕が自分以外の局所型と共通の外部入力をすべて
検査対象に含めたとき、各検査を通れば一つのグラフ上で全腕の条件を同時に
満たす最小解が存在することを示す。局所型の解釈は腕ごとに独立に選べる。

対象の腕は `k x` とその再設置を任意の有限回組み合わせ、結果のリストを
連結する。通常終了では結果をそのまま返す。`erase` は各送出で引数を保存して
要求を空にする変換と handler の実行が可換であることを示す。`inference` は
この変換後の実行の上界、変換前の実行で必要十分な符号付き行の上界、
局所型の検査を、[ScriptListExchange](ScriptListExchange.lean) の検査に
通った行グラフについて結び付ける。腕自身からの追加の送出は含まない。

[Rust の検査](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/local.rs)
では、6 通りの腕について、構文から読んだ再設置の有無、値の制約、推論した行、
具体化した行を Lean に渡す。整数と文字列を順に送る計算を固定して、転送先の
操作も検査しながら VM の結果と照合する。この照合では局所型は一つである。
制約の抽出と、任意の Rust プログラムの実行がこのモデルに従うことは
証明の範囲外である。

[RunScriptEcho](../RunScriptEcho.lean) は分岐の両側と初期値を変えた
150 件について、`check` の判定と `run` での共有変数の更新を通常の実行器と
照合する。選ばれない枝にリテラルを返す再開がある例も拒否対象に含める。

```sh
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptEcho.lean) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-echo
```

## パラメータを持つ操作の区間

`ScriptPorts.lean` は §5.1a–b、§10.3.1 の一様な捕捉について、
親と操作が一致し、保護されていない要求を対象とする。
入力は各要求から各腕へ、再開値は各再開箇所から各要求の戻り先へ流れる。
`Ports.dispatch` はこの条件を二つの有向グラフに分ける。
中継点が新鮮で相異なるとき、`complete` と `principal` は直接の全対制約と
中継点経由の制約で、元の位置に射影した解と入出力の関係が一致することを示す。
`infer` は弱変数の共有を加えた判定、`transfer` は最小解での一回の値の転送を扱う。

`size` の追加辺数は各中継点の入次数と出次数の和。
`bound` は一つの原子について上下界の作業列から取り出す回数を抑える。
要求の抽出、腕の選択、VM 全体の保存、処理時間全体はこの定理の対象外。

[ScriptFamilyRows](ScriptFamilyRows.lean) は操作別に、捕捉による差し引きと
保護された要求の迂回を反映した行のグラフを入力とする。`FamilyRows.dispatch`
は送出点から腕への到達可能性に従って追加した辺の充足と、各要求の入力と
各腕の応答を逆向きに検査する条件との同値を示す。`linked` はこれを
元の値制約と合わせる。`principal` では、任意の有限個の公開位置を指定する。
全体の整合性判定が成功し、公開位置間の包含とそこに届く上下界を満たすことが、
与えた公開位置の型を内部の解に拡張できるための必要十分条件になる。
有向グラフに閉路があってもよい。値の集合の要素型には決定可能な等号を仮定する。

[Rust からの照合](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/families.rs)
は `put`、`get`、`work`、`h` を具体化した `run n x` の制約を取り出す。
各行の入口と腕から観測できる位置を分け、操作別のグラフと、
Rust が追加した値の辺を別々に出力する。`State.check` は経路から辺を再計算し、
結果に届く入力と公開型に現れた入力を照合する。対象は定数の上下界を含まない
二入力の値制約であり、結果は値そのものかリストの要素である。
`State.scheme` はこの検査が成功したとき、公開された入力の型が出力の型に
収まることと、内部の制約に解があることの同値を示す。

`State.execution` は同じ値を有限回書き込んでから読み出すモデルで、
各書き込みに対し、状態を置き換えるか維持して再開する選択の任意の有限列を扱う。
初期値と、更新し得る場合の書き込み値を公開型が含むという仮定の下で、
各結果が出力型に属する。

[ScriptFamilyHandler](ScriptFamilyHandler.lean) の `Action` は、通常終了、
読み出した値に応じて続きが変わる `get`、値を指定する `put` からなる。
各再開で handler を設置し直す。`State.exact` は、任意の結果型について、
この読み書きの型に従うすべての計算が返す値を保証するための必要十分条件を示す。
初期値は読み出し型に収まる必要がある。初期値が存在し、書き込んだ値で再開する
経路があるときには書き込み型も読み出し型に収まる必要がある。
最初に読む計算と書いてすぐ読む計算が、それぞれの必要性を示す。

`State.uniform` は初期値が存在し、`interfaceCheck` が成功する場合に、
`State.Admits` とこの全称的な実行の保証を結ぶ。書き込み箇所が 0 個なら
書き込み型を空とし、1 個以上なら任意回の書き込みを許す。
特定の一回の実行でとり得る最小の出力型を主張するものではない。
`State.evaluate` は同じ値を指定回数書いて最後に一度読む計算を上のモデルに結ぶ。

[テスト用の構文読み取り](../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/state/family.rs)
は `run` から実際に参照した各宣言をたどり、操作の番号、再設置先、状態の選択順、
書き込み回数、最後の読み出しを調べる。7 例で `uniform` の検査条件を確認し、
具体的な入力に対する VM の全結果を `handle` と照合する。
余分な読み出しを含むプログラムは公開型が一致してもこの照合の対象にできない。
辺や公開変数を消した報告が検査に失敗することも確認する。
Rust の構文読み取りと制約抽出の正しさ、継続に残る要求の個数の推定、
任意の handler の VM 実行との対応は証明していない。

[RunScriptFamilies](../RunScriptFamilies.lean) は、内側に見せる許可、
入力を制限する腕、二つの要求の入力と戻り型、二度の再開値を変えた 256 件で
`valid (generate …)` と通常のスクリプトの判定を照合する。
受理 16 件では出力順と結果、拒否 240 件では区間の矛盾という診断を比較する。

```sh
(cd lean && lake env lean --trust=0 -DwarningAsError=true --run RunScriptFamilies.lean) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check-script-families
```

## スクリプトの開いた行

[ScriptRows](ScriptRows.lean) は §5.5c、§10.3、§10.24 のうち、
通常の関数の起動と、行をそのまま伝える有限の包含グラフを扱う。
`Graph.exact` は、操作・仮引数・捕捉した変数を起点に求めた行への所属が、
すべての解での所属と一致することを示す。行変数への代入は任意の符号付き行でよい。
`instantiate` は仮引数だけを改名する。`activate` は関数式、引数の計算、
関数本体の効果を合わせる。`twice` は同じ関数に初期入力と一度目の結果の
両方を渡す場合の上界を示す。`forward` は新しい境界で保護した出現が
内側の捕捉を通過し、解除後に元の行に戻ることを示す。

[ScriptRowProducts](ScriptRowProducts.lean) は位置や名前で選ぶ要素に潜在行の
頂点を割り当てる。`width` と `linked` は要求した要素の有無と、同じキーの
要素を結ぶ辺の対応を示す。`guaranteed` は、ある field を保証できない供給元を
与えたとき、そこからの到達可能性の補集合が、すべての流入経路でその field を
保証する最大の集合になることを示す。`unseeded` は固有の入力がない中間点の
行が直前の各行の和に等しいことを示す。SCC の分割処理自体は対象外。
`exact` は要素ごとの辺を加えた包含グラフの結果と、
各要素の要求を満たすすべての解で成立する行への所属を結ぶ。`call` は構築時の
行と選択した関数の潜在行を分ける。構文からの形の推論、タプルの長さの決定、
選択時の method との優先順位、実行器への変換は含まない。

[ScriptRowDefaults](ScriptRowDefaults.lean) は省略可能な field の欠如に応じて
有効になる包含辺を扱う。`compose` は欠如の由来を具体化する前後のグラフの
一致を、`exact` は有効な辺を含むグラフでの符号付き行の最小性を示す。
`positional` は名前つき引数の位置によらず、位置引数の対応が一つずれることを示す。
構文から欠如の由来を決める処理、値型の形の推論、実行器への変換は対象外。

[ScriptCallOmission](ScriptCallOmission.lean) は §3.3 の先頭引数の補完を
合流した関数に適用する。矢印の分解と field の対応付けを終えた引数の
グラフを入力とする。`reached` と `exact` は、逆向きの有限閉包でレコードを
要求する位置と必須 field を要求する位置を求め、前者にだけ属すれば
少なくとも一つのレコード要求があり、その全てが空レコードを受理することと
同値になると示す。循環があってもよく、`permuted` は辺と要求の順に依存しない。
`insert` と `wait` は先頭の位置引数の形による挿入と保留を特徴付ける。
`positions` は補完後の引数位置を、`inferred` は到達する各パターンで
明示的な空レコードを渡した場合と既存の `Site.infer` の結果が一致することを示す。
引数の形を決める制約の生成、Rust の求解順序や命令生成は証明の対象外。

[ScriptCallContract](ScriptCallContract.lean) は §3b.3 の関数の引数に対し、
実行時に既定値を飛ばすことと、矢印から保証できる上界を区別する。
`pattern` は一つの省略可能な field の両経路が共通の型と行に収まることを示す。
`exact` は結果型に値があるとき、ある引数を固定しても、その矢印を満たす全ての
厳格な関数に通用する上界が、元の行と結果型をそれぞれ含むことと同値になると示す。
`domain` は判定可能な入力条件での反変性の必要十分条件を与える。
`strict` は明示したラムダで空レコードを渡すと二段の行が合流することを示す。
`universal` と `inferred` は自然数の引数と結果で、このラムダの通常の計算引数への
変換を `EffectCast` と接続する。矢印の段数を変える暗黙の変換は導入しない。
対象は `Trace` の意味論であり、Rust の全構文で同じ判断が得られることは未検証。

[ScriptFieldConflict](ScriptFieldConflict.lean) は §5.8a の union の一部にだけ
ある field と effect method の競合を扱う。`conflict_exact` は field の有無を
各選択肢について与えたとき、両方の選択肢が存在し、その場で見える要求の親に
同名の method があることと検査の成功が同値になると示す。`conflict_ambiguous`
は共通の直接候補と role 候補がない場合に、部分的な field を候補に加えると
既存の選択器が曖昧と判定することを示す。Rust の型グラフから選択肢を
復元する処理、SCC 再編成、実行時の格納形式は対象外。

[ScriptRowSpreads](ScriptRowSpreads.lean) は §4.3 の record 合成を扱う。
`accepts_tail` と `split` は、先頭で満たした要求を除いて残りに渡せば、
連結した field 列を先頭から検索した場合と受理条件・潜在行の制約が一致することを示す。
`exact` は、隠れた式を含む全要素の構築時の行を加えたグラフについて、
符号付き行の最小解とこの条件を結ぶ。各要素の行と field 列は所与であり、
未知の field の推論、評価順、Rust との対応は対象外。

[ScriptRowRecords](ScriptRowRecords.lean) は §3.1 の spread の個数制限を
§4.3 の行制約につなぐ。入力は一つの record 式の直接の要素列で、
各右辺の field 列と構築時の行の番号は所与とする。`marker` は先行する
spread がある位置の spread にだけエラーが付くことを示し、`clean` は
エラーがないことと spread が 1 個以下であることを結ぶ。
`accepted` は個数制限と要求した全 field の存在が受理の必要十分条件であることを示す。
`exact` は、この条件の下で、全要素の構築時の行と最初の同名 field の潜在行に従う
全ての解が強制する出現と、生成したグラフの最小解が一致することを示す。
字句の切り出し、入れ子の式からの要素列の生成、Rust の構文回復は対象外。

[ScriptOpenRecord](ScriptOpenRecord.lean) は、展開元の field 列を知る前に、
要求ごとに「不在・固定・必須・既定値付き」のどれかを決める。
`represent` は個数検査を通る全ての要素列がこの入力形式で表せることを、
`accepted` と `links` は具体化後の幅検査と接続が先頭優先の検索と一致することを示す。
[ScriptRecordWidth](ScriptRecordWidth.lean) は、同名の field に一つの番号を
割り当て、幅の要求を満たす任意の展開元を扱う。`minimum` と `samples` は
必須の名前を全て含む最小の展開元を与える。`routes` はその形と、問い合わせた
全ての名前を含む形の二つで、全ての許された展開元から生じる接続を尽くすことを示す。
例えば `{..r, x: 1}` の `x` を要求すると、不在時の `1` と存在時の `r.x`
の両方を含む上界が必要になる。展開元が既知なら選ばれる一方だけを使う。
[ScriptRecordPlan](ScriptRecordPlan.lean) の `selected` は、二つの形を作らずに
各要求から直接生成した辺が同じ関係を表すことを示す。`size` は生成する射影辺の
本数が要求数の 2 倍以下であることを示す。計算全体の時間の上限は扱わない。

[ScriptRecordHandlers](ScriptRecordHandlers.lean) と
[ScriptRecordInference](ScriptRecordInference.lean) は同じ接続を値と潜在行に使う。
`OpenRecord.principal` は任意の入力型・出力型・行の代入・行の上界について、
推論したスキームがその組を許すことと、全ての許された展開元に共通する
値と行の解があることの同値を示す。`accepted_iff` は代入を固定し、入力型・
出力型・行の上界を存在量化した場合の受理条件。値は互いに素な原子の union と
弱い位置の共有、行は符号付きで、同じ境界内での循環を許す。隠れる右辺の構築時の行、
全域と部分の捕捉、腕の行、浅い再開を区別する。`handled` は作用本体と両腕が
推論した行に従うとき、観測する handler の実行トレースが解除後の上界に従うことを示す。
対象は一つの record 式と所与の制約グラフ。要求する field、各式の番号、共有群、
捕捉許可と腕の被覆情報を構文から導く処理、任意の構造型、Rust との対応は含めない。

[ScriptRecordDefault](ScriptRecordDefault.lean) の `default_exact` は
`{..r, child: s} <: {child: t}` で、`child` の有無が未確定のときの
要求を取り出す。両方の場合に共通する上界を求めると、`r <: {child?: t}` と
`s <: t` になる。`least` は最小の上界が二つの値の型の union であることを、
`nested` は `t` 自体が field を要求する場合にも同じ分解が成立することを示す。
既知の引数には `supplied` の選択を使う。常に存在する field のために
隠れる既定値の型まで制限することは、この定理からは導けない。

[ScriptPatternDefaults](ScriptPatternDefaults.lean) は外れてはいけない引数や
`my` のレコードパターンを、同じ値型・符号付き行・handler の推論に渡す。
`Binding.allowed` は既定値のない全 field が存在することと、入力の形に対する
制約を結ぶ。`binds` は値と潜在行の両方で、存在する field を優先する。
`possible` と `charged` は、その field が欠ける入力を許すときに限り、
既定値の評価時の行を束縛時の行に含める制約が生じることを示す。
引数が既知ならその引数だけを調べる。未知なら本体で使わない束縛も含めて調べる。
`Binding.principal` は任意の入出力型、外部の行の代入、観測する行の上界について、
推論結果がその組を許すことと、許された全入力に共通する解の存在が同値だと示す。
`accepted_iff` はこのうち入出力型と上界を存在量化した受理条件である。
対象は一段のパターンで、各 field の束縛先、既定値の値と行の番号、
周囲の制約は入力とする。既定値の式からの制約生成、評価順の実行時の証明、
失敗して次の腕へ移る照合、明示的なレコード型注釈の検査は含まない。

[ProductCoverage](ProductCoverage.lean) は §3b.4 の積の網羅性を一つの field
について分割する。guard を持たない腕の集合に対し、真偽値なら両方、整数なら
区間の下限と上限の次の値、および全ての境界未満で残る腕を調べればよい。
`integers` は各テストがこれらの境界との比較だけに依存することを仮定して、
全整数についての網羅性と有限個の部分問題の同値を示す。構文からのテスト抽出は含まない。

[ProductMatrix](ProductMatrix.lean) はこの分割を任意の有限個の列に適用する。
各列は真偽値または整数区間の選言を検査し、省略可能な列には欠損時の判定を
腕ごとに与える。`coverage` は検査の成功と、全ての列の値の組に対して
少なくとも一つの guard なしの腕が合うことの同値を示す。整数では比較に
必要な境界を各腕から集める。`balance` と `selected` は境界で開始・終了する
区間の本数をまとめて反映すると、同じ腕の区間が重なってもその腕の選択が
区間の選言と一致することを示す。Rust の走査順、疎な表や重複排除の実装は含まない。

[ProductTree](ProductTree.lean) は真偽値、整数、積、欠損しうる field を任意の
深さで組み合わせた型付きパターンから列を作る。積が欠けた場合は腕固有の
既定値を丸ごと照合し、入力の子を調べずに積の外の検査に進む。
`exact_coverage` は既定値が既知の値であるこの体系で、有限検査の成功と、
全入力について直接の照合に成功する guard なしの腕があることの同値を示す。
`obligations` は、親がある入力を全て覆うことと、親が欠けたときに兄弟の値ごとに
少なくとも一腕が自身の既定値と兄弟の値を同時に覆うことに検査を分解する。
全腕の既定値が成功する必要はない。フィールド名に基づく整列と型の対応付けは入力とする。

[ProductPresence](ProductPresence.lean) は §3b.4 の入力型の決定から網羅性検査までを
扱う。フィールドを省いた腕と、値を使わず存在だけを調べる腕を区別する。
`inferred` は型注釈がない場合に、ある腕で省かれるか既定値を持つ位置だけで
欠損を許すことを示す。`counted` は各位置を読む腕の数でこの判定ができることを示す。
`exact_coverage` は、判定の成功と、推論した入力型の全ての値に guard なしで
成功する腕があることの同値を示す。`permuted` は受理が腕の順序に依存しないことを
示す。複数の腕が成功する場合の実行順序は変えない。対象は整列済みの型付きの積で、
既定値は既知の値とする。Rust の構文木から経路への変換は含まない。

[ScriptFieldMatch](ScriptFieldMatch.lean) は §3b.3 と §5.2 の record の腕を
記述順に照合する。存在する field では既定値を評価せず、欠けた field に
既定値がなければ以降の照合を打ち切る。既定値の式はそれまでの束縛を使う。
`sound` はその式から得た操作を含む行で照合を評価でき、必須または既定値付きの
field を反駁不能な形で読む腕は成功することを示す。`dispatch` はこのとき
次の腕への経路を上界から省けることを示す。`compiled` は存在ビットと値を
格納した packet の復元前後で、既定値の要求と再開を含む照合の trace が等しい
ことを示す。field の型、純粋なテストと束縛、送信元ごとの正しい配置を仮定する。

[ScriptFieldJoin](ScriptFieldJoin.lean) は §3b.3・§4.3 の分岐で片側にしかない
フィールドを扱う。存在ビットが偽なら値のスロットは未書き込みでもよい。
`Plan.safe` は任意の分岐木と選択経路について、未書き込みの値を読まずに
選ばれたレコードと同じ結果を得ることを示す。`Plan.exact` は全経路で
既定値付きの読み出しが上界を満たす条件を、各葉で存在すれば値、欠ければ
既定値に課す条件に分解する。ここでは既定値を既知の値とする。
`Plan.matched` と `handler` は、正しい配置で格納した後も、既定値の評価と
再開を含む trace が一致することを示す。`inferred` は元の腕の推論結果から
格納後の handler の行上界を導く。分岐条件は評価済みで、各送信時の木と経路が
元の送信内容を与えることを仮定する。Rust の命令生成と VM の検証は含まない。

[ScriptNormalArms](ScriptNormalArms.lean) は通常終了の複数の腕を、後述の
`Handler.value` に置ける式に変換する。既定値と guard は要求を発生させうる。
`independent` は網羅性の検査に成功すると、全腕を通過した先で返す値をどう
変えても handler の trace が等しいことを示す。`inferred` はその一方で推論した
上界がもう一方の実行でも成立することを示す。列上で合う腕の各 field が実入力で
成功する条件 `Reflects` を仮定する。値が未知の既定値はどの再開値でも
テストが成功するときに限り、欠損を覆う根拠にできる。
[ScriptBooleanCoverage](ScriptBooleanCoverage.lean) の `checked` は、全 field 名を
列挙した真偽値のレコードでこの対応も導く。束縛環境は unit で、純粋な既定値は
その唯一の環境で調べる。整数や入れ子の列を構文から抽出する証明は含まない。
いずれも操作の腕から key を引く §5.2 の条件は変えない。

[ScriptProductArms](ScriptProductArms.lean) は通常終了の一つの省略可能な積を
照合する複数の腕に対し、列の生成から `Handler` の推論までを結ぶ。
外側の既定値は積の一部を計算で作ってよい。`Build.sound` は既知の部分と
任意の値を返す部分を分けて検査し、要求をどう再開しても判定が保たれることを示す。
`witness` は網羅性から全入力で成功する腕を取り出す。`independent` と
`inferred` は独立な `Reflects` 仮定を置かず、全腕が外れた先の値の変更が
実行の trace と推論した上界に影響しないことを示す。
未知の計算結果は全値で検査するため、計算を含む場合の受理は十分条件になる。
積の内側のテストは純粋で、内側で効果のある既定値を順次評価する証明や、
Rust の構文木からこの型付き表現への変換は含まない。

[ScriptProductOperation](ScriptProductOperation.lean) は操作の payload の
省略可能な積に既定値を付けた場合を扱う。入力で必須な子が既定値では欠ける
場合がある。`Supply.exact` が宣言された入力での照合を、`Build.sound` が
その腕の既定値での照合を保証する。両方で成功する検査を取り除いても、
操作を外へ転送したときの継続を含めて実行結果は変わらない（`same_trace`）。
操作を引くにはさらに guard がないことが必要で、複数の操作の腕は合算しない。
`both` は通常終了と操作の payload が別の形を持てる同一の handler について、
通常終了の網羅性検査と操作ごとの判定を推論した行の上界へつなぐ。
`closed` は通常終了の網羅性検査が成功し、局所操作を許可し、推論器が空の
残余を返した場合に、検査を残した実行も値を返すことを示す。対象は
この trace 体系の項で、任意再帰の停止性や Rust 実行器の正しさは含まない。

[ScriptFieldHandler](ScriptFieldHandler.lean) はこの照合を操作の腕に組み込み、
[ScriptClauseInference](ScriptClauseInference.lean) の値型・符号付き行の同時推論に渡す。
反駁可能な照合を行の制約では guard として扱う。照合、明示的な guard、本体が
一つの行を共有する。既定値からの要求、guard と本体からの要求と再開は式から集める。
照合に成功したときだけ、その束縛を guard と本体が共有する。失敗すれば元の
引数と継続を次の腕へ渡す。`Handler.invisible` は保護された要求が既定値も
guard も評価せずに通過し、外から再開すれば handler が残ることを示す。

`Handler.inferred` は推論結果が許す任意の外部行の代入と上界について、実行の
各要求が境界の解除後にその上界に入ることを示す。ローカルの操作は可視で、
その操作を表す行に含まれるとする。`bound` は外部の計算がない式について
推論された操作の一覧だけから上界を取り出す。`closed` はこの一覧が空なら
値が返ることを示す。適切な配置と埋め値を送信ごとに選んでも、`compiled` により
腕の選択と再開を含む trace は変わらない。
[実行例](ScriptFieldExamples.lean) は既定値の要求を二度再開した和、先行テストの
失敗、外への転送、裸の再開後に次の要求が残る例を含む。

対象は有限な `Term` の一つの handler で、通常終了の腕は一つの式とする。
操作と引数の番号から引く不変の packet は宣言の必須 field を持つと仮定する。
値型の制約、式の型付け、束縛関数、レイアウトの生成、Rust の命令列への変換は
この定理では検証していない。任意の再帰の停止性は主張しない。

[ScriptNestedFields](ScriptNestedFields.lean) は外側に既定値のない
`{child:{x=...}}` のような照合を、親の存在テストと子の照合の列に分解する。
`absent` は親が欠ければ子の処理をせずに外れること、`present` は親があれば
子を直接照合した場合と要求・再開を含む trace が等しいことを示す。`total` は
親の存在が必須で、かつ子の照合が反駁不能なときに限り、この列が反駁不能と
判定されることを示す。`effects` は既定値由来の操作の一覧が保存されることを示す。
一段分の変換であり、親自体に既定値を付ける場合の変換は含まない。
`Examples` はこの形を `Handler` に渡し、子の既定値だけが残余行に残り、
親がなければ 31、既定値の要求を 2 と 4 で再開すれば 6 となることを検査する。

[ScriptResumeJoin](ScriptResumeJoin.lean) は `k x + k x` のように同じ引数で
継続を二度再開する式を扱う。`calls` は左の再開が値を返してから右を再開し、
二つの値を結合することを示す。`retained` は再開によって元の行を取り込む辺が
一つ生じることを示す。`Examples` は入れ子の field から引数を読み、推論した
残余行が元の操作を含むこと、その行が実行の上界であること、3 を二度渡すと
6 が返ることを検査する。

値型については、演算の種類が確定した後の基本型の集合を使う。`exact` は両方の
入力から結果への辺と、除算の場合の `rat` の下界が、任意の結果上界に対し
必要十分であることを示す。`closed` は入力の集合が下に閉じていれば結果も
下に閉じるという性質である。演算の選択や演算そのものの正しさ、値型の制約と
実行結果の型の対応はこの定理には含まない。

[ScriptRowClauses](ScriptRowClauses.lean) は §5.2–5.5 の一つの `catch` に
同じ操作の腕が複数ある場合を扱う。`removed` は guard のない反駁不能な腕が
ある key だけを引くこと、`compiled` は操作本体の残余、通常終了、guard、
腕の本体、各再開への辺がこの行の条件と同値であることを示す。
`Code.dispatch` は記述順に照合する。guard 自身が要求を出してもよい。
照合が外れたら元の要求と継続を次の腕に渡す。`Code.invisible` は保護された
要求を guard に渡さず、外での再開後に同じ handler を残すことを、
`Code.shallow` は選ばれた腕に裸の継続を渡すことを示す。

[ScriptClauseInference](ScriptClauseInference.lean) は任意個のこの表を
レコードの射影、弱い型変数の共有、値の union、符号付き行の推論に渡す。
`principal` は入出力型と外部の行の代入、観測する行の上界について、
推論結果がその組を許すことと全表で同時に制約を満たせることの同値である。
`handled` は action、通常終了、各 guard と腕が個々の推論結果を満たすとき、
観測位置の handler の実行が解除後の上界を守ることを示す。
payload の照合は全域か個別のテストかを入力とする。通常終了の腕は合流後の
一つの計算として与える。ソースからの変換、各式の正しさ、Rust の命令との
対応をこの定理では示していない。

[RoleItemMeet](RoleItemMeet.lean) は §6.3 の共有判定でまとめた列の上界を
交わりとして保存する。たとえば `if any xs == 2: ...` の結果に要素が現れなくても
`Fold` の関連型に対する制約は残る。`associated` は具体化する任意の型について
各需要での検査と共通の上界の検査が同値になることを示す。`reopen_graph` は
下界と列の等式を保持したとき区間グラフの解が一致することを示し、
`reopen_order` は需要の列挙順によらないことを示す。ソースからの需要の抽出や
辞書の選択はこの定理の範囲に含めない。

[ScriptFold](ScriptFold.lean) は任意の有限の走査順について、累積値を
一段の更新で保てることと走査全体で保てることの同値を示す。`principal`
は要素型・初期値の型・更新結果の型が空でなく、初期値と更新結果を
次の入力に渡せるとき、全てのコールバックと走査に必要な結果型と
符号付き行の上界を与える。カリー化した二段の呼び出しはどちらも
要求を出せる。`Body.checked` と `Body.execute` は、初期値と
`f (前の累積値) xs.field` で書いた実装の検査と、射影順に走査した
ときの継続を含むトレースの一致を扱う。任意の実装本体や無限範囲、
ソース構文の変換と VM の全命令の検証は含めない。

[ScriptFoldCheck](ScriptFoldCheck.lean) は `reduce xs z f = xs.fold z f`
の値と行を二つの有向グラフで受け取る。`Report.execution` は
到達性を検査したグラフについて、初期値と更新結果だけが次の累積値に入り、
要素が第 2 引数に渡ること、コールバックを渡す段階でだけ両方の行が
解除されることを使い、全解が要求する結果と行の上界を走査の実行に結ぶ。
制約は包含辺と三つの値の入力、二つの保護された行からなる。
`Report.projected` は、選択済みの実装本体がフィールド型の検査に通り、
各フィールドの値が宣言どおりなら、その評価はグラフから導いた行と結果型に
収まることを示す。この向きには要素型と更新結果の型の非空性を仮定しない。
[Rust の検査](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/fold.rs) は
三通りの `reduce` の制約グラフと、コールバックの各段階で分岐する VM の
結果を出力する。また、手で対応を与えた二つの実装本体について、`each` が
列挙した要素の順と、分岐を伴う走査結果を Lean の評価に照合する。
ソースからの制約と実装本体の抽出、実装の選択、外部の handler による行の差は含めない。

[ScriptForIn](ScriptForIn.lean) はコールバックの行と要素型の制約を
[LoopEffects](../Yulang/LoopEffects.lean) の実行に結び付ける。
`residual` は捕捉可能な `last`・`next`・`redo` だけを除くことと行グラフの
全解が要求する出現との同値を示す。`execution` は、走査が供給する値と
各本体の要求が宣言した上界に収まるとき、任意の長さの実行で外に渡す要求を
この残りの行で制限する。外部の応答が保つ性質は全観測に引き継がれ、応答が
ない要求も残りの行に入る。停止性、label の同一性、構文から機械への
変換、VM の制御命令との同値は含めない。

[`for_in.rs`](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/for_in.rs)
は標準の `loop::for_in` 本体と、直接呼び出す場合と `for` に展開する場合の
各2通りの許可から、計5件の制約グラフを出力する。
`ForChecks.residual0` から `residual4` はそれぞれ任意の入力行を扱う。
後者の4件では、同じコンパイル結果を実行して出力列と戻り値を採取する。
`ForChecks.answer1` から `answer4` は、これらが手で与えた機械の30ステップ以内の
観測に一致することを検査する。保護された `redo` を外側で受ける場合の戻り値は
0とし、観測の打ち切りは照合に失敗する。

[ConditionOptional](ConditionOptional.lean) は §3.6、§5.9 の `else` を
持たない条件式を扱う。各条件の行から捕捉可能な標準 `junction` だけを除き、
各本体の行をそのまま足す。`local_result` は条件内で完結する選択のスタックを
先頭の分岐に結び、真なら本体を `some` で包み、偽なら残りへ進む。
`sound` は転送を含む整礎な要求木で行と結果型の上界を示す。
`principal` は同じ腕の型と行を満たすすべての実装に対する上界の必要十分条件。
各 operation に渡す値が存在し、腕の列に実装が少なくとも一つあると仮定する。
各腕の戻り型は空でもよい。個別の条件の定数性や Rust の命令列は仮定しない。

[ScriptCondition](ScriptCondition.lean) は単一の条件、独立の effect がない
本体、ひとつの入力行を対象にする。`passes` は検査したグラフで全解に必要な
出現と、入力の符号付き重みを保って要求木に移し捕捉した残りを対応づける。
`principal` はこのグラフで条件式の上界の必要十分条件を与える。`execute` は
三操作が許可されていれば、任意の有限 bool 列に対する `any` と `all` の
スタックの経路と `opt` の結果を示す。コンパイラによる構文木からグラフへの
変換と、VM の全ステップの対応はこの定理の仮定からは導いていない。

[ScriptArmCondition](ScriptArmCondition.lean) は §3b.4、§5.2、§5.9 の
`case` / `catch` の一腕を扱う。照合の成否を入力とし、成功したときだけ
guard を評価する。`ArmGate.sound` は guard の残余行に本体と後続の行を足した
上界を示す。`principal` は各操作に渡す値と結果型の値が存在するとき、
両方の照合結果と各行を満たす全実装に共通する最小の上界を示す。
`Guard.arm` は検査済みのグラフで許可された `any` / `all` について、任意の有限
真偽値列から本体または後続を選ぶ。Rust の検査では `case`、通常終了の腕、
操作の腕で合計 30 件の選択結果を VM の値と照合する。任意のパターンの照合や
Rust による継続の再開回数の解析全体を証明したものではない。

[ScriptAnnotations](ScriptAnnotations.lean) は §4.2 の値の注釈を同じ表に加える。
型を互いに素な原子の集合とし、全原子を列挙できると仮定する。
列挙する原子の種類と数は固定しない。各注釈の上界を流入元へ伝えた後、
その辺を消して注釈した型を下界にも置く。`many` は任意個の注釈に対し、
解が元の制約と各位置での型の等式を同時に満たすものに一致することを示す。
`principal` は符号付き行を含む推論の必要十分条件を与える。
`handled` は上の実行条件に加え、値の変換が指定した事後条件を満たすなら、
変換後も同じ行の上界を使えることを示す。数値変換そのものと Rust の
型表現を原子に対応付ける過程は含まない。

[ScriptClauseTerm](ScriptClauseTerm.lean) と
[ScriptClauseProgram](ScriptClauseProgram.lean) は、型の付いた式から
一つの `catch` の表を作る。式は純粋な計算、操作の送信、再開、逐次実行、
分岐からなる。guard と各腕の式を調べ、操作の出所と `k` を呼ぶ位置を求める。
同じ `k` を複数回使える。通常終了の式と捕捉対象の計算には `k` を渡さない。
`Program.checked` は上の `handled` に必要な各式の行の条件を導く。
`Program.inferred` は外部の行の代入を許したまま、公開型が与える上界に
実行時の要求が収まることを示す。局所で送信する操作は生のまま行に入り、
その操作自身に対する許可があることを前提とする。

この式の範囲には外部の計算の呼び出しがない。外部の行に空を代入すると、
記号的な要約が空でなくても、除外済みの操作を引いた結果は空になりうる。
`residual_exact` はこの計算と行の解釈の同値を示す。`Program.bound` と
`Program.closed` は局所操作の許可と推論器の出力だけを前提とする。
任意の環境で要求は残余に収まり、残余が空なら値を返す。
[例](ScriptClauseExamples.lean)では guard の要求を外で二度再開して
異なる腕に進む。guard が `k` を呼ぶ場合には、次の同じ操作が外へ届く。
操作の引数と応答は自然数で表す。パターンの分類、純粋な関数、式の値型と
通常終了の処理は入力であり、再帰の停止性や Rust との対応は対象外である。

[ScriptRowHandlers](ScriptRowHandlers.lean) の `Filtered.projected` は、
全域の腕が捕捉する操作だけを除く辺を加えた場合も、任意の行を代入した解が
新しい境界を除いた最小解と一致することを示す。外側に負の重みがあってもよい。
対象は許可を付けずに渡すコールバック。腕自身の行と、再開に伴う元の行は
通常の包含辺で加える。[残余の上界](EffectResidual.lean)も参照。
保護を積み増す再帰辺、構文からの制約生成、Rust 実装との対応はこの定理の範囲外。

[ScriptRowPermissions](ScriptRowPermissions.lean) の `Filtered.summary_exact` は、
起点ごとに親の許可を指定した同じグラフを扱う。全経路で遮られた許可済みの
操作だけを例外として記録し、代入後にその操作の重み 0 の出現だけを除く。
この結果は、任意の符号付き行について新しい境界を除いた最小解と一致する。
`Covariant.absorbs`、`includes`、`reverse_iff` は §7.3 の二つの上界の合流、
包含、逆包含の必要十分条件を示す。`strict` は保護された出現と解除された出現を
一つずつ含む例で、逆包含が成立せず、全域の捕捉後にも保護側が残ることを示す。
経路ごとの行を構文から求める処理や、別の境界間の比較は対象外。

`Filtered.nested_forward` は途中の境界で保護された操作が、その内側の
減算の影響を受けず、元の重みで外に戻ることを示す。
[ScriptRowComposition](ScriptRowComposition.lean) は計算引数の出現と
消費側自身の出現を区別する。`Composition.conditional` は結果に届いた出現だけを
解除する。`exact` は入力ごとの転送条件を与えた場合の結果を、
`strict` は全て転送する通常関数への具体化を示す。
`apply_value` は評価済みの値を渡す場合に受け手の行がそのまま返ること、
`bypass` は直接の経路が同じ由来の条件付き経路を含むこと、`glob` は
全許可では新しい座標が 0 のまま受け手に届き、結果に別の行を加えないことを示す。
`staged` と `glob_staged` は `f (g x)` で `x` の計算から来る出現が
両方の受け手を通る条件と、各関数自身の出現が通る条件を区別する。
`handler` と `captured` は
捕捉済みの出現が復活せず、消費側自身の同じ操作が消えないことを示す。
`twice` は両者が同じ行であれば上界がその行になることを示す。
任意の関数本体からの転送条件の構成や実行器との対応は含まない。

[ScriptRowStages](ScriptRowStages.lean) は計算引数から各結果の矢印への
経路を個別に扱う。`Stage.project_exact` と `release_exact` は任意の符号付き行で、
一つでも通る経路がある出現だけを解除して受け手自身の行に加えることを示す。
経路がない場合（`absent`）と、全てを通す経路がある場合（`forwards`）を区別する。
`graph_exact` は一つの結果を観測する複数の入力元について、有限の
`Filtered` グラフ上の到達可能性で同じ条件を表す。

[ScriptRowProbe](ScriptRowProbe.lean) の `Stage.Probe.exact` は、計算を
渡す先がさらに別の計算を呼ぶとき、条件付きの辺を通れる根拠に有限の導出が
存在することと Horn 閉包の判定が一致することを示す。`no_self_support` は
その辺自身が唯一の根拠になる循環を排除する。Rust の
[`certificate/stages.rs`](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/stages.rs)
は未使用、捕捉、遅延、別の呼び出しを経る例から、経路の有無と操作ごとの
判定に用いた辺、問い合わせ、閉じた辺の集合を出力する。`Probe.certified`
で各問い合わせの答えを照合する。証明の入力は各判定用のグラフであり、
任意の Rust ソースからのグラフ生成、一般化や VM との対応は含まない。

[ScriptStageExecution](ScriptStageExecution.lean) は一つの結果までの経路と
shallow handler の実行を結ぶ。計算引数を評価しない場合と、指定の経路で評価する
場合を扱い、照合には許可と保護を反映する。捕捉時の腕には裸の継続を渡す。
再開後の出現を通す場合は、差し引きをしない経路を要求する。`Execution.singleton`
は操作一つの実行が `Trace.handle` と等しいことを示す。`absent` は経路のない
段階では引数を任意に取り替えても実行結果が変わらず、受け手自身の行だけで
十分なことを示す。`principal` と `graph` は、与えた行と経路の契約を満たす
全ての引数と受け手の実行を覆う上界が、`Stage.instantiate` の上位の行と
一致することを示す。入出力にそれぞれ一つ以上の値があると仮定する。
特定の関数が上界にある操作を必ず実行するという主張は含まない。

`Execution.dictionary` は `Dispatch.resolve` が選択した整数の method を
二度の浅い再開で包み、計算引数として渡したときの行を保証する。
[Rust の照合](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/prerequisites/consumers.lean.in)
は `dispatch8` と同じ辞書、要求、受け手とキーを使い、受け手の外側に二度の
再開を置いた例も検査する。計算を無視する、保護したまま渡す、捕捉を許す、
計算を無視して自身で送出する、の順に公開行は `[]`、`[ask]`、`[]`、`[ask]`
となる。`Consumers.projected` はこれらと条件付きの解除の対応、`Consumers.vm`
は実行結果 41、33、43、9 との一致を確認する。受け手の定義と保護の指定は
照合例で与える。任意の関数本体からこの実行形式を抽出する証明は未完である。

## スクリプトの shallow handler

[ScriptHandler](ScriptHandler.lean) の `first` は見えていて要求に合う最内の
有効なフレームを選ぶ。選択条件は引数で与える。`stack`、`shallow`、`wrapped` は
[不変配列のスタック](EffectStackDeck.lean) に捕捉したフレーム列を復元したとき、
その列内に再度合うフレームがなければ、通常の再開は外へ転送し、明示的に
巻き直すと再設置した handler が捕捉することを示す。`windows` は追加する記述子数を
数える。`multishot` は二度目の再開でローカル領域だけを復元し、外側の更新を
維持する。`unchanged` と `elide` は、捕捉から再開までの書き込みが全て
ローカル領域の外なら、その再開では復元を省けることを示す。領域の決定、
型検査、Rust の命令のシミュレーションは含まない。

[ScriptTail](ScriptTail.lean) の `parallel` と `rotate` は、末尾呼び出しの
引数の転送を扱う。書き込み先が重複せず、全ての引数を先に退避すると、
引数の入れ替えを含めて元の値を渡し、転送先以外の値は変えない。
`cost` は転送とジャンプの命令数が引数の個数の2倍に1を加えた数であることを示す。
引数式の評価、末尾位置の判定、型推論、ループ全体の実行時間は含まない。

[ScriptHandlerState](ScriptHandlerState.lean) は、明示的な再設置に渡す状態引数を
arm の連続領域に配置する。`staged` は転送元を領域外に退避すると順次コピーが
一括代入と一致すること、`restart_args` は計算の復元と応答の書き込みが
領域と交わらなければ引数が保たれることを示す。`compile` と `resume` は
任意個の引数と有限の要求木について、値を渡す意味論とレジスターに渡す意味論の
結果の木が一致することを示す。arm は通常の継続と新しい引数を渡す再設置の
どちらも複数回使え、ガードの不一致は引数を保持して外に転送する。
引数式の評価と型付け、Rust が領域の前提を満たすことの証明は含まない。

[ScriptStateRows](ScriptStateRows.lean) は、計算引数が一つで、残りが値引数の
関数について、各矢印の行と `ScriptHandlerState.execute` を結ぶ。
`Report.partial_empty` は検査に通ったグラフの途中の矢印に本体からの要求が
届かないことを示す。値引数の式自体の評価は対象外である。`Report.exact` は
最後の矢印の行が、すべての制約解に必要な出現と一致することを示す。
入力から除くのは保護されていない操作だけで、腕から送る同名の操作は別に加える。
`Program.execution` は、正常終了時の腕が値を返し、操作の腕が `Code` で書けて
被覆と行の条件を満たすとき、任意の有限の要求木と任意個の状態引数について、
実行の各要求がこの行に含まれることを示す。

[ScriptStateSource](ScriptStateSource.lean) は、自然数の状態を一つ持ち、
引数が `()` の操作にガードのない腕が一つある場合を扱う。再開の応答と
新しい状態は純粋な式で与える。足し算の両辺ではそれぞれ再開、再設置、送信が
できる。`Expr.correct` と `Decl.correspondence` は直接評価と `Code` への変換後の
実行の一致を示す。`Decl.execution` は式と行グラフの検査から直接評価の行を導く。

[ScriptContext](ScriptContext.lean) は `h (k a + 2)` のように、再開の後に
純粋な計算を行う引数を扱う。`unfold_request` は、浅い継続と、その結果に
関数を適用する計算全体の再設置を区別する。`correspondence` は、各回の
関数を捕捉済みの列の末尾に積む `ScriptHandlerState.execute` と要求木が
一致することを示す。通常の腕は列を適用し終えた値を一度だけ受け取る。
`sound` は腕からの送信も含む上界を与える。`principal` が最小性を示すのは、
腕が新たな要求を出さず、許可したのに行から引かなかった操作には腕から
外れる引数がある場合である。保護された要求はそのまま残る。

[ScriptContextSource](ScriptContextSource.lean) の照合では、
[Rust の宣言](../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/state/installs.rs)
から許可、操作、再開の応答、自然数の加算と乗算を取り出す。

[ScriptContextWindows](ScriptContextWindows.lean) は再設置ごとに計算を
逆順の列の先頭へ加え、通常の値が返ったときだけ新しい配列に展開する。
`capture` は内側が要求を転送するときに新しい設置で捕捉できることと、
保留した計算を一つの区間にまとめたときの復元量を示す。`simulation` は
展開後の実行と要求木の意味の一致、`principal` はこの実行に関する行の
最小性を示す。`link` は任意回の要求に対し、ループで応答を加算する場合と
元の要求木の評価が一致することを示す。

[検査](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/context.rs)
は特殊化前の各宣言で行の最小性を調べる。操作を二度呼ぶ例では、同じ宣言から
[テスト用に組み立てた命令列](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/context/image.rs)
を通常の VM で実行し、戻り値を Lean と照合する。
[VM の再開命令](../../crates/yu-core/src/recursive/branch/vm/handlers/context.rs)
は保留する計算をスカラーの評価、代入、同じ handler の通常出口への移動に限る。

[ScriptContextCode](ScriptContextCode.lean) は、保留した式と通常終了の腕の
初期化命令を記号実行する。`Block.correct` は、生の結果以外のレジスタが
任意の値を持つ場合でも、検査した命令列が元の式の値を返すことを示す。
`Image.correspondence` は各再開の応答と保留する計算、和の順序、通常終了の腕を
照合し、任意の要求木で `Windows.run` と直接評価が一致することを示す。
`Image.principal` はこの実行に対して宣言の行制約の最小性を引き継ぐ。

[ScriptContextRuns](ScriptContextRuns.lean) は、同じ命令列と入力スロットを持つ
計算が続くときに回数を記録し、通常終了時に一回ずつ実行する。
`push_correct` は、各回で生の結果以外のレジスタの値が変わっても、
回数を一つ増やすことが計算を一つ積むことに等しいと示す。
`Counted.correspondence` と `Counted.principal` は、検査を通った命令列について
任意の要求木での評価の一致と結果行の最小性を示す。Rust の VM は同じ
再開位置で、演算が生の結果と定数だけを使う場合にこの表現を使う。
腕の引数を読む場合は引き続き各回のレジスタを保存する。

[通常のコンパイラ](../../crates/yu-core/src/effect/nominal/syntax/script/effects/state/context.rs)
が出力した [命令の読み取り](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/context/project.rs)
では、実際の操作番号、応答、レジスタ、再開後の移動先を使う。
9 例で、呼び出しの追加前後の報告を比較し、二回の要求に対する任意の応答に
ついて引数の命令列と要求木の一致を調べる。`Image.program` と `Counted.program`
により、両方の評価を通常の VM で観測した結果と照合する。数値は自然数の加算と乗算に限る。
Rust の構文木・命令列からの取り出し、VM の全ステップ、減算、整数以外の数値、
応答式が別の要求を出す場合と保留した計算との組み合わせは証明に含まれない。

[ScriptReply](ScriptReply.lean) は `h (k e)` の応答 `e` を評価中に操作が起きる場合を扱う。
`install` は任意の要求木について、応答の残りを `k` につないでから処理することと、
先に `h` を設置して応答から処理することの一致を示す。`sound` は
`StateRows.Program` の検査を前提に、応答と再開先の行の和に対する上界を与える。

`Reply.Source` が扱うのは引数が unit、応答が自然数の二つの操作と、
通常の値をそのまま返す handler である。第一の腕は `h (k (p::op()))`、
第二の腕は `p::op` を受けて `StateRows.Source.Expr` を実行する。
`solves` と `unique` はこの再帰的な評価規則の解の存在と一意性を示す。
両方の操作を行から除き、腕が外へ出す操作がない場合、`source_principal` は
任意の入力行と評価規則の解について、結果を覆う最小の行が制約の最小解と一致することを示す。
保護された操作は残る。

[宣言の取り出し](../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/state/reply.rs)
は要求先と腕の操作を別々に記録する。
[照合](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/reply.rs)
は、呼び出しの有無で宣言と行の報告が変わらないことを調べ、通常の VM で
一回の再開、二回の再開、継続の破棄を試す。各結果を Lean でも検査する。
Rust の抽出処理、[再開の後に残る行の計算](../../crates/yu-core/src/effect/nominal/syntax/script/effects/reply.rs)、
[VM のフレーム操作](../../crates/yu-core/src/recursive/branch/vm/handlers/reply.rs)
と要求木の一般の対応は未証明である。

[ScriptCallbackState](ScriptCallbackState.lean) は、`h(f, k (f ()))` と `h(f, j n)`
の二つの腕を持つ handler を扱う。計算引数とコールバックにそれぞれの許可を
適用する。通常の値はそのまま返し、再設置では同じコールバックを使う。
`Report.exact` は検査に通った報告について、部分適用の行が空で、最後の矢印の行が
両方の入力から捕捉できる操作だけを個別に除いた和と一致することを示す。
`Report.execution` はすべての有限の観測に対する上界を示す。計算引数の行が
第一の腕を起動できる要求を含む場合、`Report.principal` はその上界の最小性も示す。
要求が再び同じ腕を起動し続ける計算の停止性は仮定していない。

別に `Transfer.closed` と `Transfer.least` は、関数の受け渡しを表すグラフから
各引数に届き得る値の最小の集合を求める。`Transfer.reinstall` は、到達可能な
引数から値を同時にコピーすれば、循環する入れ替えでもこの集合に留まることを示す。
`Transfer.Report.resume` は検査済みの候補表について、退避領域と引数領域が重ならず、
継続の復元で引数が上書きされないという前提で、コピーと復元の後も候補表が使え、
応答を渡した後の要求木が引数を直接渡す評価と一致することを示す。
[Rust 側の照合](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/callback_state.rs)
では、[宣言から取り出した二つの腕](../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/state/callback.rs)
について引数順 2 通りと許可 3 通りを組み合わせ、推論した行と具体的な応答を検査する。
また、交換、三つの引数の循環、一方向の受け渡しについて、候補表とグラフの
到達可能性を照合する。任意の Rust 構文木の抽出、複数の関数を入れ替える
handler 全体の行の最小性、VM の実行との一般の対応は未証明である。

[ScriptCallbackTransfer](ScriptCallbackTransfer.lean) は、関数が異なる許可を
持つ引数を通って戻る場合を扱う。`Routing.Table.dispatch` は、検査に通った
選択表の任意の有限経路について、元の関数が保たれ、経路上のすべての許可が
認める操作だけが見えることを示す。`residual` はこれを二つの腕の操作の差し引きに
適用する。各引数に呼び出し箇所があるとき、`exact` は、ある経路で外へ届く
要求を、保護済みの要求と到達可能な許可のいずれかが隠す要求で特徴付ける。
グラフ上の経路を対象とし、特定の計算がどの腕を何回起動するかは仮定しない。

[VM 命令との照合](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/callback_routes.rs)
は、二つの関数を交換する三つの宣言を対象とする。`Pack` の捕捉元、
`Select` の選択表、`Resume` の引数の順、`Open` に続く `Perform` の転送先を
取り出す。対象の親一つへの可視性を真偽に射影し、各引数の行に単独で
操作を代入した結果と、選択表から得た上記の条件を Lean で照合する。
任意のソースの抽出、値の変換、VM の二分探索やメモリ配置自体の正しさは
この照合からは導けない。

[ScriptFreshCallback](ScriptFreshCallback.lean) は、再設置のたびに前の関数を
捕捉し、その関数から戻った後に処理を続ける場合を扱う。`execute` は、
任意の有限の履歴と呼び出し元のスタックについて、履歴をたどってから順に
戻る計算と、入れ子の関数適用が同じ要求木を作ることを示す。
`principal` は、初期の計算と各段の後処理をそれぞれの行に収めるとき、
すべての有限の履歴を覆う最小の行がその和になることを示す。
個々のラムダが必ず前の関数を呼ぶかどうかはこの定理の対象外である。

[Rust 側の検査](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/fresh.rs)
は、引数の名前を変えて前の関数が第 1 または第 2 フィールドになる二つの
ソースをコンパイルし、`Recipe`、`Make`、`Resume`、`Open`、`Invoke` の
命令列から配置を取り出す。`Layout.invoke` は検査済みの配置で、
呼び出し先のレジスタを初期化しても、保存した時点の関数が再帰呼び出しの
引数になることを示す。抽出処理、制御経路の選択、Rust のメモリ管理、
任意のソースに対する推論と実行の対応は未証明である。

[ScriptPayloadCallback](ScriptPayloadCallback.lean) では、操作の引数を一つずつ
保存し、前の関数から戻るたびにその引数を用いて後処理する。
`Payload.correspondence` は、要求の途中でさらに要求が届く場合も含め、
任意の有限の観測で履歴をたどる機械と関数を入れ子にした評価が一致することを示す。
後処理の行が callback の行に収まれば、`sound` は計算引数と callback の
それぞれに許可を適用した行を上界とする。計算引数の行が最初の操作を
許す場合、`principal` は検査済みのグラフの解が最小であることも示す。

[宣言の読み取り](../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/state/callback.rs)
と [VM 命令の読み取り](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/payload.rs)
は、`h((\_ -> f () + n),k (f ()))` と、別の操作に定数で応答する腕を対象とする。
無注釈、親の指定、全許可の三つの宣言で、行グラフとレジスタ配置を取り出す。
`Image.restore` は前の関数の受け渡しと、再帰呼び出しから戻った後の二つの
オペランドを検査する。`Image.exact` はその配置による自然数加算を使い、
任意の行と任意の残りのレジスタ内容について行の最小性と評価の一致を示す。
Rust の抽出処理そのもの、符号付き整数全体、任意の命令列の制御の正しさ、
タプルやレコードを捕捉する場合の一般の対応は対象外である。

[ScriptStored](ScriptStored.lean) は、計算で得た一つの handler を複数の箇所で
使う場合に、各箇所の入力行を共有する。`Report.shared_exact` は、共有後の結果が
各箇所の結果と腕で発生する要求の和であることを示す。使う箇所が空でも腕の要求は
残る。一つ以上の箇所があるとき、`Report.shared_least` は共有後の結果が各箇所の
結果の最小上界であることを示す。`Source.Decl.stored` は任意の一箇所での有限の
実行をこの行で制限する。対象は前段と同じ宣言で、行の重みや利用箇所数に上限はない。

テストでは [Rust の構文木から取り出した腕](../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/state.rs)
と[同じ宣言の行グラフ](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/state.rs)
を Lean で検査し、外側への要求の有無と戻り値を VM と照合する。
状態引数を先に渡した場合は、別名から別の親の要求を渡す未実行の関数も含めて
二つの公開型の結果行を検査する。どの別名が同じ変数を指すかの判定や、Rust の
全宣言から共有制約を作る処理の正しさは、この照合からは導けない。
構文木からの取り出し自体の正しさ、任意の VM 命令列との一致、値型の推論や
負数を含む算術全体の意味はこの定理の範囲外である。

[ScriptShared](ScriptShared.lean) は、弱い型変数に関数や積を渡した後の
値の各位置と効果行に対して、同じ位置を使う箇所の対応表を受け取る。
`linked` は両方向の辺と代入の一致が同値であることを示す。`principal` は
値の下界と上界、符号付きの行の上界を同時に満たす解の存在を特徴付ける。
`Report.exact` では、[Rust のモジュール全体の行グラフ](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/shared.rs)
に具体的な操作だけを与えた場合に、出力の各操作が全解で必要かを検査する。
対応表をソースから作る過程と、構造の各位置を選ぶ過程は仮定に残る。

[ScriptAlternatives](ScriptAlternatives.lean) の `Branches.exact` は
[Rust から取り出した経路ごとの許可と差分](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/branches.rs)
を検査する。全経路で消える操作だけを差し引くと、各経路で保護と捕捉を
行った後の残余の和になる（`Path.residual`）。対象は一つ以上の経路があり、
各入力から結果まで行の依存が残る場合である。`cooccurrence` は、行の観測位置が
一致することと、名前を共有しても任意の入力行について各位置の和が変わらない
ことの同値を示す。表示と内部の行変数を区別する。

`Branches.execution` は、独立した効果源がない各経路のグラフを
`StateRows.Report` に戻し、選んだ経路の許可で実行した要求が合流後の行に
収まると示す。腕の条件は `Program.Valid` で、浅い再開と複数回の再設置を含む。
`Branches.correspondence` は、差し引いた操作に応答して毎回同じ handler を
付け直し、正常値はそのまま返す場合を扱う。各経路と入力の計算を独立に選べるとき、
任意の出力行が全実行の上界になることと、合流後の行を含むことが同値になる。
必要性の証人は、ある経路で転送される要求を一つだけ起こす計算である。
Rust からのグラフ抽出や分岐を実行する VM 命令列全体の正しさはこの検査に含まれない。

[ScriptApplication](ScriptApplication.lean) の `order` は、位置引数を順に適用すると
カリー化した呼び出しと要求木が一致することを示す。`dispatch` は、選択の計算が
返しうる全ての関数について入力と出力の行が契約を満たせば、選択を途中で中断し
再開しても、実行が選択の行と出力行の和に収まることを示す。`strict_necessary`
は、通常の関数が選ばれうる場合に入力の行全体を残す必要性を示す。

[ScriptSelected](ScriptSelected.lean) では、操作の腕自身が起こす要求も扱う。
`Decl.compile` は腕の式の解釈と、状態を持つ handler の命令への変換後の実行を
結び付ける。対象は引数が unit で整数を返す操作、ガードを持たない腕、正常値を
そのまま返す handler である。`identity` は空の腕の表が恒等関数として働くことを示す。
`Family.principal` は、検査を通ったグラフの各経路で制約上必要な出現の和が
投影した結果行に一致することを示す。`Choice.execution` は、真偽値を返す選択の計算が
指定した行に収まれば、実際に選んだ宣言の実行はその行と投影した結果行の和に収まる
ことを示す。

[ScriptSelectedLeast](ScriptSelectedLeast.lean) は、選択先の二つの宣言が
同じ操作を捕捉する腕を持たない場合を扱う。親が同じでも操作名が異なればよい。
`Choice.necessary` は、選択の計算で出る要求も、入力の計算で出る要求も、
いずれかの経路で外に出せることを示す。後者はその操作の腕がない側を選ぶ。
保護の重みは任意である。両者の行の和に腕からの送出を加えた結果について、
`Choice.principal` は各送出を起こせる腕に届く入力があるときの最小性を示す。
腕自身からの送出がなければ、`Choice.mixed` は任意の入力行と選択の行の和が
最小だと示す。これは普通の関数と handler の合流にも適用できる。
標準出力の終端での処理や外側の handler による捕捉は、この行を求めた後に行う。

[ScriptDisplay](ScriptDisplay.lean) は表示名の意味を、その名前を持つ各経路の
残余の和として定義する。`Report.exact` は検査した各位置で、任意の行を経路に
割り当てても表示前と同じ和になることを示す。`Report.together` はさらに
`compact` を満たすとき、同じ位置に現れることと表示名の一致が同値だと示す。
`Report.principal` は、腕が共通の操作を捕捉せず新たな要求も出さないとき、
結果に表示した行と選択の計算の行を合わせたものが実行の最小上界になると示す。
[Rust のテスト](../../crates/yu-core/src/effect/nominal/syntax/script/rows/display/witness.rs)
では、計算引数を一つ持つ関数の公開型から、引数と各段階の戻りの行変数を読み、
表示前の型の出現と対応させる。許可の構文や任意の型に対する表示器の正しさは
この証明には含まれない。

[操作の応答の表示](../../crates/yu-core/src/effect/nominal/syntax/script/rows/display/replies.rs)
にも同じ検査を使う。`Report.unionExact` は、各変数に任意の集合を割り当てたとき、
検査した各位置で変数の和が表示名の意味の和に等しいことを示す。
同じ操作の二度の出現が条件式の両枝にある例と、組の別々の要素にある例で、
表示前の応答変数と実際の文字列を照合する。前者だけが一つの名前になる。
型スキームの再利用時には個々の応答の制約が残る。

[Rust の照合テスト](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/selected.rs)
は、同じソースから取り出した宣言と行グラフを Lean に渡す。裸の再開、再設置、
複数回の再開、腕からの送出、同じ親の `get` と `post` の分担を含む 8 例で、
到達条件を満たす行の最小性を検査し、それぞれ 4 通りの VM の値と照合する。
後続の名前付き引数で関数を選ぶ 2 例では、任意の入力行がそのまま残ることと、
選択の効果を合わせた行の最小性を検査し、選択を二度再開した値を照合する。
引数と外側の観測器は Lean 側で
記述した。構文木からの抽出、任意の VM 命令列、整数の負数や桁あふれは範囲外である。

[ScriptArithmetic](ScriptArithmetic.lean) は、公開型の引数と `Div.out` に
任意の値の集合を与え、演算の引数と結果にどの集合が流れるかを調べる。
`Report.principal` は、検査済みの各点で与えた上界を満たす制約解の存在と、
公開型からその点に流れる値が上界に収まることの同値を示す。
各演算の実装を見つける手続きと、関連型の解釈はこの定理の外にある。

`Two.execution` は、操作の腕で二回の再開の結果を純粋な二項演算で結合し、
正常終了の腕で値をそのまま返す shallow handler を扱う。演算が引数の値集合を
保つとき、任意の有限の要求木に対し、保護、転送、再開、解除を経た実行が
検査済みの行と結果の値集合に収まる。
[Rust のテスト](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/arithmetic.rs)
は、同じ宣言から取り出した腕と値・行のグラフを渡し、具体例で VM の戻り値とも照合する。
構文木からの取り出し、需要を併合する Rust コード、数値変換、VM 全体の正しさは
この照合だけでは保証されない。

[ScriptQueue](ScriptQueue.lean) は Yulang2 の `std::control::nondet::once`
で使う継続の順序を扱う。分岐で右の継続を末尾に入れ、左の計算をすぐに進める。
失敗したら先頭の継続に移る。`exact` は任意の要求木と待機列から、最初の解、
解なし、または外への転送（継続と残りの列を含む）まで進めた結果が、リストの
末尾に追加する定義と前後 2 本のリストを使う実装で一致することを示す。
`charge` と `credit` は一つの実行経路で逆順に移す要素の個数を扱う。
同じ継続の複数回の利用では経路ごとに費用が発生する。
無限木全般の停止性、外部要求への応答、Rust の命令列への変換は含まない。

[ScriptOnce](ScriptOnce.lean) の `safe` は、外部要求へのすべての応答に
同じ待機列を渡し、任意の有限回の転送の後でも行と値の上界を保つ。
`execution` は [ScriptCollectorCheck](ScriptCollectorCheck.lean) の検査を
通った制約について、その上界が必要十分であることを示す。直接の計算引数には
値型の元を一つ仮定する。これに対し、`handling` は入力の上界を
`[nd, 'r]` とし、`reject` への応答を要求しない。これなら値型が空でも、
転送後に失敗する計算を使って行の必要性を示せる。要求木の表現には
到達不能な継続を埋める値が必要だが、その値は入力型に属さなくてよい。
`tree` は閉じた二択木のこの入力条件と、成功する全葉の値の条件を結ぶ。
`iteration` は `(each xs).once` で引数の計算が
自然数の有限列を返す場合を扱い、空列が使えるため要素型は空でもよい。
分岐で先に試す応答は 0 とする。`first` は純粋な列に対する結果を
`List.head?` に結び付ける。

Rust からは局所関数を使った handler、`nondet::once`、`.once` の
三つについて、出力した制約表を検査し、各三通りの二択木の観測を
VM の答えと照合する。二つの継続を保存してから失敗する木では、
先に保存した方が 6、後が 5 を返す。`(each xs).once` では局所の要求も
検査し、空列を含む四つの列の答えを照合する。ソースからの制約生成、
キューを使う任意の関数がこの方針に従うこと、VM の実装は証明に含まない。

[ScriptFair](ScriptFair.lean) の `exact` と `fair` は、解の列を引数の位置で
入れ替えたときの各観測を [LogicFair](LogicFair.lean) の `interleave` に結び付け、
各解の出現位置の上界を与える。`overlap` と `same_code` は、同じコードを再開して
局所変数の位置が重なる場合の復元順と、呼び出し元へ戻る時点の値を扱う。
列の各要素を計算できることが前提で、個々の計算の停止性や VM への変換は含まない。

[ScriptCall](ScriptCall.lean) は、呼び出し先が呼び出し元と同じレジスタを使う
場合を扱う。`enter` は退避した値からの引数の転送、`forward` は復帰先を越えた
handler 探索、`replay` は再開ごとの戻り値と局所変数の復元を示す。
`writes_count` が数えるのは、通常の一往復での退避、初期化、引数転送、復元、
結果の書き込み先の数。捕捉時の追加コピー、引数式や関数本体の評価は含まない。
`enclosing` は、継続内の復帰が書き戻す領域を全て退避範囲に含めれば、
古い呼び出し元の値が再開元に混入しないことを示す。`once` は一つの関数内の
呼び出しと要求を頂点とし、どの頂点からも次の頂点に到達できない場合、
再帰部分も含む実行で要求が高々一度であることを示す。同じ位置への再到達も
除く。経路を覆うグラフと各位置で一度だけ生じる要求を仮定する。

[ScriptBind](ScriptBind.lean) は、外側に無限に解があり、各解から作る列に
少なくとも一つ解がある場合を扱う。`stable` と `unfold` は、0 始まりの位置
`k` の観測には先頭の `k+1` 列で足り、先頭列と残りの列の再帰的な交互合成に
一致することを示す。`fair` は列 `i` の位置 `j` の解が、全体の先頭
`2^i × (2j+1)` 個に含まれることを示す。解を得るまでの時間の上界、
空列を含む無限列、ソースのコンパイルと実行の一致は範囲外。

[ScriptEscape](ScriptEscape.lean) は、handler の節が返す関数を生成位置のタグと
環境で表す。`exact` と `size` はタグを照合して取り出せる値と保存する項目数を示す。
`escape` と `twice` は、解決済みの継続を環境から読み、任意の呼び出し元へ
浅い復帰先を設けて再開できること、二度の再開で共有部分だけが前の更新を引き継ぐ
ことを示す。節の探索、自由変数の抽出、Rust の命令列の検証は範囲外。

[ScriptReturn](ScriptReturn.lean) は、腕の結果が再設置の戻り値そのものとなる場合を
扱う。`Direct.exact` は、要求木の全ての戻り値が述語を満たすことと、到達した
正常終了または再設置以外の腕の戻り値がその述語を満たすことの同値を示す。
`covered` により、生成位置の表にはこれらの腕が作るタグを含めればよい。
`dispatch` は、表がそれらを含むとき、状態引数をセルで渡す実行でも、表を通す選択と
最終的なタグと環境を直接使う選択の結果が一致することを示す。再設置した結果を腕の中で呼ぶ場合や、
構文から末尾位置を判定する手続きは対象外である。

[ScriptReentry](ScriptReentry.lean) は、腕が再設置で得た関数を呼び、その結果を
使って別の関数を返す場合も扱う。`missing` と `selected` は、完成した表から
既知のタグを除いた位置だけを追加の分岐に送ると、環境を含めて直接呼ぶ場合と
同じ関数が選ばれることを示す。`execution` は、正常終了と各腕が表の範囲に
収まり、関数が潜在行を守り、裸の再開・腕の要求・転送が出力行に収まるという
仮定の下で、入力行を満たす任意の要求木について直接実行と分岐を使う実行が
一致し、結果も出力行と表を満たすことを示す。

[Rust の検査](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/reentry.rs)
は、二度再開する例の `Pack`、`Route`、`Open` から生成位置と整数の保存位置を
取り出す。追加の分岐が同じ結果セルと復帰先を使うこと、公開型で行が空になることを
Rust 側で検査する。生成した Lean の `ReentryChecks.faithful` はこの表で
同じ操作を任意回要求する木を扱い、`observed` は二度の要求と最後の適用で
VM の観測値 `25` と一致することを示す。腕と加算の意味は手で記述し、整数以外の
捕捉値は抽象化している。構文からの変換、任意の命令列、制約からの行の導出を
この検査だけで保証するものではない。

[ScriptCapturedCall](ScriptCapturedCall.lean) は、再設置が返した関数を捕捉して
呼び出す場合の、関数と評価済みの引数の転送を扱う。`inputs` は、元のセルと
転送先が重なっていても、凍結した呼び出し元から二つの値を渡せることを示す。
`bound` と `contract` は、分岐と復帰後の処理を含む有限の呼び出し木の各要求が
潜在行に属するとき、各応答に対する結果が `ScriptReentry` の潜在行の仮定を
満たすこと、直接渡す意味と退避して渡す意味の一致を示す。
[Rust の検査](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/captured.rs)
は四度再開する例の再帰呼び出し命令から転送元、転送先、復帰先、ローカル領域を
抽出する。`CapturedChecks` は抽出した位置での転送と復帰を任意のセルの値について
検査し、この例で整数の計算を四段展開したモデルと VM の結果 `31` を照合する。
各段の演算は手で与える。任意のプログラムからの木の生成や停止性は対象外である。

[ScriptHost](ScriptHost.lean) は標準の `out::write` を処理する終端を扱う。
`dispatch` は、浅い handler を通した後で終端に渡す意味と、捕捉に失敗した
書き込みをその場で処理して同じ handler の下で続ける意味の一致を示す。
`checked` はパターンの網羅性、腕の行、正常終了の行から終端で残る行の上界を
導く。`final_output` は有限の操作列で、外に出る要求が標準出力だけなら
出力列と結果が得られることを示す。`execution` は `ScriptReentry` の契約を
仮定してその実行結果にも終端の規則を適用する。

[ScriptSequence](ScriptSequence.lean) は、返答が `()` の操作を一つ捕捉し、
正常終了時に値をそのまま返す handler を扱う。ガードのない腕に送出、
裸の再開、同じ handler を設置し直す再開を任意の順序で並べられる。
`correspondence` は任意の深さと入力行、その行に収まる任意の有限な
要求木について、腕の解釈と `StateRows.Program` の実行の一致を示す。
`link` は各送出の保護と腕の命令列を照合し、出力を終端で処理した後の
残余行を与える。

[ScriptSequenceLeast](ScriptSequenceLeast.lean) の `principal` は、
行グラフと腕の検査が成功したとき、推論した行が入力行に収まる**すべての**
要求木を処理するのに必要な最小の行になることを示す。腕から新たな操作を
送る場合は、その腕に届く保護されていない要求を入力行が許すと仮定する。
届かない腕の効果も型に残りうるためである。捕捉対象が裸の再開で外へ出る
ことは、同じ操作を二回送る要求木で示す。個別の実行で最小行の全操作が
発生するとは限らない。

[Rust の検査](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/host.rs)
は 10 例で、[宣言の構文木](../../crates/yu-core/src/effect/nominal/syntax/script/rows/sequence.rs)
と [VM の命令](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/host/image.rs)
を別々に読む。計算引数と `()` を引数に取る関数の潜在行の両方を使う。
捕捉先がない直接出力は、該当する腕のないことを確認して外に届く送出に写す。
`HostChecks.Seq*` の `activated` は、具体化した行が制約の全解に共通する
要求と一致することを示す。`precise` では各例の入力行について上記の到達条件を
検査し、最小性まで示す。`output` は、送出順に文字列を連結したバイト列が
VM の標準出力と一致することを検査する。

これらの検査は Rust が出力した数値表から始まる。パーサー、名前解決、
`Display`、文字列の取り出し、命令の読み取りと直接出力の変換は信頼する。
入口の呼び出し式全体、任意の VM 命令列、ホストの入出力エラーについての
証明は含まない。

[名前つき引数での選択](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/host/choice.rs)
では、`{on=true}` を受け取って書き込みを捨てる関数と恒等関数を選ぶ。
選択式から抽出した二つの宣言と行のグラフについて、`merged` は両者の
結果行を合わせると任意の入力行がそのまま残ることを示す。`residual` は
選択用の計算と位置引数の計算がそれぞれの行に収まるとき、選択後の実行に
終端を適用した残余行の上界を与える。`selected` は選択を二度再開し、
その間に目印の一行を書く例で、二通りの腕の順序に対して VM と出力順を
照合する。選択用の要求と外側の腕は手で与え、単位値の応答を 0 とする。

[ScriptDispatch](ScriptDispatch.lean) は、節の戻り値の生成位置からシンボル名を
引く表を仮定する。`selected` と `unpack` は、同じ名前を返す生成位置が複数あっても、
選ばれた位置の環境をその名前の節に渡すことを示す。`covered` は、列挙した生成位置が
返す名前に全て節があることと、その全ての値について選択に成功することの同値。
`recursive` は再帰呼び出しで後から加わった生成位置も、同じ名前で同じ引数列を
受け取る代表位置に写せれば、選択結果が保存されることを示す。生成位置の列挙、
レイアウトの一致の検査、payload 内部のパターンや guard の網羅性は含まない。

[ScriptSuffix](ScriptSuffix.lean) は、再開後に残る要求を制御フローグラフ上で扱う。
`exact` と `residual` は捕捉地点の直後からの探索が、そこから一辺以上たどれる地点と
その要求をちょうど拾うことを示す。`loop` は同一地点への再訪を閉路で特徴付ける。
`cost` の上界は探索1回で取り出す項目数について、開始地点列の長さと辺数の和。
入力グラフの構築、入れ子の継続を含む実行に対する近似精度、推論全体の時間は対象外。

[ScriptMultiplicity](ScriptMultiplicity.lean) は、一つの操作または操作の集合について、
行の各点で要求が何回起こり得るかを 0、1、2 回以上に分ける。逐次実行は和、
分岐は最大値をとる。ループの反復回数は任意の自然数とし、閉路の有限展開も許す。
`exact` は、更新列を再生した解が閉じていれば、任意の点と 2 以下の任意の
閾値について、その閾値に達することと、グラフ上でその回数の要求を導けることが
同値だと示す。`execute` は、最初と以降の応答をそれぞれ固定したときに、
全ての導出に現れる応答を受け入れる条件をこの解で特徴付ける。

[ScriptShallowClient](ScriptShallowClient.lean) では、操作は一つで、
最初の要求には内側が、以後は再設置する外側が応答する。各 handler は指定した
応答列の各値で継続を再開する。継続の先の計算は応答に依存してよい。
`Client.exact` は、グラフから導ける回数を上限とする全ての型付き計算が
結果型を保つことと、解で必要とされた応答を受理することの同値を示す。
内側が再開しないときは外側の応答に条件が付かない。`Client.published` は内側が
一度以上再開し、公開型の変数の有無が二つの閾値と一致するときの同値を与える。
個々の計算が実際に返す値の最小型を求める定理ではない。

[Rust の照合テスト](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/multiplicity.rs)
は、単一の操作を数えた一般化前のグラフ、求解中の更新列、一般化した行の反復情報を
渡す。分岐、逐次実行、ループ、再帰、fold の両段を含む 9 例で、検査した解と VM の応答列を照合する。
別の 4 例では両枝で要求を 1 回または 2 回行う。呼び出しのない関数の公開型から
内外の応答に対応する入力変数を取り出し、結果に残った変数について
`Client.published` を適用する。両枝を実行した結果も検査する。
Rust がソースから作るグラフの忠実性や、任意の VM 命令列と実行モデルの対応、
複数の操作や保護を含む行についての回数の最小性は対象外。

[ScriptReplay](ScriptReplay.lean) は、符号付きの要求木に対する標準の
`JunctionEffects.run` を扱う。`Fits` は 0 と 1 では経路ごとの回数の上界を表し、
2 以上は回数を制限しない。`Replay.guard` は、順序付きの各部分に上界と
選択を起こし得るかの証拠があるとき、最初に選択し得る部分以降を反復として
数えれば十分だと示す。捕捉できない操作と `ret` だけなら反復を始めない。
`Replay.checked` は求解の検査が成功し、解がこの上界を覆うことを仮定する。
`Replay.iteration` は fold の初期値を一回分、カリー化された関数の
両段を反復として数える。各段の上界は仮定する。

[ScriptReplaySource](ScriptReplaySource.lean) では、外部への一種類の要求、
`or`、`and`、`ret`、何もしない命令を並べ、最後に真偽値を返す。
応答の値を記録し、その値には分岐しない。`Block.accepted` は上のグラフ検査と
上界の条件から、内側と外側の応答について必要な型を検査すれば実際の応答も
すべてその型に入ることを示す。[照合テスト](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/multiplicity/replay.rs)
は 9 例の命令列と Yulang の式を組にして生成し、Rust のグラフから求めた上界、
行での反復の有無、VM の応答列と真偽値を Lean で照合する。

[ScriptReplyFold](ScriptReplyFold.lean) の `LastReply.projected` は、毎回の応答を
次の累積値にする fold を扱う。内側が一度以上再開し、外側が毎回再設置され、
要素型に値がある場合、任意長の入力全体で得られる値は、初期値、内側の応答、
外側の応答の和集合にちょうど一致する。二度の要求がグラフで可能であり、
公開型の変数が検査済みの回数に対応することを仮定する。照合テストは要求を
一段目と二段目に置く二例でこの仮定を検査し、長さ 0、1、2 の実行結果も比較する。
任意の callback の結果型が最小であること、Rust の構文解析やソースからの
順序の抽出が常に正しいことは、これらの定理に含まない。

[ScriptShots](ScriptShots.lean) は任意の署名の符号付き要求木で、通常終了時には
値をそのまま返す handler を扱う。`Plan` は再開せずに値を返すか、裸または再設置した
継続を一度呼んで、その結果に応じて次を決める。腕自身が独立に要求を発行する場合は
含まない。`Shots.shallow` はこの実行と `Tree.shallowHandle` の一致を示す。
操作ごとに、複数回呼べるか、一回以下である証拠を持つかを区別する。
`Shots.isolated` はある種類の要求が捕捉時の一回しかない場合、腕が継続を
何度呼んでも残りの回数は 0 であることを示す。`Shots.preserve` は捕捉可能で
複数回再開し得る地点の後だけ、上界が 2 未満なら残りの負担を 0 とする。
`Shots.checked` は各部分の上界と捕捉可能性を示す `Ordered`、グラフの検査成功、
およびその解が順序から得た上界を覆うことを仮定して、実行後の回数を保証する。

[ScriptShotSource](ScriptShotSource.lean) では `ask` の応答を記録し、`pick` の腕で
一度または二度再開する。二度なら結果を足す。`Source.accepted` は解に沿って
内側と外側の応答を型検査すると、観測した全応答がその型に入ることを示す。
[照合テスト](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/multiplicity/shots.rs)
は腕 6 通りと要求列 3 通りを組み合わせ、呼び出し前のグラフ、求解中の更新、
一般化した反復情報、VM の出力と返り値を照合する。テストは元の式と命令列を対で
生成する。任意の Rust 構文木からこの対応を構成する証明や、任意の行グラフで
継続の経路を重複と判定する処理の正しさは含まない。

[ScriptArmEffects](ScriptArmEffects.lean) は、腕自身が要求を発行してから
再開したり、再開の結果を受け取ってから別の要求を出したりする場合を扱う。
`Effects.shallow` はこの実行と `Tree.shallowHandle` の一致を示す。
`Effects.visit` は、一回の腕の実行が出す要求の上界と、引数の計算から
届く要求の上界を別々に扱う。腕が handler を再設置しても、引数から
捕捉できる要求が高々一つなら、腕自身の上界は一回分で足りる。
再設置と二回以上の捕捉が両方あり得る場合は、正の上界を 2 で飽和させる。
2 は任意回を許す。捕捉がなくても腕の一回分は上界に残す。
`Effects.checked` は二つのグラフの検査成功、各腕の制約 `Local`、引数の
順序の証拠 `Ordered`、入力側の解が捕捉回数を覆うこと、出力側の解が
これらの上界の和を覆うことを仮定して、処理後の要求回数を保証する。

[ScriptArmSource](ScriptArmSource.lean) では `pick` の腕に入るたびに一度
`ask` を発行する。任意の `pick` と `ask` の列について、`Source.accepted`
は上記の二つのグラフを使い、型検査で許した応答だけを観測することを示す。
[Rust との照合](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/multiplicity/bodies.rs)
は一度または二度の再開と要求列 5 通りを組み合わせる。型推論が出した二種類の
初期値、更新列、腕を繰り返す判定、公開型に保存した反復情報を検査し、
VM の応答列と返り値を Lean の実行と照合する。入力は同じテストが生成する
ソースと要求列の組に限る。任意の構文木の変換、guard の失敗後に進む次の腕、
キューに保存した再開、任意の Rust の実行列への対応はこの照合に含まない。

[ScriptGuardDispatch](ScriptGuardDispatch.lean) は一つの操作に対する腕の列を扱う。
`Table.correct` と `Search.shallow` は、上から順に guard を試し、最後まで
失敗した場合は外に要求を送り、外からの応答で handler を再設置する実行を
`Tree.shallowHandle` に対応付ける。腕自身の発行回数と継続の再開回数について、
それぞれ guard の上界に、本体と残りの腕の上界の大きい方を足す。転送先には
再開一回分を見込む。`Search.checked` は `Search.Valid`（各部分の上界、
転送する操作の費用が 0、複数回の再開の記録など）と、二つのグラフの
検査成功、`Ordered`、入力の捕捉回数と出力の費用を解が覆うことを仮定する。

[ScriptGuardSource](ScriptGuardSource.lean) は任意の `pick` と `ask` の列と、
定数、再開結果の比較、`ask` 後の失敗を guard とする任意長の腕の列を扱う。
転送先は捕捉できる `pick` に `true` を返す。`Source.accepted` は、
捕捉回数の上界と、計算した費用を覆うグラフの解を与えたとき、その解で
許可した応答だけが観測されることを示す。

[ScriptGuardSyntax](ScriptGuardSyntax.lean) の `Syntax.correct` は、この署名の
任意の要求木と任意の腕の列について、ソース順に腕を試す実行と、回数を
見積もるために組み立てた表による実行が一致することを示す。`Syntax.accepted`
はこの一致を使い、直接実行したときの観測にも上記の保証を与える。
[テスト用の変換](../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/state/guarded.rs)
は `work` が呼ぶ関数を解決し、計算引数、腕の列、継続の引数、標準の `say`
と操作の識別子を調べる。計算は末尾に 1 を返し、腕は 4 を返すか、必要なら
一度 `ask` を観測して `true` で再開する。比較に使う再開の引数は `false` とする。
[照合テスト](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/certificate/multiplicity/guards.rs)
は 12 例で変換した式と公開型に保持した再開と再訪の判定、操作の識別子、
グラフの解、VM の応答列と返り値を照合する。構文木を読む Rust コードの
正しさ、キューに保存した継続、任意の VM 実行との対応は証明していない。

[ScriptPermission](ScriptPermission.lean) の `dispatch` は callback の経路上の
許可を共通部分にまとめた捕捉判定と、[元の衛生性の判定](EffectVisibility.lean)
が同値であることを示す。`later_argument` は、先に渡した関数と後から渡した引数が
同じ操作を発行する場合を扱う。先の経路で保護された関数の要求を捕捉できなくても、
後の引数の要求は、その引数が通った経路で許可されていれば捕捉できる。
[実行例](../../crates/yu-core/tests/script_apply.rs)では呼び出し元と内側の二つの
handler を区別する。Rust が返り値の各要素で復元する境界の選択は別途検証を要する。
`forward_same` は同じ許可で計算引数を何度渡し直しても、
前後の経路を保つと、その先での捕捉判定が同じであることを示す。重みそのものの
一致や、呼び出しごとに異なる計算を渡す場合は含まない。
`protected_remains` は後から任意の経路を付けても
一度拒否された親を見せない。`recursive` と `recursive_layers` は、保護された要求が
再帰の復帰先を越えるとき、経由した呼び出しが追加した handler だけを既存の
除外集合に加えることを示す。ソースからの経路と handler の位置の抽出は含まない。

## 基本型の別名

[TypeAlias](TypeAlias.lean) は解決済みの名前を頂点として、`type a = b` から
`b` を始点、`a` を終点とする辺を作る。基本型に入る辺がなく、各別名の定義が
一意なとき、`same` と `unique` は別名と参照元が同じ基本型を指し、その型が
一意なことを示す。`exact` は全別名の解決可能性を到達可能性の検査に帰着する。
`bound` はキューから取り出す回数を基本型と辺の数の和で抑える。
構文からの名前解決、隣接リストの構築、ハッシュ表の探索は含まない。

## 計算で得た関数と弱い型変数

[WeakCalls](WeakCalls.lean) は、同じ型変数を共有する使用箇所のグループを受け取る。
`models` は各グループの先頭と残りを双方向の辺でつなぐことと、全員が同じ型を
持つことの同値を示す。`exact` と `offers` は [区間推論](UnionInterval.lean) の
受理条件と射影の主定理をこの制約まで拡張する。原子の集合は型パラメータである。
`size` は追加される辺の数を使用箇所の延べ数の 2 倍以下に抑える。
構文からのグループの抽出、SCC の実装、Rust の命令列への変換は証明に含まない。

## パターンの選択

[PatternChoice](PatternChoice.lean) の `commits` は、各選択肢が入力から束縛を返す
部分関数であるとき、最初に成功した選択肢の束縛でガードを評価し、偽なら次の腕へ
進むことを示す。`shared` はすべての選択肢が同じ入力を束縛するとき、条件の論理和と
一つのガードで結果を計算できることを示す。`bound` は照合関数の呼び出し回数を
選択肢の数で抑える。照合関数の内部、束縛する名前の検査、VM への変換は含まない。

## 文字列の照合

[Rule](Rule.lean) の `seq_exact` は各項目の照合関数を与えたときの連接と
捕捉を導出規則に対応付ける。`suffix` は、各項目が接頭辞を消費するという
仮定の下で、成功時に残る入力が元の入力の接尾辞であることを示す。
`exact` と `committed` は、最初に成功した選択肢で入力を使い切った場合に限り
全文の照合が成功することを示す。`cost` は項目の照合関数の呼び出し回数を
構文上の項目の総数で抑える。各関数の内部にある文字列の走査、反復、
入れ子の parser の実行、Rust の VM への変換はこの上界の対象外である。

## 公開名と分割代入

[ModuleScope](ModuleScope.lean) の `allowed` は字句的な参照、同一 band、別 band の
可視性を扱う。`nearest` は、各スコープでの宣言と一括インポートの照合結果が
与えられたとき、内側から最初に見つかる定義または曖昧さが探索結果になることを示す。
`frames` が数えるのは調べるスコープの数であり、ファイルの読み込み、
インポートの展開や各スコープ内の探索のコストは含まない。

[ScriptRowModules](ScriptRowModules.lean) は、到達可能な同一 band 内の
モジュールと各スコープでの照合結果を与えて、宣言番号から行を具体化する。
`aliases` は同じ宣言に解決した参照を同じ位置で具体化した結果の一致、
`all_linked` はすべての参照が解決したときに限り一括で具体化できることを示す。
`exact` は仮引数の行をずらし、捕捉した行を共有して得た符号付き行への所属が、
宣言側の包含グラフのすべての解で成立することと同値であると示す。
名前空間の構築、グラフを生成する処理、具体化先の番号の割り当て、
ハンドラーによる変換と Rust 実装の検証は対象外。

[Binders](Binders.lean) の `exports_exact` は、宣言から公開名を抽出する関数を
与えたとき、重複検査の成功と公開名の一意性が同値であることを示す。
`exports_cost` は集合への問い合わせ回数を宣言数で抑える。集合自体のコストは含まない。
`Plan.exact_binding` は、評価済みの値に部分的な射影を適用して名前を順に集める
積パターンについて、検査と束縛の成功が、構造的な照合結果と名前の一意性に
一致することを示す。構文からの射影の決定や、既定値の副作用は対象外である。

## 反復と脱出

[ScriptSurface](ScriptSurface.lean) の `application` と `nodes` は、解決済みの
呼び出し木で、パイプの引数の位置と `do` の継続への参照を通常の呼び出しに
変換しても、解釈結果と節点数が変わらないことを示す。継続自体は引数として与える。
`half_open` と `visits` は、整数の半開区間を上端が 1 小さい閉区間で扱ったときの
反復条件を示す。`assigned` と `selected` は、候補集合に含まれる参照を条件に応じて
選んだとき、その位置だけが更新されることを示す。構文からの名前の解決、
参照の effect の推論、スロットや分岐への変換はこの定理の範囲外である。

[ControlCode](ControlCode.lean) は §3c の制御を、束縛先の識別子が決まった後の
列、条件、反復、スコープと脱出について扱う。`repeat_size` が示す命令数は
本体の命令数に 1 を加えた値である。`closed` は、すべての脱出に対応する
スコープがあることを両分岐で検査し、元の有限の評価が与えられれば、
外に脱出せずに同じ状態でコードの終端に達することを示す。
作用と条件判定の意味は引数である。これは一方向のシミュレーションで、
ソースからの label 解決、任意の `Fold` の特殊化、停止性は含まない。

## 末尾呼び出し

[UnionTailFrame](UnionTailFrame.lean) の `Specialize.Frame.same` は、読み込み済みの
スカラー命令について、戻り先を必要としない呼び出しを行き先と引数に置き換えても、
どの深さでも結果が変わらないことを示す。`chain` では連続する末尾呼び出しの数だけ
論理上の深さを消費する。`compiled` は単相化に成功して対応する入口がある場合に、
元の式の結果との一致と戻り値の型を保証する。
対象は Lean の構造化命令である。Rust の平坦な命令の判定、実際のメモリ使用量、
スクリプトから再帰群を抽出する処理は含まない。

## 再帰する arm 集合

[UnionAgain](UnionAgain.lean) の `Again.Source.end_to_end` は、§3.7 と §3c.5 の
パターンのテストと束縛先が解決済みのスカラー関数を扱う。各 arm 集合は一つの
宣言を持つ。`again` はその宣言に戻り、呼び出しの後に計算が続いてもよい。
ガードはパターンが合ったときだけ評価する。型検査は両側を調べる。
全宣言の型付け可能性とファイル生成の同値、入力ごとの最小の戻り値の型、再読込後の
任意の深さでの実行結果、伝播の取り出し回数、命令と呼び出し先の個数の上界を示す。
パターンからテストへの変換、字句的な名前解決、外部の値の取り込み、`catch` の
継続の再適用はこの定理に含まない。

[IntegerCoverage](IntegerCoverage.lean) の `exact_coverage` は、ガードのない整数
パターンが全整数を覆うことと検査成功の同値を示す。単一点、片側に上限や下限のない
範囲、両端を含む範囲、全域を扱う。`bound` は整列後の走査回数だけを数える。
[UnionIntegerCase](UnionIntegerCase.lean) の `Again.Integer.Program.complete` は
全宣言の網羅性と型付けをファイル生成の必要十分条件とする。`execute` は生成された
整数の入口を使い、先頭からパターンとガードを調べた結果と単相化後の結果の一致を示す。
`integer_input` は、少なくとも一端を指定した整数範囲が、数値演算の精度の選択に
かかわらず入力を整数に制約することを示す。`..0` と `1..` で分けた腕に
`again` で有理数や浮動小数点数を渡す例を [照合](../RunUnion.lean) に含める。
引数は解決済みのスロットである。

[IntegerCoverageCost](IntegerCoverageCost.lean) の `MergeWork.comparisons` は
比較を数えるマージソートが `List.mergeSort` と同じ列を返すことと、要素数を
`m` として比較が `m × (m.log2 + 1)` 回以下であることを示す。
`Again.Integer.Program.compile_cost` は、宣言数と腕数の合計を `N` とすると、
網羅性検査における宣言の訪問、腕から行への変換、ガードによる除外の判定、
範囲の取り出し、整列時の比較、整列後の走査の合計が `N × (N.log2 + 5)` 以下で、
計数の有無でコンパイル結果が一致することを示す。検査の途中で失敗する場合も含む。
リストの分割やコピー、任意精度整数の桁数に応じた費用、後続の型推論の時間は含まない。
[Rust の網羅性検査](../../crates/yu-core/src/effect/nominal/syntax/branch/decision/pattern.rs)
は参照の配列を標準ライブラリの `sort_unstable_by_key` で整列するため、この比較回数の
定理は Rust の整列処理には適用していない。
