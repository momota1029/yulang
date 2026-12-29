# 型推論の核と effect の検証

Draft · 2026-12-13。言語仕様の追加決定は含まない。

## 証明の入口

[`import Fresh`](../Fresh.lean) でこのディレクトリの証明をまとめて読み込める。
[監査](Audit.lean) も同じ入口を使う。リポジトリ直下から次の順に検証する。

```sh
cd lean
lake build Fresh --wfail
lake env lean --trust=0 Fresh/Audit.lean
```

空のビルド先からまとめて検証する場合は、リポジトリ直下で
`sh lean/Fresh/check.sh` を実行する。`--rust` で Rust との照合を加え、
`--jit` で Cranelift に対応する例をネイティブ実行でも照合する。
`run_program` の単相化したプログラムは VM で照合する。

リストを返す[浅い handler](ScriptCollectorCheck.lean)、
[保存した継続で最初の解を探す handler](ScriptOnce.lean)、
[送出と再開が混在する腕](ScriptSequence.lean) と
[`each` を使った走査](ScriptIteration.lean) については、Rust がソースから
作った制約と VM の実行例を Lean で再検査する。上の `--rust` と `--jit` の
どちらにも含まれる。この検査だけを実行するには、`lake build Fresh --wfail`
の後、リポジトリ直下で次を実行する。

```sh
(
    set -eu
    work=$(mktemp -d)
    trap 'rm -rf -- "$work"' EXIT
    YULANG_COLLECTOR_REPORT="$work/Collector.lean" cargo test --locked -p yu-core \
        --features syntax --lib check_collector_graphs
    cd lean
    lake env lean --trust=0 -DwarningAsError=true "$work/Collector.lean"
)
```

送出と再開の例を一つ追加して調べるには、上のコマンドを実行する前に
`export YULANG_SEQUENCE_SOURCE=/path/to/example.yu` と指定する。
次のように、要求を送る関数、handler、両者を適用する入口の三つを順に公開する。

```yulang
our fire ()={print "α"; say 20; print "β"; say 30}
our observe (job:[out] _)=catch job: out::write _,next -> {print "〈"; next (); print "〉"; observe(next())}
our entry ()=observe (fire ())
entry ()
```

対象は分岐のない送出列と、ガードのない一つの腕に限る。文字列のリテラルを
渡す `print`、整数を渡す `say`、`()` を受け取り `()` を返す操作、裸の再開と
同じ handler の再設置を扱う。範囲外の例は検査を失敗させる。
出力された制約表と実行結果の検査範囲は[証明の一覧](Coverage.md)に記載する。

再帰群の型推論から実行までの共通の入口は
[Returns.Program.end_to_end](UnionProgramProof.lean) である。
[入力](UnionProgramSource.lean) は単引数関数群で、名前、式の位置、handler の文脈に番号を付け、
操作の印、可視候補、タグの宣言、各腕の呼び出し先を与える。dot の選択結果や戻り値の親は与えない。
例えば `just ((fire n).decode.run.finish)` では、再帰する `fire` の全出口を使って
role と浅い handler を選び、呼び出し側が結果を包む。この式を初期化式にも置ける。

- `selection` と `methods` は、要求を転送する辺をたどった選択と各出口の実行を扱う。
  [参照実行](UnionProgramRun.lean) は末尾呼び出しで未処理の計算を渡し、呼び出し側で処理する。
- `inferred` は選択後に親と各型引数の区間を推論する。`success` はコンパイルの成否、
  `principal` は各入力で許される戻り型を入口表と結ぶ。`stable` は番号と定義を固定して
  宣言を並べ替えた場合の成否と各入口の一致を示す。
- `execute` は任意の深さでの参照実行とロード後の結果を結ぶ。
  初期化順を指定する場合は `startup`、`main`、`initialized` を使う。
  初期化後の読み出しでは保存した値を使う。
- [`eligible`](UnionProgramEntries.lean) は通常のコンパイルが成功したとき、元の式の初期化順と
  呼び出し規約を検査し、主入口と初期化式の入口がそろえば初期化用の表を作れることと、その逆を示す。
  `linked` は通常の表と、許される全ての初期化順について作った表が、同じ handler と role の選択、
  戻り値の親、公開する型の関係を使うことを示す。区間の割り当ては各入口を使うたびに選べる。
- `visits` は転送先、`prerequisites` は入力型ごとの role の前提について、作業リストから
  取り出す回数を抑える。全体の処理時間の上限は未証明である。

[型判断](UnionProgramJudgment.lean) は元の関数群から直接読める。
`Rules` は戻り値の親に必要な条件、`Group` は再帰群を一つの型割り当てで検査する条件、
`Solution` は各関数が公開する引数型と戻り型の関係を定める。未使用の宣言も対象に含む。
`shared` は一つの選択、一つの最小の親の割り当て、一つの公開関係で全入口を説明できること、
`coherent` はどの解を取ってもこれらが宣言済みの関数で一致することを示す。
関数ごとの一般化後は、呼び出しによって異なる型で使える。

[role の需要](RoleDemandGraph.lean) は `Program.occurrences` で関数番号から出現番号へ、
出現番号から型変数の番号を持つ需要へ引く。`roles.needs` は同じ入力の前提を表し、
呼び出し側での選択と同じものを使う。SCC ごとに次の処理を行う。

1. 入力位置ごとに型変数を共有する需要を[まとめる](RoleDemand.lean)。
   両方の上界だけに現れる変数も数える。具体的な端点だけではまとめない。
   すでに同じグループの同じ列にある中心の等式を、他の入力の共有判定にも使う。
   例えば `R(a, out = x)` と `R(a, out = y)` がまとまると、`S(x)` と `S(y)` もまとまる。
   `least` は全ての閉じた分割で必要な併合だけが起こることを示す。
   互いに他方の併合を仮定しなければ始まらない循環では、どちらもまとめない。
2. 各グループ内で、入力の位置または出力の名前ごとに代表の変数を一つ選ぶ。
   他の中心との双方向の辺と、下界から代表、代表から上界への辺を作る。
   前提への展開では入力だけを引き継ぎ、別の role の同名の関連型には辺を作らない。
3. [区間の推論](UnionReturnInfer.lean) は式と需要の辺を同じグラフで解く。
   `end_to_end.unified` は、関数がある型で利用できることと、その SCC の全宣言と
   まとめた各列を同時に満たす型割り当ての存在を結ぶ。共有判定に用いた等式の連鎖も
   同じ割り当てで成り立つ。`demandWork` は併合回数、追加辺の本数と伝播の取り出し回数を
   制限する。前提の展開後に需要が n 件あれば併合は最大 n − 1 回（n > 0）で、
   各区間につき追加する辺は端点数 + 2 本以下である。
   併合の探索そのものの時間はこの上限に含めない。

ここでの入力は名前と既知の等式を解決した型変数の番号を含む。
この段階では新しい辞書を生成しない。具体的な role と handler の選択は上記の
`methods` で扱う。一般化後に未解決の `where` を持ち越す処理は未接続である。

[初期化の条件](UnionProgramStartup.lean) は、初期化式を読むための呼び出しと依存順を
元の式で検査する。`main` の `Together` では全初期化式と主入口が同じ公開関係を使う。
`Retains.entry` は初期化専用の関数の真偽値以外の入口だけを除き、他の入口は命令列ごと一致することを示す。
`Retains.run` は任意の保存済みの値と残りの初期化順に対して、残した入口での実行の一致を示す。
`budget` は呼び出し側の handler に割り当てる実行ステップ数を変えても型付けが変わらないことを示す。
実行時にはステップ不足で時間切れになる場合がある。

例えば、元の式で許される戻り型と、読み戻した単相な入口が提供する戻り型は次のように結び付く。

```lean
import Fresh
open Fresh.Interval.UnionFlow

example {n : Nat} (p : Returns.Program n) (i k a u) :
    p.Supports i k a u ↔ ∃ file e, p.compile = some file ∧
      (Returns.load file).read (Specialize.key i a) = some e ∧ e.Offers k u :=
  p.end_to_end.principal i k a u
```

[従来の入力の埋め込み](UnionProgramBridge.lean) は、コンパイル時の失敗も含めて同じ結果を返す。
スカラー専用の形式とタグ付きの形式の関係は [Tail.Package.compatible](UnionReturnBridge.lean) が示す。
`original` から [Tail.Package.end_to_end](UnionTailProgram.lean)、
`tagged` から [Returns.Module.end_to_end](UnionReturnProgram.lean) を使える。
`inferred` は [Returns.Heads.Source.end_to_end](UnionHeadProgram.lean) を使い、
`sameImage` は親の推論を加えても `tagged` と同じ入口表が得られることを示す。
二つのコンパイラに同じプログラムを与えたとき、`success` はコンパイルの成否、
`entries` は利用可能な入口と許される全ての戻り型、`execute` は入口ごとの最小の戻り型と
任意の呼び出し深さでの結果が一致することを示す。使える入口が一つもない場合も対象に含む。

両形式で比較できるのは、呼び出し側で role・handler を選んだ後にスカラー式に変換できるプログラムである。
操作の転送を含まない関数群には [Returns.Heads.Source.end_to_end](UnionHeadProgram.lean) も直接使える。
[親の決定から実行まで](#関数から-enum-を返して後から分解する) は同じ入力に対する保証である。
[対応範囲](Coverage.md) に、他の入力言語との間で残る接続を記す。

例えば、呼び出し側で handler を選ぶプログラムに親の推論を加えたとき、
入口表を生成できることと元の型付けが成立することの同値は、次のように取り出せる。

```lean
import Fresh
open Fresh.Interval.UnionFlow

example {n : Nat} (p : Tail.Package n) (ds : Returns.Catalog) :
    (∃ image, p.withHeads ds = some image) ↔ p.Valid := by
  have h := p.compatible ds
  rw [h.sameImage]
  exact h.success.trans h.original.success
```

### 呼び出し側で handler を選ぶ場合

コンパイルの入力は名前と handler の文脈ごとに番号を割り当てた単引数関数群である。
番号を分ける前のグラフでも `expansion` の[有限性条件](UnionFrameBound.lean)を調べられる。

1. [Package.Supports](UnionTailTyping.lean) が、入力型に対して許される戻り型を定める。
2. [compile](UnionTailProgram.lean) が呼び出し側の method を選び、SCC ごとに推論して
   全入口を生成し、本体を共有する形式で保存する。
3. `complete` と `principal` が、読み戻した入口の有無と最小の戻り型を保証する。
   `execute` は、どの深さでも [参照実行](UnionTailRun.lean) と結果が一致することを示す。

例えば `(left 2).decode.run.finish` では、相互再帰先を含む `left` の全出口から
値の型と操作の行を集める。[選択規則](UnionMethod.lean) は `decode` に対して
一引数の role の `impl` と同じ入力の前提を調べ、選択した本体の戻り値が関連型に収まるかを検査する。
行を保ったまま値を変換するので、`run` と `finish` は順に残った操作を扱える。
[methods](UnionTailEffects.lean) は各出口の計算にこの列を適用した結果と、
分割スタック上の命令による結果の一致を示す。各出口には十分なステップ数が存在し、
それ未満でも値を返すなら同じ値になる。再帰関数全体の停止性は仮定しない。

呼び出し側に未処理の操作を渡さない関数群は、`Module.asPackage` で同じ入口に入る。
[従来の型判断](UnionLaws.lean)、[保存するコード](UnionPacked.lean)、参照実行が
それぞれ一致することを `scalar_supports`、`scalar_compile`、`scalar_reference` で示す。
一つの入口と引数型を指定する [Module.verified](UnionProgram.lean) も同じ型判断を使う。
閉じた式には、使わない引数を一つ持つ関数を割り当てる。

| 調べたい入力 | 主な定理 | 適用範囲 |
| --- | --- | --- |
| 再帰群、分岐、文字列、`never` | [Module.verified](UnionProgram.lean) | 基本型の union。SCC の決定からタグ付き命令まで |
| 単相化、保存、実行 | [Specialize.end_to_end](UnionPacked.lean) | 再帰群の全入口を生成し、宣言順に依存しない呼び出し先と出力量を保証 |
| 再帰関数内の閉じた handler | [Method.Source.exact](EffectMethodChain.lean)、[Action.safe](UnionAction.lean) | 値と行を同じ式から推論して act の method を選択する。残余行が空になった整数・真偽値の計算を上の統合定理で扱う |
| 呼び出し側で処理する操作 | [Tail.Package.end_to_end](UnionTailProgram.lean) | 相互再帰から返す計算と呼び出し後の処理を保留し、継続を含む行から選んだ handler のもとで単相化・保存・実行する |
| 単相化して保存する関数群と呼び出し側 | [Calls.complete_file、Calls.load_emitted](ScalarCallsImage.lean) | 整数と真偽値。入口表の読み戻しと実行 |
| effect 行から選ぶ method | [Feedback.solve_exact](EffectMethodScc.lean) | 選択前の依存と監視する呼び出しが入力。確定した辺を SCC に反映 |
| 省略可能な引数と再帰群 | [Module.source_principal](EffectLinkRecSource.lean) | 既定値の effect と関数の利用条件を含む型判断 |
| 浅い handler、再開と転送 | [Machine.compile_exact、Machine.compile_safe](EffectMachineCompile.lean) | 操作と印が解決された式から命令へ。探索は [Logic.from_source](LogicTotal.lean) |
| enum を受け取る関数と再帰群 | [Cases.Site.check_iff](UnionCase.lean)、[Tail.Package.end_to_end](UnionTailProgram.lean) | 値を構築して渡す呼び出し。型引数の区間を共有し、各腕は同じ関数群の入口を使う |
| 宣言済みの enum を返す再帰関数 | [Returns.Heads.Source.end_to_end](UnionHeadProgram.lean) | 親の決定、型引数の同時推論、束縛と分岐、単相な入口の生成と実行、宣言順からの独立性 |
| 一般化後に型引数を変えて呼ぶ enum 関数 | [Consumer.Definition.end_to_end](UnionConsumerProgram.lean) | 再帰群を一度解き、union・never を含む型引数ごとに戻り型を求め、タグと中身を検査して共有の命令列を実行 |
| 型名の全列挙を使わない区間推論 | [OpenFlow.Variance.principal](UnionOpenVariance.lean) | 型宣言から引数の向きを計算し、構築位置ごとの中心を保持したまま一般化後の関数の出力を検査 |
| enum の関数の具体化 | [Instances.emitted、Instances.run](CaseInstances.lean) | 入力型が定まった呼び出しと共有できる入口 |

各行の入力言語は異なる。例えば `Module.verified` の出力をそのまま `Calls.load_emitted` には渡せない。
[対応範囲](Coverage.md) に、同じ入力を使うために必要な接続を示す。

## 最初の核と拡張

[式 §3](../../spec/03-expressions.md) のリテラルを種類に消去し、変数は単相環境への添字とする。
ラムダは一引数で、適用、両腕を持つ if、単一フィールドの record と参照を任意に組み合わせられる。
[型 §4.7](../../spec/04-types.md) と [推論 §10.2、§10.5](../../spec/10-inference-core.md) に基づき、
最初の核では純粋な場合だけを扱う。要求は any、基底型、フィールド参照、引数と結果への要求を持つ呼び出しである。
すべての要求について、T が通るなら S も通るとき S ≤ T とする。

普通の関数を handler 型として使う変換と、呼び出し元の effect を保護する仕組みは
[effect の節](#普通の関数を-handler-型として使うときの-effect) にまとめる。
[関数の多相な利用と既定値の effect](#関数の多相な利用と既定値の-effect) では、
値制限、部分適用、record 合成、浅い handler を同じ型付けと実行に接続する。
[再帰関数群と省略可能引数を同じ式から使う](#再帰関数群と省略可能引数を同じ式から使う)
では、呼び出し側の制約と method を経由する再帰 SCC の型付けを合わせる。
[再帰関数群の単相化と実行](#再帰関数群の単相化と実行) では、同じ入力から直接呼び出しの命令列を生成し、
型付け可能性、実行結果、探索とコード生成の費用を検証する。

[仕様各章と実装の対応範囲](Coverage.md) に、Lean の各断片と Rust の単相化までに残る接続をまとめる。

## 完全性を述べる範囲

各節の完全性は、その節で定義した式と型判断についての主張である。例えば
[`Joint.Block.principal`](EffectJointPrincipal.lean) は一つの関数の定義と使用列を入力にする。
[Link.Rec.Module.source_principal](EffectLinkRecSource.lean) はこれを複数の関数と純粋な再帰関数群へ広げる。
任意の Yulang プログラムに適用するには、少なくとも次の判断を同じ環境と
型の割り当ての下で接続し、変換の前後で型付けが同値であることを示す必要がある。

| 範囲 | 既存の証明 | 統合に残る点 |
| --- | --- | --- |
| 型区間と入れ子の let | [source_principal](IntervalLetContext.lean) | 未確定の外側の型変数を共有したまま、内側の関数の型変数だけを具体化する。 |
| 再帰定義群と method | [再分割と主性](IntervalOnlineSolver.lean)、[関数本体と使用列](EffectLinkRecSource.lean) | 再帰する関数の本体に既定値の effect や高階の引数を含め、関数群をまたぐ型の制約を一般化する。 |
| role と rank 2 | [role の署名](IntervalRoleSolver.lean)、[多相 field の使用](IntervalRankTwoUse.lean) | 辞書の選択と全称量化した field の検査を、関数の使用箇所で生成する制約に含める。 |
| variant、case、catch | [arm の主性](EffectCasePrincipal.lean)、[開いた行](EffectOpenSolve.lean) | 既定値からの要求にも payload pattern と任意の arm 本体を使い、継続の型と残余行を求める。 |

構文解析から各核への変換、各核が使う型の同一視と部分型関係の対応も別途必要である。
テスト件数や個別定理の数から、言語全体で型付け可能な式の割合は求められない。

## 入力型を具体化した核

[Inference.lean](Inference.lean) の Expr は各ラムダに内部の入力型 Input を持つ。
このモデルでは Input を any、int、str、bool、単一フィールド、関数からなる閉じた有限木に限る。
結果型 Ty にはさらに never と union がある。関数の結果は Ty であり、関数を返す式も扱う。

Typing は infer、project、invoke を参照しない。引数型 U で呼んだ結果に D を要求する観測を call U D と書く。
適用結果を T とできる条件は、T が通るすべての D に対して関数が call U D を通ることである。
invoke_ok は引数を受け取れない場合に call U any が失敗し、成功時には結果型が通る要求と
呼び出しで通る要求が一致することを示す。関数の union では全候補が引数を受け取る必要がある。

- arrow_order は (A → S) ≤ (B → T) と B ≤ A かつ S ≤ T の同値を示す。
- sound は推論結果そのものに型付けを与える。complete は任意の型付けからそれ以下の型への推論成功を導く。
- principal は任意の Γ、e、T について Typing Γ e T と「infer Γ e がある S を返し S ≤ T」の同値を示す。
- rejection は失敗と型付け不能の同値を示す。

## 無注釈のラムダ

[Search.lean](Search.lean) の Raw はラムダに型を持たない。独立した型判断 Derives は
ラムダごとに許可された入力型を一つ選び、本文の全参照で共有する。
search は指定した候補リスト p から各ラムダの入力を選ぶ全組合せを調べ、成功した結果を列挙する。
候補数を n、ラムダ数を k とすると具体化は n^k 通りあり、重複も残る。

- search_exact は候補を p に限った型判断と「結果リストにある S が S ≤ T を満たす」の同値を示す。
  search_rejection も同じ範囲で成立する。
- unbounded_exact は候補制限のない型判断と「ある有限リスト p で search が T 以下の型を返す」の同値を示す。
  p は型付けごとに異なり得る。例えば恒等関数を int に適用すると、候補が str だけなら失敗し、int を加えると成功する。
  後述の finite_witness が、型付け可能性の判定に十分な候補集合を Γ と e から計算する。
- identity_no_least は、この断片で無注釈の恒等関数に付く単相型のうち、すべての型付け以下になるものが存在しないことを示す。
  以下では型変数と残余制約を持つスキームで全型付けを表す。

## 候補列挙を使わない主型スキーム

[Scheme.lean](Scheme.lean) の `synth Γ e` は無注釈の Raw から有限の Scheme を生成する。
入力は単相環境と式だけである。ラムダを先行順に数え、各引数に独立した型変数を一つ割り当てる。
同じ束縛への参照はすべて同じ変数を使う。変数の代入範囲は上記の Input 全体である。

| 式の例 | 変数 | 結果の型式 | 残余制約 |
| --- | --- | --- | --- |
| `\x -> x` | α | α → α | なし |
| `\f x -> f x` | α, β | α → β → result(α, β) | α が β を引数として受け取れる |
| `\x -> x.name` | α | α → select(name, α) | α が name を持つ |

result と select は型上の演算である。Scheme.instantiate は引数型の個数と制約を検査してから結果を返す。
呼び出しと参照の制約は要求を使って検査する。型式の評価を全域関数にするため、未定義の演算には
内部で never を置く。対応する制約が失敗するため、生成したスキームの具体化がその値を成功として返すことはない。
未束縛変数には充足不能な制約を出す。分岐は条件の bool 要求と両腕の制約を残す。

- synth_sound は、具体化が返す型に対する無注釈式の型付けを与える。
- synth_complete は、任意の型付けから、それ以下の型を返す代入の存在を導く。
- synth_principal は、任意の環境 Γ、式 e、型 T で、候補制限のない Derives Γ e T と
  (synth Γ e).Instance T の同値を示す。Instance は代入と、具体化結果から T への拡大を許す。
  証明では Search の有限な導出に関する補題を再利用する。生成と具体化は search を呼ばない。
- synth_satisfiable は残余制約をすべて満たす代入の存在と、型付け可能性の同値を示す。
  型付け不能な式にも synth はスキームを返す。その場合は具体例が一つもない。

## 環境の型変数を捕捉する let 多相

[一般化 §4.7](../../spec/04-types.md) と [推論 §10.5.1](../../spec/10-inference-core.md) のうち、
純粋な非再帰 let の一般化経路を扱う。右辺を検査し、その中で導入した型変数だけを利用ごとに
独立に具体化する。たとえば `x : α` のもとで `f = \y -> x` のスキームは `∀β. β → α` になる。
引数を int と str に具体化しても、両方の結果が同じ α を参照することを constant で示す。

[Capture.lean](Capture.lean) の `prepare Δ e` は外側の型変数の解を受け取る前にスキームを作る。
Δ は Symbolic の列であり、一つの型変数を複数の束縛から参照できる。関数の引数型や field の
内部も走査し、環境に現れる最大番号の次から e のラムダに番号を振る。環境に型変数がなければ
0 から始める。origins は生成された結果型と制約に現れる各番号について、環境に実際に現れるか、
右辺のラムダに割り当てた範囲に属するかのいずれか一方が成り立つことを示す。
番号に抜けがあっても、環境の要素数を新しい番号として使うことはない。

局所変数を含まない制約は shared に、それ以外は perUse に置く。環境と局所の両方を参照する
制約も両辺を保ったまま perUse に置く。Package.run は共有部分を一度検査し、右辺と各利用箇所で
局所部分を検査する。成功時には先頭に右辺の型、続いて利用順の型を返す。runLocal は共有部分を
検査しないので、単独ではパッケージ全体の成功判定には使えない。

[CaptureLet.lean](CaptureLet.lean) では次の二つを区別する。

- run_eq は任意の Δ、Raw 式 e、外側の代入 ρ、右辺の代入、任意の有限列の利用側の代入について、
  Package.run の結果と、Δ に ρ を代入してから既存の synth で各箇所を具体化した結果の一致を示す。
  型引数の個数の誤りや制約違反による失敗も含む。
- let_exact は局所代入を存在量化し、各結果からの型の拡大を許す。任意の要求型列について、
  Package.Admits が成立することと、同じ外側の環境で右辺に一つ以上の型を導出でき、かつ
  各要求型を個別に Derives で導出できることは同値である。利用がゼロでも右辺の導出が要る。

### 環境と局所変数をまたぐ部分型制約

[CaptureBounds.lean](CaptureBounds.lean) の attach は、同じ番号体系で書いた
Symbolic 間の不等式をスキームに追加する。環境の番号の抜けや局所変数の範囲外を参照する
不等式は拒否する。bounded_exact は、右辺と各利用箇所で元の全不等式を直接課したときと、
共有部分を分けてから課したときの解集合が、型列も含めて一致することを示す。
外側の代入は全箇所で一つに固定する。不等式の意味は両辺の評価結果に対する Below であり、
任意の追加不等式の解を探索する手続きは含まない。

`x : α` と `f : α → α` を捕捉する `\g -> f (g x)` を考える。g に `β → γ` を選ぶと、
実際の生成器が出す検査の成功条件はちょうど `α ≤ β` かつ `γ ≤ α` となる（callback_exact）。
g に `int → int` を選ぶ場合も `str → str` を選ぶ場合も、個別に α を選べば成功する。
二つの具体化を一つの α で同時に満たす解はない（cannot_freshen_capture）。

この層への入力は右辺と利用箇所の列である。一般化経路に入れる構文上の値かどうかの判定、
let 本体からの利用箇所の抽出、入れ子の let、method 選択、再帰 SCC との統合は対象外である。

## 充足可能性の決定と主型推論

[Solver.lean](Solver.lean) の `inferRaw Γ e : Option Scheme` が無注釈式の入口である。
外部から型候補や深さを指定する必要はない。対象はこの断片の任意の単相環境 Γ と任意の Raw 式 e である。
手書きの任意の Scheme を解く定理は含まない。

| 定理 | 主張 |
| --- | --- |
| solve_exact | solve Γ e が true を返すことと synth Γ e の制約に解があることは同値 |
| raw_success | 成功時のスキームには解があり、任意の T についてそのスキームの具体例であることと Derives Γ e T は同値 |
| raw_principal | 任意の T について Derives Γ e T と「inferRaw Γ e がある s を返し s.Instance T」が同値 |
| raw_rejection | inferRaw Γ e が none を返すことと、どの T でも Derives Γ e T が成立しないことは同値 |
| solve_eq_reference | 任意の Γ と e で solve と Reference.solve の真偽値が一致する |
| inferRaw_eq_reference | 任意の Γ と e で inferRaw と Reference.inferRaw が返す Option Scheme が等しい |

### 循環する要求の早期検出

[Cycle.lean](Cycle.lean) は、関数型の入力側へ連続して降りられる段数の偶奇を利用する。
有限の Input について、関数以外は偶数、関数は入力の偶奇を反転したものになる。
この判定を Ty に拡張した述語を P とする。never は真、union は両腕の論理積とする。
入力の反変性により、X ≤ Y かつ P(Y) ならば P(X) である（Input 上の odd_sub）。
call_clause は呼び出し F A が成功するために P(F) または P(A) が必要だと示す。

例えば `f = \x -> x x` の本文では P(X) が必要になる。X を any → any とすれば満たせる。
一方、`f f` に現れる二つのラムダの引数型を X、Y とすると、両方の本文から P(X) と P(Y) が必要になる。
外側の呼び出しは ¬P(X) または ¬P(Y) を要求する。この三つは同時に成り立たない。
[Audit.lean](Audit.lean) の omega_detected はこの例の検出をカーネルで計算し、
omega_untypable はこの断片で型付けが存在しないことを示す。

検査はラムダ引数・ラムダ・union から取り出せる条件を含意グラフにする。
呼び出しごとに補助変数を一つ置き、両側の union の全組合せを作らずに辺を張る。
ある条件とその否定が相互に到達可能なら、どちらを選んでも矛盾する。
no_conflict は任意の充足可能な Scheme がこの検査に通ることを示す。
検出時は反復回数の指定が 0 でも some false を返す。検出できなかった式は通常の推論へ進む。
フィールド参照や適用結果の内部に隠れた依存関係など、すべての循環をこの検査で発見する保証はない。
また、再帰型を許す体系への適用には偶奇の定義から再検討が必要になる。

### 必要な構成子だけを決める

[Reference.lean](Reference.lean) に有限列挙を含む旧版を保存している。現在の solve は
入力型の候補を列挙しない。型付け可能性が確定したら、inferRaw は成功時に元のスキームを返す。
例えば恒等関数の引数には任意の深さの有限木を代入できる。判定中に選んだ解でスキームを特殊化しない。

1. [Refine.lean](Refine.lean) の I と T は未知の部分木を番号付きの穴で表す。
   穴に仮に any を入れて検査する。環境に書かれた any は固定する。
   例えばフィールド参照で穴に出会うと、その位置に必要なフィールド名を返す。
   関数の入力を比較するときは向きを反転する。Sim は、仮の代入での結果が具体的な検査と一致すること、
   任意の解が報告された要求を満たすことを同時に表す。
2. [Pass.lean](Pass.lean) の visit はこの検査を式全体に適用する。run_ok は結果を具体化の成否に結び付ける。
   prepare はラムダの番号と環境の変換を反復の前に確定し、検査用の関数を作る。
   prepare_ok はこの関数が run と等しいことを示す。
3. [Progress.lean](Progress.lean) の next は、報告された穴に構成子を一つ置き、必要な子を新しい穴にする。
   他の穴の番号は一斉にずらす。advance は既存の解が引き続き表現できることと、
   解がある限り確定した構成子の個数が狭義に増えることを示す。
4. [Limit.lean](Limit.lean) の initial_model は、型付け可能なら構成子数が limit 以下の解があることを
   finite_witness から導く。解を保ったままこの個数を超えることはできない。
   実行時には反復数に対して整数の二進対数を取る。reached_iff は巨大な limit を直接構築せずに
   同じ比較ができることを示す。
5. [Decide.lean](Decide.lean) の drive は検査が成功するか、矛盾が確定するか、上限を超える要求が出るまで反復する。
   full_decision は回数制限を指定しないときに必ず判定が返ることを示す。

### 有限探索で十分な理由

1. [Scheme.lean](Scheme.lean) の small_choices により、型付け可能ならラムダの個数分の入力型を並べた解がある。
2. [Compress.lean](Compress.lean) の shrink は、観測を保ちたい入力型のリスト A に対し、型を上下から挟む A の要素を状態として使う。
   上側から any 以外の要求がない所で any を返す。関数入力へ降りるときは上下を交換する。
   shrink_mono は部分型関係の保存を、shrink_layer は A にある型の最外構成子の保存を保証する。
   状態は A の部分列の対なので、A の長さが m なら高々 4^m 通りである。
   trim_mem では各状態に適合する最小サイズの証人を考える。子にはそれより小さい証人があるため、
   その経路で親と同じ状態には戻れない。これにより縮小後の深さが 4^m 以下になる。
3. [Transport.lean](Transport.lean) の Rel は縮小前後の型を対応させる。明示された構成子の高さと、
   ラムダ引数由来の型をさらに何段観測できるかを別々に数える。
   Rel.test、Rel.invoke_ok、Rel.project_ok が要求、呼び出し、参照の成功を保存する。
4. [Bound.lean](Bound.lean) の transport はこの対応を式全体に持ち上げる。
   A には環境中の関数入力とその部分木、any、各ラムダ引数の有限の深さまでの部分木を使う。
   式と環境に現れないフィールド名の根は除く。必要な観測の深さは
   `envHeight Γ + 2 * cost e + 1` で十分である。有限木のその深さまでの節点数を width で上から押さえると、
   A の長さの上限が Γ と e だけで決まる。finite_witness はこの上限で作った候補集合に解があることを示す。
   縮小前と同じ結果型が得られることは要求しない。

### 実行上の制限

対話的な実行には `probe Γ e` を使う。既定の検査回数は 128 回で、`Refine.decideWith Γ e (some n)` で変更できる。
some true は受理、some false は拒否、none は未判定を表す。probe_correct が判定した場合の正しさを保証する。
solve と inferRaw にこの 128 回の制限はない。

| 検証例 | 旧 Reference.probe | 新 probe |
| --- | --- | --- |
| `\x -> x.outer.inner` | 未判定 | 3 回目で受理 |
| x.outer を bool として検査し、同時に x.outer.inner を要求 | 未判定 | 拒否 |
| x.f に int を渡し、結果の result フィールドを参照 | 未判定 | 受理 |

[Audit.lean](Audit.lean) では 32 段の参照も 32 回では未判定、33 回で受理となることを検査する。
これは検査回数の比較であり、実行時間のベンチマークは行っていない。
一回の検査は最初の失敗まで進み、要求を一つ解決すると部分木の置換と式の再検査が必要になる。
グラフ検査を省いた drive は `f f` で 16 回の検査後も未判定となる。現在の inferRaw は反復前に拒否する。
グラフ検査では正から負へ向かう辺の始点ごとに最大 2 回の到達可能性探索を行う。
各探索は辺数に 1 を足した回数までキューから項目を取り出す。同じ始点が重なる場合もあり、全体の線形時間は保証しない。
早期検出が適用できない場合の反復の理論上限も依然として大きい。

## 型区間と共変・反変の型コンストラクタ

[型の順序 §4.7b](../../spec/04-types.md#L286)、[型引数の向き §6.5](../../spec/06-roles.md#L442)、
[上下界の伝播 §10.18](../../spec/10-inference-core.md#L681) のうち、有限木に対する
部分型制約を扱う。入力は型変数を含む不等式の有限列である。式からの制約生成とは独立に、
型変数が両辺のコンストラクタの内側にあり、制約どうしが循環する場合も扱う。

| 入口 | 入力と結果 |
| --- | --- |
| [Interval.solve](IntervalSolver.lean) | 既存の Refine.I の不等式を解き、Input への代入を一つ返す。解がなければ none を返す。 |
| [Interval.infer](IntervalSolver.lean) | 解があれば、すべての解を残す正規化済みの制約列を返す。 |
| [Interval.interval](IntervalBounds.lean) | 推論結果から指定した型変数の下界列 lo と上界列 hi を取り出す。 |
| [Interval.Named.solve と infer](IntervalNamedSolver.lean) | 宣言時の向きの表と、名前付きの型適用を含む制約列を受け取る。solve は名前付きの型への代入を返す。infer は構造型の制約列を返す。 |
| [Interval.Named.extend](IntervalNamedSolver.lean) | 同じ宣言表のもと、保存した制約列に新たな名前付きの要求を加えて解く。 |

### 解を一つ得ることと全解を残すこと

例えば `int ≤ α ≤ β ≤ any` には、α と β がともに any の解も、ともに int の解もある。
後から `β ≤ int` を課すと前者は使えなくなる。infer は判定中に見つけた解で変数を固定せず、
α と β の関係を残す。変数の番号はすべての区間で共有する。別々の区間で同じ番号に
異なる値を割り当てることはできない。

[Interval.lean](Interval.lean) の Satisfies は、代入で両辺を閉じて既存の Below で比較する。
Holds は一つの変数がすべての下界以上、すべての上界以下であるという判断である。
holds_exact は下界列を供給側の union（空なら never）と読むこと、上界を一つずつ要求する
こととの同値を示す。merge_exact は同じ変数への二組の要求を、下界どうし、上界どうしを
連結してまとめられることを示す。

- normalize_exact は**任意の代入**について正規化前後の充足の同値を示す。
- solve_sound は実際に返された代入が元の制約を満たすことを、solve_exact と rejection は
  成功と解の存在、失敗と解の不在の同値を示す。
- only_bounds は成功後の不等式の少なくとも片側が変数であることを示す。intervals_exact は
  任意の代入について、推論が成功し、取り出した全区間をその代入で満たせることと、
  元の制約をその代入で満たせることの同値を示す。
- Named.extend_exact は、後から任意の制約列を加えたとき、元の制約と追加分を同時に満たす
  名前付きの代入が存在することと、extend の成功との同値を示す。

### 構造型の求解手順

1. [IntervalRules.lean](IntervalRules.lean) と [IntervalGraph.lean](IntervalGraph.lean) で
   元の不等式と各部分式の反射辺から始める。新しい辺を処理済みの辺と両方向につなぎ、
   同じラベルの field は中身へ、`A → B ≤ C → D` は `C ≤ A` と `B ≤ D` へ分解する。
   新たに得た辺も同じ作業リストへ戻す。saturate_iff は結果の辺と Derived の導出の同値を示す。
   正規化では分解済みの親と自明な比較を除く。構築子の衝突は残す。
2. [IntervalState.lean](IntervalState.lean) の Span は、各部分式に届く具体的な頭を持つ
   下界と上界を集める。関数の入力へ降りるときは上下を交換する。
   [step_span](IntervalChild.lean) は、解がある場合、明示された構築子の境界をたどると
   子の部分式から直接求めた上下界と一致することを示す。
3. [IntervalBuild.lean](IntervalBuild.lean) で、具体的な上界がなければ any を置き、
   あればその頭に従って子を組み立てる。同じ経路で同じ Span が再出現したら展開を止める。
   ある状態に適合する有限木が存在すれば、最小サイズの木を考えられる。必要な各子には
   より小さい木が適合するので、同じ状態を再び必要とする解はない。停止の証明に使う
   上下界の部分集合の対は実行時に列挙しない。
4. [IntervalModel.lean](IntervalModel.lean) の model は、ある代入が元の制約を満たせば、
   組み立てた候補もそれを満たすことを示す。最後に候補で元の制約を直接検査する。
   これにより、展開を止めた箇所や衝突がある場合も、検査に通った代入だけを返す。

部分式が n 種類なら新規に処理する辺は高々 n² 本である。各辺について既存の辺を走査し、
重複の判定にもリストを使う。構築中の上下界の組は高々 4ⁿ 通りあり、別の経路では
同じ組を再度展開しうる。変数の解は出現した番号ごとに一つ保存する。利用者による候補列や
深さ指定は不要である。大規模な入力での時間、メモリは計測していない。

### 閉包の差分更新と辺の登録回数

[Indexed.build と Closed.extend](IntervalIndexed.lean) は、処理した辺の下界と上界を
端点ごとに保存する。反射辺を省き、[作業リスト](IntervalStack.lean) へ積むときに
重複を除く。`a ≤ b` と `b ≤ c` の二つ目を取り出した時点で `a ≤ c` の登録を試みる。
先に処理した辺が以前の入力に由来しても同じ規則を使う。
Closed.exact は、任意の分割で入力を追加した後、入力に現れる部分式の反射辺を補うと
元の saturate と同じ辺の集合になることを示す。

入力の辺数を重複込みで E、異なる部分式の個数を n、処理した辺数を m とする。
Closed.cost では、登録を試みる回数は E に、各処理辺 `a ≤ b` から分解した子の数と
最終的な b の反射辺以外の上界数を足したものに等しい。
[Rows.cost](IntervalRows.lean) は各推移の組を一度だけ数えることを示す。
[Closed.bound](IntervalIndexed.lean) により、全入力を合わせて m ≤ n(n−1)、
反射辺や登録済みの辺を含む登録試行は E + m(n+1) 回以下になる。
この評価は辺を単位とする。型の比較や表の参照、後段の解の構築にかかる時間は含まない。
[Rust のテスト](../../crates/yu-core/src/interval/closure.rs) は同じ回数を数え、
別途求めた最小閉包から計算した値と比較する。

### 名前付きの型と対象範囲

[IntervalNamed.lean](IntervalNamed.lean) の Le は任意の宣言表について、同じ名前の一引数
コンストラクタの内側を共変なら順方向、反変なら逆方向に比較する。異なる名前は区別する。
変換先では名前を field のラベルにし、反変の引数は結果型が any の関数の入力に置く。
encode_exact はこの変換が部分型関係を保存・反映することを示す。構造側の解には
符号化で作られない形もありうる。decode_mono と decode_sound はそのような解まで含め、
元の名前付きの型への代入を得られることを示す。

[検証例](Audit.lean) では、共変の box、反変の sink、二重の反変、関数型との組み合わせを扱う。
`α ≤ box α` は有限木に解がない。`box α ≤ α` は α が any なら成立し、
`α ≤ α → any` には α を `any → any` とする解がある。

未知型の範囲は any、基底型、単一 field（名前付きの層では一引数の型適用）、関数からなる
有限木である。変数そのものに never や union を代入する体系ではない。例えば
`α ≤ int` と `α ≤ str` の両方を満たす Input はない。宣言からの向きの導出、任意個の
引数を持つ名目型、不変引数の区間、再帰型、cast、let 多相や method を含む式全体の推論との
接続はこの節の対象外である。

## 不変な型引数の中心と区間の併合

[実引数の共有 §6.5](../../spec/06-roles.md#L389) と
[区間の併合と入れ子](../../spec/06-roles.md#L436) のうち、実引数を有限木で表せる範囲を扱う。
[Center.Le](IntervalCenter.lean) は同名の一引数コンストラクタを、共変なら順方向、反変なら
逆方向、不変なら実引数の一致で比較する。宣言表は入力として与える。conservative は
不変な宣言がない場合に前節の Named.Le と一致することを示す。

### 中心を共有する場合

[Center.System](IntervalCenterSolver.lean) は次の三種類の制約の有限列である。

| 制約 | 代入 ρ に対する条件 |
| --- | --- |
| `le a b` | ρ で閉じた a が b 以下になる。 |
| `within i lo hi` | すべての下界が ρ i 以下で、ρ i がすべての上界以下になる。両列とも空でよい。 |
| `same i j` | ρ i と ρ j が同じ実引数になる。 |

中心 i は型変数 `var i` として各端点や別の制約から参照できる。例えば下の三つを同時に課す。

```text
box int ≤ α ≤ box any
list α ≤ list β
β ≤ box int
```

最初の二つだけなら α と β はともに `box int` でも、ともに `box any` でもよい。
最後の要求を加えると両方が `box int` に決まる。ここで `list` は不変、`box` は共変とした。
独立した二つの区間が重なるだけでは中心を同一視しない。

- merge_exact と share_exact は同じ中心、または等式で結ばれた中心の下界列と上界列を
  それぞれ連結しても、任意の代入について充足が変わらないことを示す。両方の名前を残す。
  cross は併合前の別々の列に由来する下界と上界の組にも適用できる。
- invariant_merge は `list (box α) ≤ list (box β)` のような比較から中心の等式を得て
  区間を併合する。外側の不変な引数の下に、両辺で共通の任意有限列の型適用を許す。
  内側が `list` でも `sink` でも同じ定理が使える。ほかの制約は任意に残せる。
- [view_exact](IntervalView.lean) は両端に共通の頭を取り出す操作を検証する。
  `box A ≤ α ≤ box B` は `α = box γ` かつ `A ≤ γ ≤ B` と同値である。
  反変の引数と関数の入力では端点を交換し、不変の頭の下では両端と実引数の一致を要求する。
  頭が異なる場合や変数の位置では端点をそのまま保持する。views_exact は上下界列が
  ともに空でなければ、全組の見方を同じ中心に適用することと Holds の同値を示す。

### 完全性の対象と返り値

| 入口 | 定理の内容 |
| --- | --- |
| [Center.solve](IntervalCenterSolver.lean) | solve_sound は返した代入の正しさを示す。solve_exact と rejection は成功と解の存在、失敗と解の不在の同値を示す。 |
| [Center.inferBounds](IntervalReport.lean) | inferBounds_exact は任意の宣言表、制約列、代入 ρ について、推論が成功して全中心の名前付き区間を ρ が満たすことと、ρ が元の制約を満たすことの同値を示す。inferBounds_rejection は失敗と解の不在の同値を示す。 |
| [Center.infer と extend](IntervalCenterSolver.lean) | infer は追加の推論に使う内部の制約表を返す。principal は全解の保存を示す。extend_exact は同じ宣言表のもとで、後から任意の制約を加えた場合の成功と、最初から同時に満たせることの同値を示す。 |

代入の範囲は any、基底型、名前付きの一引数型適用、関数からなる任意の有限木である。
未知の中心に不変な型適用を含む木も代入できる。下界の列と上界の列を保持し、
一般の union、intersection、never や無限木を中心への代入に含めていない。
宣言からの向きの導出、cast、role の候補選択、let や method を含む SCC の式推論との
接続は対象外である。

### 有限木での数値の部分型関係

[IntervalNumeric](IntervalNumeric.lean) は [§4.1](../../spec/04-types.md) の順序を
`Input` の有限木に持ち上げる。関数の引数は反変、戻り値は共変である。不変と宣言した
ラベルの内側は型全体の一致を要求する。例えば `float → int` は `rat → rat` の部分型だが、
不変な `box int` と `box rat` は区別する。

既存の [Rigid](IntervalRigidSolver.lean) へ渡すとき、問題中のどのフィールド名よりも
長い名前を内部の共変ラベルに使う。`float`、`rat`、`int` はそれぞれこのラベルを
`any` の上に一段、二段、三段積む。[Rust](../../crates/yu-core/src/interval.rs) は
内部番号 0 を予約する。入力の文字列には 1 以降の番号を付ける。
`expansion` は変換後の型の節点数が元の高々四倍であることを示す。文字列の長さは含めない。

変数への代入には入力に書かれていない名前も現れる。`preserves` は、その中で内部名と
衝突するフィールドだけを `any` に置き換えても解を変換できることを示す。
`reflects` は既存のソルバの任意の解を元の問題の解に戻す。`sound` と `complete` は
元の数値順序で宣言した全制約に対する健全性と完全性を与える。
`prepare_eq` は遅延した読み出しの解との一致を扱う。`memo_sound` と `memo_complete` は
メモ化した解法について同じ型判断を使う。
[RunInterval](../RunInterval.lean) は三つの解法を照合し、全変数の解を Rust と比較する。

### 同時に必要になる上界の検出

例えば `α ≤ box (list int)` と `α ≤ box (list any)` には解がない。α に明示的な下界が
なくても、`box` の内側で二つの `list` の上界が同じ位置に届くためである。

1. [IntervalRigid.lean](IntervalRigid.lean) で構造型の比較に不変なラベルを導入する。
   [IntervalDemand.lean](IntervalDemand.lean) で上下界の組をたどり、不変な頭に出会うと
   同時に必要な上界を互いに結ぶ両向きの辺を集める。walk_ok はどの解もこの辺を満たす
   ことを示す。各状態に適合する最小の有限木を使って、経路上の循環で打ち切れることも示す。
2. [IntervalRigidSolver.lean](IntervalRigidSolver.lean) で新しい辺を元の制約に加え、
   推移律と子への分解を再び適用する。元の部分式が n 個なら追加できる辺は高々 n² 本である。
   [IntervalRigidModel.lean](IntervalRigidModel.lean) の model は、新しい辺がなくなり、
   元の制約に解があれば、構築した代入も制約を満たすことを示す。最後に元の制約を直接検査する。
3. [IntervalRigidBounds.lean](IntervalRigidBounds.lean) の reverse_edge は解がある固定点で
   不変な頭の比較に逆向きの辺があることを示す。親を取り除いても子の両方向の制約が残る。
   [IntervalReport.lean](IntervalReport.lean) の endpoints_exact は、各端点を名前付きの
   型式に戻して再び符号化すると同じ端点になることを示す。

実行時には各回でグラフを作り直し、各部分式から上下界をたどる。別の経路で同じ状態を
再訪しうる。候補型の列挙や利用者による深さの指定は不要である。大規模な入力での性能は未計測である。

### 有限木の深さの判定

[Pair.Kernel](IntervalPairState.lean) は閉包に加え、共通の下界を持つ上界の組を追跡する。
二つの関数の共通の下界からは、戻り値に共通の下界があると分かる。引数については、
下界の関数から上界の関数への辺を反転して子に降ろす。そこから得た共通の下界で照合する。

[深さの検査](IntervalPairTask.lean) では上界を一つ、下界を高々一つ選ぶ。
step_cover は複数の上下界を同時にたどったときの子の検査が、このような親の組の
いずれかに含まれることを示す。[finiteCheck](IntervalPairPeel.lean) は n 個の部分式から作る
n(n+1) 個の組から、未処理の子がない組を繰り返し取り除く。各根の検査が全て取り除かれれば成功する。
上界の整合性と不変引数の等式を含む Kernel の条件の下で、成功は有限木の解の存在と同値である。
[解の構成](IntervalPairBuild.lean) は証明でだけ行う。[逆向き](IntervalPairHeight.lean) は
解の木に沿った降下が有限であることを使う。深さの検査だけでは `α ≤ int, α ≤ bool` を拒否できない。

[Pair.accepts](IntervalPairSolver.lean) は深さの検査に必要な閉包も計算する。
部分型関係と共通下界の存在を [2 種類の事実](IntervalPairFact.lean) で表す。
例えば関数の上界が二つあれば、戻り値同士も共通下界を持つ。
両方の戻り値が同じ不変コンストラクタなら、引数に双方向の制約が生じる。
`Pair.exact` は任意の不変ラベル指定と制約列について、判定の成功と有限木の解の存在の同値を示す。
[Exports.feasible](IntervalPairQuery.lean) は捕捉変数を共有する要求列を一括で判定する。
`available_feasible` により、単相化の候補を絞るときの `available` と結果が一致する。

[閉包](IntervalPairCost.lean) の事実は m = 2n² 個以下である。
[Pair.cubic](IntervalPairIncident.lean) により、重複を含むキューの取り出しは
入力制約数 + 2n + m(2 + 4(4n + 1)) 回以下。新しい事実を出し得る相手は各事実につき
高々 4n 個で、端点を共有する。参照実装は無関係な相手との照合も行う。
[深さの検査](IntervalPairDepthCost.lean) で p = n(n+1) 個の組から始めたとき、
除去の述語を適用するのは p(p+1) 回以下で、各回の子の列は高々 2p 個。
[上下界の直積を行に分ける](IntervalPairRows.lean) と、子の列を保ったまま下界の走査を共有できる。
[Kernel.depth_exact](IntervalPairRowGraph.lean) は、各構築子付き上界単独と
構築子付きの両端点を持つ各辺から始める検査の必要十分性を示す。
[Kernel.shared_bound](IntervalPairRowCost.lean) は、到達した組と参照された行をそれぞれ
一度ずつ展開する場合、子への辺の総数を n(n+1)(3n+1) 以下とする。
これらは処理件数の上限である。リストの所属検査や木の比較、制約生成、解の出力に要する時間は含まない。

二つの十分条件により検査を省ける。
[Direct.exact](IntervalPairDirect.lean) は通常の部分型閉包で、上界の形が合い、
異なる構築子付き上界の組がすでに構築子付きの共通下界を持ち、
同じ不変フィールドの上界で子が一致し、any から構築子に到達しない場合を扱う。
このとき共通下界の関係を別に飽和させずに深さを検査できる。
[Kernel.shallow](IntervalPairShallow.lean) は、すべてのフィールドの子および関数の引数と
戻り値の上界に、フィールドも関数もない場合に深さの検査が必ず成功することを示す。
頭の衝突や不変性の検査は引き続き必要である。

### 部分式の表から解を読む

[Pair.prepare](IntervalPairWitness.lean) は判定が成功した場合に閉包の表を返す。
[共通下界を持つ組](IntervalPairTogether.lean) は従来の解法が安定したときに
同じ範囲で扱う上界である。これを使って、[表に加えたすべての辺](IntervalPairSubset.lean) が
従来の閉包にもあることを示す。[逆方向](IntervalPairSuperset.lean) では、
表の中で従来の各ラウンドをたどると、新しい等式が生じないことを示す。
`Pair.decode_eq` は拒否と、成功時に選ぶ代入全体が `Rigid.solve` と一致することを示す。
入力に現れない変数は両方で `any` となる。表を作るときに解の木の展開は行わない。

[Pair.inspect](IntervalPairPath.lean) は型変数の根から子を一つずつ選び、
指定された位置での型の外形だけを返す。`true` は関数の引数、`false` は戻り値か
フィールドの子を選ぶ。存在しない子を指定すると `none` を返す。
`path_exact` は任意の変数と経路について、従来の解から同じ位置を読んだ結果との一致を示す。

[表の上限](IntervalPairTable.lean) は部分式数 n に対して辺が高々 2n² 個である。
隣接リストを構築した後、長さ L の経路で読む段数は d = min(L+1, n(n+1)+1) 以下となる。
[一経路の上限](IntervalPairPathCost.lean) は上下の行から読む要素が高々 2dn² 個、
順序をそろえる対象が高々 2dn 個である。別の経路にある子は展開しない。
この上限は木全体の出力には適用できない。
[反例の族](IntervalPairOutputSize.lean) では `x₀ = any` と `xᵢ₊₁ = xᵢ → xᵢ` を
双方向の制約で指定する。深さ k で制約数は 2k+2、部分式数は 8k+4 以下だが、
すべての解で `xₖ` を木に展開すると葉がちょうど 2ᵏ 個になる。
この下限は共有を許す表や、一つの経路だけの読み取りには当てはまらない。

### 候補型の共有と循環の検出

[Rigid.Memo.solve](IntervalMemoSolver.lean) は各回で一つの表を使い、完成した上下界の組を
別の根や枝から参照する。[expand と Full.fresh](IntervalUnroll.lean) は、解があれば
子に降りるたびに適合する有限木を小さくでき、同じ状態が一つの経路に再び現れないことを示す。
このため、[visit](IntervalMemoWalk.lean) は構築途中の組に戻った時点で失敗を返す。
型変数の名前が再び現れるだけでは拒否しない。`α ≤ α → any` は解を持つ。

[pending と candidate](IntervalMemoScan.lean) は解が存在する各回で、追加する等式の集合と
候補の代入が従来の走査に一致することを示す。不変なラベルが現れない回は型変数だけを根にする。
等式を加えたら表を作り直す。solve_exact と rejection は解の有無と従来の判定との一致を、
table_exact と principal は推論が返す制約表が任意の代入について全解を保存することを示す。

[Center の solve、infer、extend](IntervalCenterSolver.lean) はこの共有表を使う。
不変な上界が三つ以上あると、どの上界を起点に等式を加えるかで伝播の順序が変わる。
[fixed_edges](IntervalMemoReady.lean) と [covered](IntervalMemoCover.lean) は、
解がある固定点ではどの二つの上界も両方向に結ばれ、途中で追加する辺はすべて固定点に含まれることを示す。
[agreement](IntervalMemoLeast.lean) により、共有表を使う計算と従来の計算の最終的な閉包は
辺の集合として一致する。[solve_eq](IntervalMemoWitness.lean) は、解が複数ある場合にも
両者が選ぶ代入が全変数で一致することを示す。[as_reference と add_exact](IntervalMemoTable.lean)
は、返す制約表に含まれる辺の一致と、制約を追加した後の全解の保存を保証する。表の並び順は問わない。

[scan_bound と bound](IntervalMemoCost.lean) は成功と失敗をともに数える。
各回で新しく展開した field と関数の上下界の組には重複がない。途中で中断した組も数える。
各根から一度、展開した組から子へ高々二度進む。葉と表への再訪も訪問回数に含める。
入力の部分式数を n、走査の回数を P、展開数の全回の合計を R とすると、
P ≤ n²+1、訪問は nP+2R 回以下、重複を除く前の等式の辺は 2nR 本以下となる。
R の上限は P × 4ⁿ であり、一般の入力に対する多項式時間の保証は得ていない。
閉包の構築、表の検索、最終的な型の比較はこの回数に含まない。

### 上下界を集める費用

[Indexed.Projection](IntervalProjection.lean) は、閉包の隣接リストを使って根と子の上下界を求める。
関数の引数側で上下を入れ替えた後、同じ子を指す行を一度だけ読む。別の行にも同じ端点が
出ることがあるため、端点の重複を除いてから節点の順に並べる。root_eq と step_eq は、
解の有無を問わず、同じ節点順で Graph.span と Graph.step の結果に一致することを示す。

[entries_bound と rigid_bound](IntervalProjectionCost.lean) によると、閉包で自己辺を除いた
辺数を m、参照する行数を k とすると、片側で読む要素は k + m 個以下、並べる端点は n 個以下である。
[scan_cost](IntervalProjectionScan.lean) は各根と展開した各組からの要求を数える。
途中で失敗した場合にも全ての根と関数の両方の子を予算に含める。
[cost](IntervalProjectionTotal.lean) は全ての回を合わせ、読み取りを 2n²(nP+2R) 個以下、
並べる端点を 2n(nP+2R) 個以下に抑える。これは隣接リストを使う場合の要素数である。
Lean の参照計算でのリスト検索や Rust のソートの比較回数は数えていない。

## 型区間を持つ式と入れ子の let 多相

[一般化と値制限 §4.7](../../spec/04-types.md#L251) と
[制約生成 §10.5.1](../../spec/10-inference-core.md#L146) の純粋な部分を、
上の Center の有限木モデルで扱う。[LetPoly.Expr と Typing](IntervalLetTyping.lean) の
対象は変数、基本リテラル、一引数ラムダ、適用、非再帰 let である。変数は直近の束縛を
0 とする添字で表す。let は右辺にも本体にも任意に入れ子にできる。

例えば `a : list int`、`b : list str`、`consume : list int → list str → bool` のもとで、
次の二式を比較する。ここでは `list` の引数は不変である。

```text
let f = (λx. x)              in consume (f a) (f b)
let f = (λg. g) (λx. x)      in consume (f a) (f b)
```

一つ目は bool に型付けできる。二つの参照で f の引数と結果の関係を個別に具体化できる。
二つ目の右辺は適用なので、二つの参照に一つの関数型が必要になる。恒等関数では
入力型が結果型以下になるため、両方の呼出しの要求を満たせない。さらに `let h = f`
を挟んでも、h は f の単相の型を捕捉する。[検証例](Audit.lean) の LetPoly.Tests で
この差と、ラムダの引数を別名で参照する場合を検査する。

### 式から区間表まで

1. [IntervalScope.lean](IntervalScope.lean) の Formula は Center の制約列を持つ。
   外側の番号 i を 2i、局所の番号 i を 2i+1 として区別する。both は二つの式の局所番号を
   分け、外側の番号を共有する。hide は先頭の外側の変数を存在量化する。rename_exact と
   move_exact は型式、中心の等式、区間の上下界すべてについて番号の変更と評価の対応を示す。
2. [IntervalLetScheme.lean](IntervalLetScheme.lean) では外側の先頭を結果型、続く番号を
   環境の中心に使う。Offers は環境の代入 ρ と結果型 t を固定して、局所の代入が存在する
   ことを表す。ラムダと単相の let では環境に中心を一つ足し、全参照で共有する。
3. [IntervalLetGenerate.lean](IntervalLetGenerate.lean) は式から制約を作る。純粋な
   構文上の値（変数、リテラル、ラムダ）を束縛するときに
   [IntervalLetBounds.lean](IntervalLetBounds.lean) の generalize が右辺を解く。
   保存するのは出現した中心ごとの名前付きの区間である。generalize_exact は任意の代入で
   保存前後の充足が同値であることを示す。右辺を一度検査する制約も残すため、
   本体で使われない右辺から外側に届く要求も失わない。
4. 宣言的な Typing は値の右辺に単相と多相の両方の経路を許す。value_let はこの純粋な
   断片で単相経路の導出が一般化経路にも含まれることを示す。計算された右辺では
   computed_let により単相経路だけになる。generate_exact は生成した制約と Typing を結ぶ。

### 主性、求解、再利用

[IntervalLetContext.lean](IntervalLetContext.lean) の入力環境 Γ は名前付きの単相型式、
または捕捉する中心の番号、型式、制約列を持つ多相の署名からなる。外部の署名では
捕捉する番号を入力で指定する。式の中の let で捕捉する番号は生成器が管理する。
たとえば source_principal は任意の宣言表 d、環境 Γ、式 e、外側の代入 ρ、結果型 t に対し、
次の同値を示す。

```text
(∃ p, infer d (Γ.map Entry.emit) e = some p ∧ Offers p d ρ t)
  ↔ Typing d (context d Γ ρ) e t
```

| 入口 | 契約 |
| --- | --- |
| [infer](IntervalLetSolver.lean) | 成功時に結果型と環境の関係を区間表として返す。source_rejection は失敗と、型付けできる ρ、t の組が一つもないことの同値を示す。 |
| [solve と query](IntervalLetSolver.lean) | 追加要求の番号 0 は結果型、i+1 は環境の中心 i を指す。solve は式から、query は推論済みの表から解く。solve_sound、query_sound は返した代入と結果型を検証する。source_solve、query_exact は成功と解の存在の同値を示す。 |
| [prepare と checkUses](IntervalLetUses.lean) | 右辺の区間表と値かどうかの判定を保存し、任意有限個の利用側の要求をまとめて解く。各要求に固有の結果型を与え、外側の代入は全箇所で一つにする。計算の結果は共有し、各利用での型の拡大を許す。 |
| [checkLet](IntervalLetUses.lean) | prepare と checkUses を続けて実行する。source_let は成功と、右辺と全要求を同時に満たす代入の存在の同値を示す。利用がゼロでも右辺の型付けを要求する。 |

例えば `box β ≤ α ≤ box any` を伴う `list α` を、`list (box int)` と
`list (box str)` の両方で使うとする。α、β がともに局所なら具体化できる。
β が環境由来なら、同じ β が int 以下かつ str 以下になる必要がある。この有限木の
モデルではそのような β は存在しない。β は結果型に直接現れず、下界にだけ現れる。
別々に query を呼ぶと外側の代入も別々に選べるため、共有が必要なときは checkUses を使う。

一つの式で複数回使うスキームの局所制約は参照ごとに複製する。入れ子による制約数の増加や
大規模入力での性能は未計測である。中心に代入できる型は前節と同じである。effect、
一般の union・intersection、method 解決、再帰 SCC との接続はこの定理に含めない。

## 型区間で遅れて決まる method と再帰 SCC

[dot の解決 §6.4](../../spec/06-roles.md#L279) と [再帰と一般化 §4.7](../../spec/04-types.md#L251)
を、前節の単項の名目型と let 多相に接続する。対象は単相で連立して解く一群の純粋な関数値である。
[IntervalMethod.lean](IntervalMethod.lean) の Block は名前解決後の入力で、定義の戻り型を
中心の番号で表す。入力には区間制約、通常の参照、dot の位置と receiver、型ごとの method 宣言、
宣言が要求する型引数を含める。method 本体の戻り型にも同じ番号体系を使う。

たとえば [Method.Tests.loop](Audit.lean) では、まず `get` を読む位置を登録し、
その receiver を作る `wrap` を後から登録する。辺の向きは呼び出す側から参照先である。

| 追加済みの method 辺 | その段階で分かること |
| --- | --- |
| なし | 中心 1 の下界は `box α`。2 から `box.wrap` の本体 3 への辺が必要になる。 |
| 2 → 3 | 3 の下界 `list α` が 2 に届き、0 から `list.get` の本体 4 への辺が必要になる。一般化はまだできない。 |
| 2 → 3 と 0 → 4 | 通常の参照 4 → 0 があるため、0 と 4 が同じ SCC に入る。全参照が確定し、区間を解ける。 |

### 下界の伝播と参照の確定

候補を決めるのは receiver の下界に現れた一番外側の構築子と名前である。上界だけからは
選ばず、型引数の中も探さない。候補が出ると、receiver が宣言の受け入れる型以下であることと、
本体の戻り型が呼び出し元の戻り型以下であることを加える。同じ本体を呼ぶ全箇所で中心を共有する。

- [IntervalPolicy.lean](IntervalPolicy.lean) は通常の区間の伝播と、有限個の部分項の間に
  制約を追加する規則を交互に適用する。ここでは不変な同じ構築子の上界同士の照合と、
  下界から見つかった method の制約を追加する。
- [head_exact と pick_exact](IntervalMethodChoice.lean) は、全規則で閉じたどのグラフでも
  下界に現れる構築子を使い、相異なる候補がちょうど一つのときにその宣言を選ぶことを示す。
  この下界は伝播規則で導ける情報に限る。ソルバーが選んだ一つの代入を探索の根拠にしない。
  [fixed_member](IntervalMethodModel.lean) は全箇所の選択が一意なら、制約を満たす
  **どの代入でも** receiver の構築子と宣言が選択に一致することを示す。
- [canClose_exact](IntervalMethodGraph.lean) により、現在の辺だけで行う検査が通る条件は、
  全箇所の選択が一意で、通常の辺と選択に伴う辺がすべて入っていることと同値になる。
  [settle](IntervalMethodSchedule.lean) は通常の辺から始め、伝播で見つかった未登録の辺を
  一本ずつ追加する。どの順で進めても、追加できる辺が尽きたときの SCC と一般化の結果は
  一括計算と一致する（Schedule.components、Schedule.result）。停止しても曖昧さや型の矛盾は残り得る。
- [component_exact と method_cycle](IntervalMethodScc.lean) は一意に解決した参照の
  往復路と SCC を結ぶ。入力の定義群と宣言表を固定すれば、閉じた後に登録済みの辺を増やしても
  保存結果は変わらない（stable_export）。SCC 自体の不変性には、根から到達できる範囲から
  未知の参照が新たに出ないという条件が要る（component_fixed）。

### 保存した参照と具体化

[IntervalMethodExport.lean](IntervalMethodExport.lean) の Binding は公開する関数の引数型、
戻り値の中心、環境から捕捉する番号を指定する。Instance は全選択が一意で、捕捉した番号で
外側の代入 ρ と一致し、定義群の制約と関数型 t を同時に実現する代入があることを表す。
principal_at は任意の群 p、登録済みの辺 G、公開する関数 b、ρ、t について次の同値を示す。

```text
(∃ x, p.exportAt G b = some x ∧ Offers x.scheme p.variance ρ t)
  ↔ p.dependencies ⊆ G ∧ p.Instance b ρ t
```

infer は G に計算した依存辺を使う。frozen は保存した全参照を一つの代入で同時に実現できる
ことを示す。[let_principal](IntervalMethodLet.lean) はこの関数を束縛して前節の任意の式で
使う場合の同値を示す。上の例では α が局所なら int と str の両方で呼べる。α を捕捉すると、
同じ呼出し結果をそれぞれ int と str として使う要求は満たせない。

[Query.freeze](IntervalMethodTerminal.lean) はさらに、群の出力に対する最後の dot 一つを扱う。
型に紐づく method があればその呼出しも群に入れて解く。候補がなく、可視 role が一つなら
その role を保存する。最後まで receiver が未知で role もなければフィールド要求を保存する。
複数の候補の曖昧さを下位の候補で解消しない。
[Frozen.run](IntervalMethodUse.lean) は環境と具体的な関数型を受け取り、
[admits](IntervalSpecialize.lean) で局所の中心を求解する。その型の戻り値は method の場合は
呼出し結果、role とフィールドの場合は要求を検査する receiver である。terminal_exact は
選択、区間の具体化、与えられた証拠の三条件と検査結果の同値を示す。たとえば未知の型で
role の `size` を選んだ後に `list int` を渡しても、適用できる impl がなければ失敗する。
`list.size` があっても選び直さない。

ここで一般化する単位は入力の定義群全体である。複数の群からなるプログラムを SCC ごとに
順次一般化する算法、ソースからの制約生成、union と cast、型引数のパターン別の宣言、
effect は範囲外である。群の内部の dot は型に紐づく method への解決を要求する。
最後の dot の role・フィールド要求から群へ制約を戻す場合は扱わない。role の結果は基底型とし、
適用可能な impl の一覧とフィールドの型は利用側から与える。

## 型区間を SCC ごとに一般化して後続の SCC で使う

[型 §4.7](../../spec/04-types.md#L251) の単相再帰と、[dot の解決 §6.4](../../spec/06-roles.md#L279)
で固定した参照を扱う。`Fresh.Interval.Scc` は前節の method 辺を確定してから、そのグラフを
強連結成分に分ける。一つの SCC を単相で解き、区間表を一度保存する。後続の SCC は同じ関数を
参照するたびに独立した型を取り出せる。環境から捕捉した中心だけは全体で共有する。

### 推論例

[Scc.Demo.linked](Audit.lean) は宣言を 3、0、2、1 の順で与える。下表は依存先からの処理順である。

| 順 | SCC | 型の制約と参照 |
| --- | --- | --- |
| 1 | `make` (1) | 引数を α とし、戻り型の下界に `list α` を持つ。 |
| 2 | `main` (0)、`list.get` (2) | `main(x) = make(x).get`。get は main を呼び戻す。make は保存済みの表から具体化し、main と get には一組の再帰仮定を使う。 |
| 3 | 利用側 (3) | main を int と str で呼ぶ。二つの参照で 2 番目の表の局所変数を別々に具体化する。 |

辺 `0 → 2` が見つかるまでは 0 と 2 は別成分であり、inferAt は一般化を保留する。
確定後に `main` に `int → int` と `str → str` を同時に要求すると成功し、
`int → str` を要求すると失敗する。保存した表の並びは新しい順なので、検査例では
`[[3], [0,2], [1]]` になる。

引数に int と str を渡すだけなら、両方を受け取る入力型 any がある。
Scc.Demo.separate では不変な `list int` と `list str` を make に渡し、型引数を固定する。
make と get を参照ごとに具体化すれば成功するが、その型引数を環境から捕捉した場合や、
二つの dot が中間の receiver 型を共有した場合は失敗する。

### 入力と処理順

- [Group](IntervalComponentSource.lean) は純粋な一引数関数の宣言番号、引数型式、定義ごとの
  区間制約、戻り値を渡す呼出し、dot、環境から捕捉する番号を受け取る。宣言 i の戻り型は
  中心 i である。dot は receiver を作る関数と method への二つの呼出しに展開する。
  最初の呼出しの結果と次の引数には、入力で指定した同じ型式を使う。
- 選択の段階では各定義の制約を個別に閉じ、戻り型の下界に現れる外側の構築子を取り出す
  （heads_exact）。前節の Block には構築子の印として型引数を any にした項を渡す。
  これにより別の定義の局所番号を同一視せず、通常の参照と選択された method の戻り値から
  構築子を伝播できる。型検査には元の区間と型引数を使う。
  [components](IntervalComponentDispatch.lean) はこの段階で確定した SCC と、展開した
  呼出しから計算した SCC が一致することを示す。
- [Program](IntervalComponents.lean) から始める場合は、参照先と各呼出しでの引数・結果の
  型式を直接与える。到達できる宣言数を順位とする。同一成分では順位が等しく、成分の外へ
  出る参照では順位が下がる。参照の両端に宣言があれば、
  [scheduled と schedule_once](IntervalComponentOrder.lean) により、各成分は外部参照先の
  全表がそろった段階で一度だけ処理される。欠けた宣言があれば infer は拒否する。

### 型判断と主性

[At](IntervalComponentTyping.lean) は各成分の全定義を一つの代入で検査する。同じ成分への
呼出しにはその代入による関数型を使う。外部への呼出しには、呼出しごとに参照先の導出を要求する。
導出の高さは成分をまたぐときだけ一段減る。Instance はある高さの導出が存在することを表し、
推論器には高さを与えない。captured_eq は捕捉する中心の値が一致すれば Instance が変わらないことを示す。

[build](IntervalComponentBuild.lean) は成分内の全制約と外部呼出しごとの要求を連立し、
frame は解を区間表として保存する。[project](IntervalComponentScheme.lean) は同じ表から
各宣言のスキームを取り出し、外部呼出しのために導入した局所変数も隠す。read_exact は
参照が閉じた任意の Program について、任意の宣言番号、環境、型で保存後の Offers と
Instance が同値であることを示す。

[Group.principal](IntervalComponentInference.lean) は任意の群 g、有限の利用要求列 qs、
外側の代入 ρ で次の同値を示す。各要求は宣言番号と要求する型式の組である。

```text
(∃ x, g.infer = some x ∧ (x.exports.query qs).Sat g.variance ρ)
  ↔ g.Meets qs ρ
```

右辺は全 dot に一意な選択があり、参照が閉じていて、同じ ρ の下で未使用の宣言を含む
全宣言に Instance があり、各要求にも要求型以下の Instance があることを表す。
[Exports.required](IntervalComponentSolver.lean) は全宣言の条件を保持する。別々の成分が
同じ捕捉変数に矛盾する要求を課せば、要求列が空でも拒否する。rejection は要求を与える前の
拒否と選択・環境の組が存在しないことの同値を示す。solve_exact と solve_sound は
利用要求を含めた解の存在と、実際に返した代入についての定理である。

[Built.required_exact](IntervalComponentAmbient.lean) は、成分の区間表から捕捉変数だけを
外に残した式を各成分につき一つ連立すれば、全宣言の条件を満たせることを示す。
[Built.required_iff](IntervalAmbientSize.lean) により、任意の外側の代入に対して、
関数ごとにスキームの結果を隠して連立する方式と同値になる。個別の呼び出しに対しては
引き続き、宣言ごとの型式と新しい局所変数を使う。

同じファイルの Built.leader_iff、required_count、Built.savings は全宣言を保存済みのとき、
必須条件の不等式数が各成分の区間表の不等式数の和になり、従来より少なくとも
宣言数（重複を除く）の 2 倍だけ減ることを示す。相互再帰する二関数の検査例では
20 件から 8 件になる。これは求解前の不等式数で、各成分の推論中に展開するスキームや
求解そのものの費用は含まない。

捕捉する型変数が空なら、[Built.isolated](IntervalIsolated.lean) により各成分で一般化に
成功することが必須条件の成立と同値になる。使用されない成分も含めて一般化の失敗を検出する。
検査済みの群では、以降の問い合わせから必須条件を外せる（Online.reuse_query）。

このとき整数・真偽値の署名は外側の型変数を参照しない。[Independent.permits_exact](ScalarIndependent.lean)
により、列に含まれる各署名が単独で成立することと、任意に固定した外側の代入で列全体が
成立することが同値になる。呼び出し先の異なり数を K とすると、表を作るのに必要な
単独の問い合わせは最大 4K 件である。型変数を捕捉する恒等関数では、整数と真偽値の
各署名が単独で成立しても、二つを同時に使えない場合がある。

[frozen](IntervalComponentUse.lean) は具体化した関数と、その成分内の全 dot の receiver を
一つの代入で実現でき、選ばれた宣言の所有型と一致することを示す。
[body_principal と body_rejection](IntervalComponentLet.lean) は全宣言を入力順に環境へ入れて
任意の LetPoly 式を推論する場合を扱う。

この同値の範囲は上記の制約入力と選択規則である。型式と参照をソースから取り出す段階、
引数の具体化によって初めて判明する構築子を使った再探索、role・フィールドへの保留、
union と cast、effect、全注釈による多相再帰は含まない。外部参照ごとに表の制約を複製するため、
大規模な依存グラフでの費用は未検証である。

## 保存したスキームを具体化しながら method 辺を追加する

[単相再帰と一般化 §4.7](../../spec/04-types.md#L251) と [dot の解決 §6.4](../../spec/06-roles.md#L279)
を前節と同じ Group の入力で扱う。[Online.infer](IntervalOnlineRun.lean) は
一般化できる SCC を先に解き、そのスキームを使って残りの dot の receiver を調べる。
たとえば `id(x) = x` はそれ自体には名目型の下界を持たない。
`id` を `list int` に適用すると、引数と結果の関係からその呼出しの結果に `list int` の下界が届く。
引数にも下界がなければ `id` だけでは所有型は分からない。

### 二回の探索で再帰が見つかる例

[Online.Tests.chain](Audit.lean) は、後から解決する get を入力の先頭に置く。
0 は `id` (1) に `list int` を渡した結果に wrap を適用する。3 は 0 の結果に get を適用する。
`box.get` (4) には 3 を呼び戻す辺がある。

| 時点 | 新しく保存する SCC | 探索で判明すること |
| --- | --- | --- |
| 初回 | 1、`list.wrap` (2) | id の具体化によって 0 → 2 が決まる。3 から使う 0 はまだ未確定。 |
| 二回目 | 0 | 0 を具体化すると結果の下界に `box int` が現れ、3 → 4 が決まる。 |
| 検証時 | 3 と 4 の相互再帰 | 4 → 3 と合わせて一成分として型を解く。1、2、0 の表は再利用する。 |

3 に `any → int` を要求すると成功し、`any → str` は失敗する。同じ検証ファイルの pair では、
呼び出し元、receiver を作る関数、method 名が同じ二つの dot を扱う。実引数と中間型を出現ごとに
区別するため、片方に `list.size`、もう片方に `box.size` が選ばれる。

### 一般化してよい範囲

最初から通常の呼出しと、各 dot の receiver を作る呼出しの辺を入れる。辺は参照元から参照先へ向く。
現在のグラフで未解決の dot を含む定義へ到達できる間は、その定義を参照する側も一般化を保留する。
長さ 0 の経路も数えるため、dot を含む定義自身も保留される。

- [warm_exact と Ready.exact](IntervalCacheReady.lean) は、参照の両端に宣言があり、それまでの
  保存履歴が正しいとき、保存済みの集合がこの条件で許される宣言全体に一致することを示す。
  各回の warm は依存先から順に処理し、既存の表は読み飛ばす。
- [Built.unique](IntervalCache.lean) は同じグラフで他の成分を処理する順番が異なっても、
  取り出す表そのものが一致することを示す。[Built.extend](IntervalCacheGrowth.lean) は
  未保存の定義から辺を足すとき、過去の保存履歴が新しいグラフでも正しいことを示す。
  [Resolves.unchanged](IntervalOnlinePlan.lean) により、最後まで解決したときも、既に保存した
  SCC のメンバーとその区間表は最終グラフで計算したものに一致する。

### 具体化と探索の一回分

[receiver_exact](IntervalReceiver.lean) は、呼び出し元の成分の区間制約と、そこで検査できる
呼出しを合わせて receiver の型を取り出す。成分内の呼出しには共有中の関数型を使い、
一般化済みの成分への呼出しにはその表から個別に具体化した型を使う。保留中の別成分への
呼出しはこの回の型の根拠に含めない。最終検証ではすべての呼出しを検査する。

[Round](IntervalWave.lean) では未解決の全箇所を同じ時点の情報で調べる。従来の下界の
閉包規則で各 receiver の外側の構築子を求め、同名の宣言が一意に決まった箇所をまとめて進める。
上界しかない場合や、候補を一つに絞れない場合は残す。新しい method 辺を加えてから次の回へ進む。
未解決数が毎回減るので、探索の深さを入力する必要はない。残りがあるのに一つも進めなければ失敗する。

[Probe.batch_eq](IntervalProbeBatch.lean) は、不変の構築子を含まない群で、同じ回の同じ SCC に
属する dot が一つの閉包を共有できることを示す。[pick_eq](IntervalProbe.lean) では、
変数の receiver を専用の場所に写してから下界を読む操作と、元の変数で読む操作が一致する。
[sees_eq](IntervalProbeIndex.lean) により、[差分更新する閉包](IntervalIndexed.lean) から
その変数の下界だけを読めば、従来の閉包で全辺を調べたときと同じ所有型が見つかる。
変数以外は従来の個別計算を使う。[Mono.resolve_shared](ScalarImage.lean) は再帰定義から
作った群では、後の回まで保留した箇所を含めてすべての receiver が変数であることを示す。

[Probe.infer_bound](IntervalProbeRun.lean) は成功・失敗ともに従来の探索と結果が一致し、
初期の dot 数を D とすると、探索は最大 D 回、共有表のための閉包構築は合計で最大
D(D+1)/2 回と示す。一つも進まない最終回も数える。個別計算への切替、SCC の計算、
各閉包の構築にかかる時間、最終検証はこの回数の評価に含めない。

[Probe.run_trace と infer_trials](IntervalProbeCost.lean) は各回の共有閉包で試みる
辺の登録を合計する。従来の探索から求めた各閉包の入力が最大 E 本、異なる部分式が
最大 n 個なら、全体の登録試行は D(D+1)/2 × (E + n(n−1)(n+1)) 回以下になる。
[Mono.resolve_work](ScalarImage.lean) は各入力の大きさを個別に使った上限も与える。
証明に使う履歴や部分式数は実行時には計算しない。E と n は具体化済みの制約についての
大きさであり、ソースの長さからの評価は含まない。

[Choice.future](IntervalOnlineSafety.lean) は、未解決箇所の呼び出し元から後で辺を加えても、
参照先がすべて宣言されている限り、拡張後の成分の型付けで receiver が取り得るのは
選択した構築子の型か any であることを示す。選んだ method の引数の制約まで満たせば
any は除かれる。frozen は、具体化した一つの関数とその SCC 内の全 dot の所有型を、
捕捉した中心を保つ一つの代入で実現できることを示す。

### 完全性の範囲

[Resolves](IntervalOnlineStage.lean) は各回の全箇所の選択・保留と探索の完了を表す。
選択の判断には、その時点で許される全成分を保存した表が存在し、下界から宣言を一意に選べる
ことを要求する。実行時のキャッシュは判断の入力に含めない。
[Resolves.sites と Resolves.unique](IntervalOnlinePlan.lean) は同じ入力から完了した計画が一意で、
各 dot が重複分を含めて過不足なく現れることを示す。[Resolves.typing](IntervalOnlineTyping.lean)
は、receiver への辺を先に置いたグラフでの型判断と、前節のように各 dot を一対の呼出しに
展開した型判断を結ぶ。

[Online.principal](IntervalOnlineSolver.lean) は任意の群 g、利用要求列 qs、外側の代入 ρ に対して、
次の同値を示す。

```text
(∃ x, infer g = some x ∧ (x.exports.query qs).Sat x.exports.variance ρ)
  ↔ ∃ plan, Resolves g [] g.dots plan ∧ (g.program plan).Meets qs ρ
```

rejection は定義群だけでの拒否条件、solve_exact と solve_sound は要求を含む求解、
body_principal と body_rejection は後続の任意の LetPoly 式を扱う。
ここでいう完全性には上記の探索規則が入る。宣言を仮に選び、その宣言自身の要求から
receiver を決める導出は含まない。無制約の `id(x).size` で最後まで型が未知のときに
role やフィールドの要求を残す処理は次節で扱う。
前節と同じくソースからの制約生成、union と cast、effect、全注釈による多相再帰は範囲外である。

## SCC で固定した role とフィールドを多相スキームに残す

[dot の解決 §6.4](../../spec/06-roles.md#L279) と
[一般化 §4.7](../../spec/04-types.md#L251) のうち、前節の純粋な一引数関数群を扱う。
名前空間は `Fresh.Interval.Scc.Constrained`。入力は同じ Group と、各宣言のスコープで
見える role の表 Scopes である。具体的な型がどの実装を持つかは一般化の後に与える。

例えば `f(x) = id(x).size` で、定義時に x の下界が分からず、見える role が Size だけなら、
推論器は x に対する Size の要求を保存する。この例では Size の結果型を int とする。
[Audit.lean の Constrained.Tests](Audit.lean) では次の差を検査する。

| 定義時の条件 | 利用時の条件 | 結果 |
| --- | --- | --- |
| Size が一つ | `Size box` の実装が一つ | `box → int` を受理する |
| Size が一つ | `box.size` と同名のフィールドがあるが実装はない | 拒否する |
| role がない | `size` フィールドの型が str | `box → str` を受理し、`box → int` を拒否する |
| 異なる role が二つ | 利用なし | 定義時に拒否する |

ここで box はテストにある `box int` の略記である。同じ ID の重複は一つと数える。

### 選択を固定する時点

[IntervalDeferred](IntervalDeferred.lean) は、単独の dot と同じ
[Block.Selected](IntervalMethodTerminal.lean) を各出現の receiver に適用する。
[Move](IntervalSettle.lean) の一回分は次のように進む。

1. 通常の呼出し、全 dot の receiver を作る呼出し、確定した method の呼出しで SCC を作る。
   名目型の method を一意に選べる箇所があれば、そのすべてに辺を加えて再び探索する。
2. どこも進まなければ、残った dot のうち呼び出し元の到達可能な宣言数が最小のものを選ぶ。
   front_dependency は、そこから到達できる保留中の箇所がすべて同じ SCC に属し、この集合に含まれることを示す。
3. この集合に、同名の名目型 method が登録されておらず、対応する role が一意の箇所があれば、
   その箇所だけをまとめて固定し、戻り型の下界を加えて手順 1 に戻る。forced_stable はこの選択が
   receiver の後続の下界に依存しないことを示す。未処理の箇所を含む SCC の一般化は引き続き保留する。
4. それ以外の場合は手順 2 の集合をまとめて扱う。名目型の候補が一つもない場合だけ、
   同名の role が一つならその ID と結果型を、role がなく receiver が未知ならフィールド名を残す。
   既知の receiver に対するフィールドの推測や、曖昧な候補からの選択は許さない。
   role の結果は呼び出し元の結果型の下界に加え、残りがあれば手順 1 に戻る。

[select_exact](IntervalSelection.lean) は探索と有限導出 Resolves の同値を示す。入力の dot 数で
探索を打ち切れることは Move.progress による。Resolves.sites は重複を含めた全出現の保存、
Resolves.unique は計画の一意性、Resolves.nominal は前節で解けた計画の保存を示す。
[Move.advance](IntervalQualifiedCache.lean) と Resolves.unchanged は、探索中に辺を加えた後も
role の下界と関連型の等式を加えた後も既存の区間表を再利用できることを示す。最終検査では確定したグラフの
スケジュールを一度作り、全宣言の検査とスキームの組み立てに使う。

### 定義と利用

[Scheme と At](IntervalQualifiedScheme.lean) では、同じ SCC の全宣言の型、呼出し、
保留した要求を同じ代入で検査する。別の SCC への呼出しは出現ごとに新しい代入を持ち、
捕捉した中心だけが共有される。[assemble](IntervalQualifiedBuild.lean) は成分ごとに
この本体を一つ作り、各関数の型をそこから取り出す。scheme_exact は任意の宣言番号、
外側の代入、型について、その具体化と有限の型付け導出の同値を示す。

- 定義時には全宣言の区間制約が一つの外側の代入の下で成立することを要求する。
  未使用の定義も検査する。erasure は実装の要求を保留したスキームの具体化が、
  role の結果の下界と関連型の等式を含むプログラムの通常の型付けに一致することを示す。
- 利用時には [Catalog](IntervalRoleCatalog.lean) の表が覆う型から receiver 型を求め、
  固定した解釈から得られる結果が呼び出し元の結果型以下であることを課す。
  role の可視実装 ID は一意でなければならない。
- [frozen](IntervalQualifiedSafety.lean) は選択した名目型の所有者と各要求への証拠が
  同じ代入で成立することを示す。missing_impl は、receiver が公開した関数の引数と同じ型式なら、
  その引数型で role の実装が一意に得られない限り、その型への厳密な具体化が失敗することを示す。

[principal](IntervalQualifiedSolver.lean) は任意の群 g、スコープ sc、有限の利用要求列 qs、
外側の代入 ρ について次の同値を示す。

```text
(∃ x, infer g sc = some x ∧ Family.Sat (x.query qs) x.variance ρ)
  ↔ Meets g sc qs ρ
```

Meets は、選択の導出があり、全定義が ρ の下で成立し、各要求についてその場所の Catalog で
具体化できる型が要求型以下にあることを表す。solve_sound は返す代入の健全性、solve_exact は
代入の存在に関する同値、rejection と solve_rejection はそれぞれ定義時と利用時の拒否条件を示す。

[後続の式](IntervalQualifiedLet.lean) では一つの Catalog を与える。
[Family.generate_exact](IntervalFamilyLet.lean) は、値の let で各出現が別々の候補を使え、
計算を伴う右辺では一つの型を共有するという既存の LetPoly.Typing との同値を示す。
body_principal と body_rejection はこの式と関数群を合わせた具体化と拒否を扱う。

### role の戻り型から次の method を選ぶ

[role の制約と関連型 §6.3](../../spec/06-roles.md#L91) に対応する
[Result](IntervalRoleResult.lean) は、基底型、any、名前付きの単項型構築子、関数型と、
次の三種類の変数で戻り型を表す。これらの名前は Lean 内の表現である。

| 署名中の式 | 具体化したときの意味 |
| --- | --- |
| `self` | この dot の receiver の型 |
| `param k` | この出現で選ぶ型引数。k が同じなら繰り返し現れても同じ型 |
| `assoc k` | 選ばれた実装が指定する関連型 k。実装が決まる前から他の制約を受ける |

例えば [ResultTests.chain](Audit.lean) には、次の呼出しに相当する二つの dot がある。
入力列では `get` が先にある。ここで `id` は多相な恒等関数である。

```text
f(x) = id(x).wrap
g(x) = f(x).get
```

`wrap` の role の戻り型を `box (assoc 4)` とし、`get` には `box α → α` の
名目型 method と、同名の role が二つ見える状況を考える。

1. 最初は `f` の結果に下界がなく、`get` を保留する。
2. `wrap` の role を固定し、新しい中心 β を置いて `box β` を `f` の結果の下界に加える。
3. β が未知のままでも `box.get` が選ばれる。名目型の method が優先されるため、二つの role は競合しない。
4. 利用側で実装が決まり、関連型 4 が str なら β に str を等置する。
   この例では box が不変なので、`g` の結果には str が流れ、int を要求すれば失敗する。

`cycle` は `f` から `g` への辺を加え、`get` 自身も box を返すようにした例である。
同じ SCC で `f` を一般化できない段階でも、結果の下界で選択が進む。
`twice` は role と名目型 method の組を二段つなぐ例である。

[Resolves.fresh と Result.realize](IntervalRoleSlots.lean) は、元の型式、区間の端点、
捕捉した変数、他の出現に割り当てた変数を保ちつつ、各署名の型引数と関連型を独立に配置できることを示す。
[同じ入力の需要](../../spec/06-roles.md#L237) については、この核では入力を receiver 一つとし、
同じ SCC で role ID と receiver の型式が一致するときに、共通する関連型の中心を等置する。
method 名が異なってもよい。通常の `param` は共有しない。別の SCC の変数番号が偶然一致しても
共有しない。後から SCC が合流したら、新しい成分の中で等式を作り直す。

[Guard.coherent](IntervalRoleSharing.lean) は具体化の代入で初めて入力型が等しくなる場合にも、
同じ role の同じ関連型は必ず一致することを示す。sharing_exact は、選択済みの計画について、
この等式を先に加えても、実装を伴う具体化の集合が変わらないことを示す。
定義時にはこの等式が矛盾の検出に役立つ。`ResultTests.conflict` では同じ関連型を
int と str にする二つの要求が、実装を探す前に拒否される。

### 実装の表と型引数の範囲

[Catalog](IntervalRoleCatalog.lean) は閉じた型の列に加え、局所変数を含む有限個のパターンで
receiver 型の集合を表せる。例えば `Unary.catalog` は `list α` という一行で、任意の有限型 α を
扱う。実装の候補 ID 列は構築子名と role ID で決まり、フィールド型と関連型は α を含む型式でよい。
`Unary.row_exact` と `Unary.covers` が、この表と具体的な型での検索との対応と、表が覆う型の集合を示す。

一般の Row を直接与える場合には、その行のあらゆる代入で、可視実装の列、フィールド型、
関連型が外部から与えた検索結果と一致することを要求する。複数行が同じ型に一致しても、
行を選ぶことで曖昧な実装を一つに絞れない。[Guard.discharge_exact](IntervalRoleEvidence.lean)
は入力から実装 ID が一意に決まった後に限り、指定された関連型を等式として課す。
[Guard.choices_exact](IntervalAlternatives.lean) は、各行の変数を利用場所ごとに隠した区間制約の
選言が、同じ receiver 型への要求の成立と同値であることを示す。明示された行の組合せは
直積を取るため、複数の要求や値の let を重ねると計算量が大きくなり得る。

### 署名を直接読む型付けに対する完全性

[Direct.At](IntervalRoleTyping.lean) は元の関数群の制約と確定した呼出しを使い、
各 dot の署名を型引数と関連型の代入で評価する。推論器が追加する区間の下界や、
中心番号を使った等式を型付けの前提に含めない。定義時には同じ入力に対する関連型の一致を求め、
具体化時にはさらに利用側からの証拠を求める。選択については前述の Resolves を共通に使う。

- [place](IntervalRoleTyping.lean) と [Agree.checks](IntervalRoleTransport.lean) は、
  全出現の型引数と関連型を同時に配置しても、元の呼出しと捕捉が保たれることを示す。
- [checks_exact](IntervalRoleBindings.lean) と [at_exact](IntervalRoleDirect.lean) は、
  実装を保留する場合も与える場合も、再帰の導出の各高さで二つの判断が一致することを示す。
- [Direct.principal](IntervalRoleSolver.lean) は上の principal の右辺を Direct.Meets に置き換えた同値である。
  Direct.solve_sound、Direct.solve_exact、Direct.rejection、Direct.solve_rejection は代入の健全性、
  解の存在、定義群と利用の拒否条件を扱う。Direct.body_principal と Direct.body_rejection は、
  同じ対応を後続の任意の LetPoly 式まで広げる。

完全性の範囲は上の探索規則、結果型の文法、表が覆う receiver 型に限る。関連型の値だけから
定義時の method を選び直すことはない。定義時の入力の同一性判定は型式の構文的一致までで、
任意の制約からの等しさの導出は含めない。次節では有限個の receiver に対し、入れ子の
`where` を含む impl からこの表を作る。実装本体は後述の Impl で検査する。
複数入力の dot、record の行推論、ソースからの制約生成、
union、cast、effect、全注釈による多相再帰は範囲外である。

## 再帰的な where の停止性と完全性

[role §6.2–6.3 と K2](../../spec/06-roles.md) に対応する `Fresh.Interval.Where` の断片。
型引数は具体化済みの有限木 `Named.Value` とする。まず宣言の検査を行い、その後、
見える impl の集合を固定して辞書を組み立てる。下のループ判定は宣言検査の外で使える別の解析である。

### どんな代入でも小さくなる条件

[universal](IntervalWhereSize.lean) は任意の子 c と head h について、次の二つが同値であることを示す。

1. 名前なしの引数の合計サイズが c で真に小さく、各変数の出現回数が c で増えない。
2. 任意の有限木の代入 σ について、cσ の合計サイズが hσ の合計サイズより真に小さい。

型変数一つを木に置き換えると、その出現ごとに「木のサイズ − 1」だけ増える。
逆向きには、まず全変数をサイズ 1 にし、次に一変数だけを十分大きな木に置き換える。
たとえば `R (F (F a))` から `S a a` への要求は、宣言上は 3 から 2 に減るが、
a がサイズ 2 なら 4 から 4 になる。この同値は一辺のサイズの性質に限られる。

### 辞書の導出

- [Pattern.accepts_exact](IntervalWhereMatch.lean) は、role と名前なしの入力列全体を同じ代入で
  再現できることと照合成功の同値を示す。引数がゼロの場合や、同じ変数が複数箇所に現れる場合も含む。
- [Rule](IntervalWhereRule.lean) の子の入力には head の変数だけを使う。親の関連型には子の
  関連型を使え、兄弟の出力間にも等式を課せる。子の番号は宣言中の参照先を表す。
  変数・子番号の範囲と出力名の重複を検査し、必要な出力が無い場合や等式の不一致は解決時に失敗する。
- [Registry.pick_exact と terminates](IntervalWhereRegistry.lean) は、一致する可視の impl の
  **識別子**が一つに定まる条件と、検査を通る宣言ではどの入力にも無限の子要求列が無いことを示す。
  同じ識別子が複数回見えてもよい。子の成否や期待する関連型で候補を絞らない。
- [Registry.resolve_exact](IntervalWhereResolve.lean) は、任意の宣言集合 r・要求 g・辞書 d について
  `r.resolve g = some d ↔ r.Valid ∧ r.Derives g d` を示す。Derives は各段で任意の照合代入を
  許し、全ての子の辞書を要求する帰納的判断である。根を含めて `g.mass + 1` 段で十分なことは
  search_exact で示す。入力によらない打ち切り上限はない。検査済みなら辞書は一意で、
  失敗は有限の導出が存在しないことと同値である。

[World](IntervalWhereCatalog.lean) は利用側の有限な receiver 一覧と宣言集合を受け取る。
一覧が制限するのは dot の receiver で、そこから呼ばれる子の型は一覧外でもよい。
例として、`list (list int)` だけを一覧に載せ、子の `list int`、孫の `int` を介して関連型を決定できる。
[Where.principal と solve_exact](IntervalWhereSolver.lean) は、利用ごとの辞書導出を要求する型付けと
SCC 推論の対応を示す。body_principal と body_rejection は後続の let 式の型と拒否を扱う。
この接続では一入力の role を使う。未確定の子入力を兄弟の制約で絞る処理、循環を持つ型グラフの
K2 検査、任意の receiver 集合を覆う記号表の合成は扱わない。

### 型が増え続ける場合も判定できる断片

[Prefix.Program](IntervalWherePrefix.lean) は head を `R (F a)`、各子を
`S (G₁ … (Gₙ a))` に限る。子の数も n も 0 でよい。ここではサイズ検査を仮定せず、
一意に選ばれた impl から子へ進む [Registry.Edge](IntervalWhereRegistry.lean) が
無限に続く経路の有無を調べる。候補が無い場合と複数の識別子が競合する場合はそこで止まる。
ある子の失敗で兄弟を省略する実行順序には依存しない。

| 要求の展開例 | 判定 | 理由 |
| --- | --- | --- |
| `R (F a) → R a` | 停止 | 残りの入力に戻ってから同じ規則を再利用できる |
| `R (F a) → R (F (F a))` | 無限 | 要求全体は毎回異なり、サイズが 1 ずつ増える |
| `R (F a) → S (G (F a))` | S による | `S (G b) → R b` なら元の要求に戻り、S が子を要求しなければ止まる |

[Stack](IntervalWhereStack.lean) は外側の構築子から順に型をスタックとして読む。
[walk](IntervalWhereWalk.lean) は先頭部分を読み終えた時点で取り得る全 role を残りの入力へ渡す。
[table](IntervalWhereTable.lean) は、先頭を処理する再帰呼び出し中だけ同じ「role と構築子」の組を除く。
途中でその組の処理が再び必要なら無限展開となる。処理を終えた後は同じ組を使える。
有限な組の集合で探索は終了する。分岐や重複が多い場合の計算量の上界は証明していない。

- [Stack.loops_exact と trace_step](IntervalWhereLoop.lean) は無限経路の存在と判定の同値を示し、
  無限と判定したときに任意の段までの経路を計算する。
- [Prefix.Program.loops_exact と growth](IntervalWhereAnalysis.lean) は、具体化した impl の展開に対する
  同値と、上のサイズが増え続ける例を示す。
- [witness_sound と witness_exact](IntervalWhereWitness.lean) は宣言集合全体を判定する。
  どれかの入力で無限展開するなら、任意に与えた型に構築子を一つ付けるだけで反例を返せる。
  `none` は全入力で無限経路が無いことと同値である。

この解析は仕様の宣言検査を変更しない。サイズ検査に落ちても展開が有限な場合があり、
展開が有限でも辞書の構築に失敗する場合がある。

## 型区間に対する全称量化

たとえば `a → a` という署名に対して、恒等関数はどの a でも使える。
常に整数を返す関数は `a = int` なら使えるが、`a = str` では使えない。
この違いを、既存の有限木の区間ソルバーを一度呼んで判定する。

[Universal.solve_exact](IntervalUniversalSolver.lean) は任意の変位宣言 d、区間制約 cs、
固定する変数の有限リスト K に対して、次の同値を示す。

```text
solve d cs K が成功する
  ↔ ∀ ρ, ∃ σ, (∀ i ∈ K, σ i = ρ i) ∧ Center.Satisfies d cs σ
```

K に含まれるのが rigid な型変数である。残りの変数は ρ に応じて変わってよい。
たとえば `b = box a` で a だけ固定すると成功し、a と b を独立に固定すると失敗する。
既存の Interval.Rigid は型構築子の引数に対する不変性を扱う。全称量化には
その上に構築した Center の通常の型比較、等式、上下界をすべて使える。

- [Universal.instantiate](IntervalUniversal.lean) は制約中のどの構築子名よりも長い
  相異なる名前を作り、固定する型変数をそれぞれ新しい名目型に置く。解の中で、新しい名前を
  先頭に持つ型全体を任意の型に置き換えても、共変、反変、不変のすべての比較が保たれる。
  置き換え先の型に同じ名前が含まれても、その中には再帰しない。
- solve_sound は成功時の解を任意の ρ に具体化する。counterexample は失敗時に、
  この新しい名前を使った代入に対して局所変数の解が一つもないことを示す。
- [formula_exact](IntervalUniversalSolver.lean) は Formula の外側の変数を固定し、
  内部の証人を存在量化する。[accepts_exact](IntervalUniversalTyping.lean) は
  これを純粋な LetPoly 式と宣言された結果型に適用する。文脈には多相の項も置ける。
  [named_exact](IntervalUniversalNames.lean) は構造を持つ変数名を出現位置から採番し、
  同じ名前を同じ変数として扱う。

### 等式を仮定した署名検査

子の関連型に `item₁ = item₂` という条件があるとき、両者を独立に固定すると、
一方を受け取り他方として返す正当な本体まで落としてしまう。そこで先に等式を解く。

1. [scan_exact](IntervalUnifyStep.lean) は構築子の不一致、全ての式が同一の場合、
   ある変数に対する代入が必要な場合を区別する。
2. [occurrence と reduce_scope](IntervalUnifyReduce.lean) は、変数が自分自身の真の部分木になる
   等式に有限木の解がないことと、変数の消去により残る変数の範囲を狭められることを示す。
3. [Unify.principal](IntervalUnify.lean) は計算した代入の全具体化が元の等式の全解と一致することを示す。
   under_exact は等式を満たす全代入で式が指定の型を持つことと、単一化後の全称検査の同値を示す。
   単一化の対象は等式だけで、method 本体の型付けには引き続き部分型を使う。

## impl の本体と辞書の型付け

[role §6.1–6.3](../../spec/06-roles.md) のうち、role と impl の名前解決後を扱う。
宣言された method は型と省略時の本体を持つ。receiver がある場合は型と本体の引数に明示する。
関連型の既定値は展開済みとする。本体は純粋な LetPoly 式で、辞書から読む method を
自分の role、次に各 `where` の子の順に並べた文脈で検査する。各辞書内では role の宣言順を使う。
自分や同じ辞書の別の method を呼べるように、検査中はその署名を仮定する。

例として、入力 a に対して関連型 item を返す method `extract : a → item` を考える。
入力が `int → a` の実装では、入力 a の子辞書を要求し、親の item に子の item を使う。
本体 `λf. child.extract (f 1)` はこの署名を満たす。子の item が a に等しいという仮定が
ない場合に `λf. f 1` と書くと、検査は失敗する。特定の呼び出しでたまたま両者が
同じ型になる場合も、宣言検査の結果は変わらない。

- [Impl.layout_exact](IntervalImplLayout.lean) は入力数、名前の重複、署名の変数の範囲、
  未宣言の method、関連型の過不足、子の出力への参照を検査する。
  [check_exact](IntervalImplSignature.lean) は、明示の本体を優先し、省略時には既定の本体を使い、
  必須の本体がすべて揃った上で、出力等式を満たす任意の代入で各本体が署名を満たすことと同値である。
  この判断は子の辞書の署名を仮定する。現在見えている具体的な子の実装には依存しない。
- [equations_exact、outputs_total、head_exact](IntervalImplOutputs.lean) は、辞書の構築に成功すると
  出力等式が成立し、全ての関連型が得られ、署名中の関連型に解決結果を代入できることを示す。
  [specialize](IntervalImplSpecialize.lean) はこの代入で子の method の型も同時に具体化する。
- [Program.accepts_exact、resolve_sound、certified_exact](IntervalImplDictionary.lean) は
  可視の全宣言を検査する。解決に成功した辞書は、根から全ての子まで各 method 本体が
  その場所の具体的な署名で型付けできる。検査済みなら従来の Derives で導ける辞書は全て得られる。
  Certified.ports は各 method が参照する型引数・関連型の取得成功を示す。
- [Program.dispatch](IntervalImplDispatch.lean) は、前節の World.Checks を満たす一入力の
  role 呼び出しについて、同じ可視集合を使い、該当 method の署名が呼び出しの署名と一致すれば、
  認証済みの辞書と、その結果型が呼び出し側の上界を満たす本体が得られることを示す。
  この接続での結果型は self、関連型、基底型、any、型構築子、関数型からなる。
  method 固有の型引数を持つ結果と、ソース名からこの対応を求める処理は範囲外である。

等式の仮定自体が矛盾する場合、全称含意は空の解集合上で成立する。必須の本体を省くことはできず、
この仮定から実際の辞書を構築することもできない。矛盾した宣言の診断方針はここで定めない。
保証は辞書の解決と静的な型付けまでで、再帰する method の実行の停止性や評価器の型安全性は含めない。

## struct の rank 2 フィールド

[型 §4.6](../../spec/04-types.md) の注釈された struct フィールドに対応する。
構造体の型引数を全フィールドで共有し、各フィールドの型だけに出現する変数をその場で全称量化する。
例えば `∀a. a → a` というフィールドは同じ構造体から二度取り出し、片方で int、もう片方で str を使える。
a が構造体自身の型引数なら、一度 int に固定した同じ構造体から str 用には取り出せない。

- [RankTwo.check_exact](IntervalRankTwo.lean) は特定の構築地点で、外側の代入 ρ と
  捕捉する入力の型を固定し、各フィールドの本体が全ての局所型について宣言された型を持つことを検査する。
  generic_exact は外側の代入についても全称量化する。外側と局所で同じ番号の変数を使っても、
  構造体の型引数に指定したものだけが共有される。specialize は全ての構築地点での検査との同値を示す。
- [projection と scheme_exact](IntervalRankTwoUse.lean) は、各取り出しが許す型がちょうど
  そのフィールドの具体化であり、検査済みの本体がどの具体化でもその型を持つことを示す。
  principal、admits_exact、rejection は、取り出したフィールドを束縛として読める後続の式に対する
  型の集合、指定型の可否、拒否の同値を示す。未使用のフィールドも構築時に検査する。
  genericUse_exact は結果型の注釈を与え、全ての外側の代入で構築と利用をまとめて検査する。

対象は純粋な式と、フィールドを文脈へ取り出した形の利用である。注釈なしでの多相ラムダ引数の推論、
全称型を含む struct 間の部分型、effect 行の量化、role 制約を持つ多相フィールドは扱わない。

### field のエフェクト行と ref の例

[章4.6](../../spec/04-types.md) の field に現れる行変数は構築側で全称量化する。
[Open.field_exact](RigidRow.lean) は値の代入と捕捉環境を固定し、任意の行の代入に対して
本体が型付けでき、結果の値と操作が宣言の範囲に入ることと、検査成功との同値を示す。
宣言側の上界は固定された操作と行変数の和である。本体側の行には有限の引き算も許す。
許可されない行変数が残るときは、引いた全ての操作と固定分の外から新しい操作を選べる。
検査対象は印の包含であり、操作の型引数の比較には別途区間制約を使う。

[FieldProjection](FieldProjection.lean) はコールバックを一つ取る field を呼び出す側を扱う。
struct の型引数を代入した後のコールバックの許可行と呼び出し結果の行は、
それぞれ固定の印と field 内の行変数の和である。コールバックの実際の行から
許可行の固定分を除く。残りがあるのに入力側の行変数がなければ解はない。
入力の行変数が全て結果にも現れるときは残りを結果に加える。結果に現れない
行変数が一つでもあれば、残りをそこに割り当てられる。
`Transfer.project_exact` は任意の上界について、ある代入で呼べて結果が上界に収まることと、
計算した行が存在し、上界に収まることの同値を示す。行変数の代入は呼び出しごとに選べる。
`Transfer.principal` は受け取る関数の入力と出力の比較を外側の値の制約に加え、
全ての解を保存する。対象は値と行の変数が独立した場合で、呼び出しの返り値の比較は外側に残す。
出力の印の個数は結果の固定分とコールバックの実際の行の長さの和以下である。

[FieldScalar](FieldScalar.lean) は、引数をそのまま返すか整数・真偽値を返す閉じた
lambda を渡す場合を扱う。`typing` は期待する入力型を恒等関数の両端に置き、
定数関数の入力を `any` とする比較が `LetPoly.Typing` による lambda の型付けと一致することを示す。
`principal` は任意の呼び出し列と外側の制約を一度に解く。各呼び出しの受け手と
field は解決済みであり、共有する型変数は全体で同じ代入を取る。
`edge_count` の制約数は呼び出し数の二倍である。`inline` はコールバックの実行を
引数か定数の取り出しに縮めても値が等しいこと、`update` は下の参照モデルでこの簡約が
更新後の状態を保存することを示す。

[RefField](RefField.lean) は `ref 'e 'a` をこの規則の具体例として調べる。
`Reference` の field は `run` のみで、格納型と所有する印を共有し、更新関数の行と
早期 return の条件は射影ごとに選ぶ。`handled` の対象は所有する印に届いた要求である。
`get_exact` は更新関数から早期 return することで現在の値を取得し、書き戻しを行わないこと、
`update_exact` は更新時の状態と外部要求への全応答が更新関数の計算に一致することを示す。
ここで局所 return は別の出口、格納状態は継続に渡す値で表している。

[RefInterval](RefInterval.lean) は、型引数 A に対して入力 I、出力 O の関数を
`A → A` として渡す条件が通常の関数の部分型規則から `O ≤ A ≤ I` になることを示す。
`principal` は外側の制約と全更新、初期値と読み出しの要求を同じ型区間で解き、
任意の代入について解集合を保存する。追加する端点は更新ごとに二つ、初期値と各読み出しに
一つずつである。求解時間の上限は含まない。
この例は field の契約と局所 handler の意味を検証する。標準ライブラリのソースからの変換、
別々の参照型どうしの比較、任意の再入を含む実装の検証は含まない。

### 局所 handler の消去と単相化

[ShallowFold](ShallowFold.lean) は [章5.3](../../spec/05-effects.md) の shallow handler のうち、
値の腕が恒等で、操作の腕が値を返すか末尾で一度再開するものを扱う。
操作に対応する腕がなければ、外に転送した要求がどの値で再開されても元の handler を保つ。
腕が `k v` を返せばそのまま再開し、`run s: k v` を返せば明示した引数で包み直す。
操作は解決済みの印で比較する。語は自然数とし、unit の引数は 0 に消去する。

`save (f (load()))` の `f` 内から早期 return する読み出しは、`sub` が
後続の書き戻しを捨てるため `load()` と等しい（`escape_read`）。
`suspend_update` は更新中に別の要求が外へ届いたときの全ての再開結果を記述する。
印の異なる要求を一致したものと扱うことはない。

[FoldCode](FoldCode.lean) は外部入力または定数を handler の引数と直前の返答として保持する。
操作に渡せるのは直前の返答か定数である。`compile_exact` は戻り値か最初の未処理の要求を
正確に求めること、`closed_iff` は閉じたコードを出せる条件が実際に戻ることと同値であることを示す。
後者の判定は型検査とは別に行う。

[FoldLocal](FoldLocal.lean) と [FoldImage](FoldImage.lean) は一つの局所状態について、
閉じたスカラーの更新を並べ、最後に一度読むプログラムを扱う。
`principal` は初期値と読み出しと全更新を任意の外側の区間制約と合わせ、解を保存する。
`complete` はこの判断を満たす代入の存在と単相化コードの生成成功の同値を示す。
`generated` は出力のリンク可能性と、初期値の種類が一致する全ての入力での
`Mono.Entry.run` による実行結果を示す。格納型の上界が `any` でも、最後の値の種類が
確定していればその種類の入口を出せる。操作列を調べる回数は更新 n 回に対し 2n + 1 以下で、
生成する本体は入力か定数を返す一命令である。名前解決、型区間の求解、印の比較の時間、
任意の handler の除去とネイティブコードの正しさはこの上限・証明に含まれない。

### 添字アクセスと参照の読み出しの異常終了

[RefField](RefField.lean) の `get_iff` は、読み出しで元の値が直接得られるための必要十分条件を
与える。`valid_without_read` はどの格納型でも field の条件を満たしながらコールバックを
呼ばない実装を構成する。`get_exact` は `make` に対する定理である。

[Fatal](Fatal.lean) は [章3.2](../../spec/03-expressions.md) と [章4.6](../../spec/04-types.md)
の異常終了を機械の結果に置く。内部の `Except` はソースの値には現れない。
`no_continuation`、`no_handler`、`no_wrap` は任意の後続、捕捉する印、腕に対して
異常終了を保存する。`index_exact` と `index_stop` は任意の有限列と整数について
位置の判断と値の一致、範囲の外での異常終了を示す。`index_pure` では操作の上界が空になる。

`read` では `run` の後に異常終了を置く。`stored` は通常の構築関数でこれを消去できること、
`first` は渡した値の列が空なら異常終了し、一つ以上なら先頭の値で脱出することを示す。
`safe_field_can_stop` は field が型の条件を満たす場合にも異常終了が起こりうることを示す。

[CaseMessage](CaseMessage.lean) は [標準の添字アクセス](../../lib/std/list.yu) で使う
添字と長さを、名前解決済みの二つの補間として扱う。`Message.index_stop` は
任意の有限列と符号付き整数について、異常終了する条件とそのときの文面を定める。
範囲内なら補間を実行せずに要素を返す。[RunFatal](../RunFatal.lean) は Rust で
標準ライブラリから変換した添字アクセスと、ソースから実行した結果を Lean と照合する。
負の添字と多倍長の添字でもエラー文全体を比較する。

### 名前付き enum に対する関数の特殊化

[CaseTable](CaseTable.lean) の対象は、解決済みの enum 一つを先頭引数で受け、
各腕が中身、追加の引数、スカラー定数のいずれかを返すか、異常終了する関数である。
`compile_exact` は宣言と引数の妥当性、網羅性を検査する。実行用の表はタグごとに一枠で、
`lookup` は同じタグに対する最初の腕との一致を示す。型検査では全腕を残す。
`principal` は任意の呼び出し列と外側の制約に対し、受理する割り当てが宣言的な
`Accepts` と一致することを示す。`complete` はそのような割り当ての存在を判定する。

[CaseImage](CaseImage.lean) は既知の構築子と整数・真偽値の実引数を扱う。
結果にだけ制約を課すため、値がない型引数には結果の要求型そのものを選べる
（`eliminate`）。`compact_exact` と `compact_size` は呼び出しごとに生成する
不等式を最大二本に縮めても解の集合が保存されることを示す。これは生成本数の上界で、
外側の制約を含む求解時間の上界は含まない。

`generate_exact` は一つの呼び出しについて生成の成否と型付けの存在の一致を示す。
`generate_sound` は受理する全ての割り当てと任意の外部関数に対し、
返り値の型、リンク可能性、単相コードの結果、または異常終了の文面を保存する。
標準の二腕について、`index_agrees` は任意の固定文面で [Fatal.index](Fatal.lean) と、
`index_formatted` は添字と長さを埋め込んだ文面で `Message.index` と結果が一致することを示す。

異常終了の文面には固定文字列、構築子の中身、追加の引数を順に並べられる。
`readable` は呼び出しの形が合えば、補間の全参照が有効であることと、文字列を最後まで
展開できることの同値を示す。`Message.write_eq` は順に追記する処理が元の展開と
同じ文字列を作ることを示す。閉じた式と実行時に入力を受け取る関数の両方で使う。
構文解析、名前解決、一般の書式指定、ホストの終了処理は定理の外にある。

### 実行時に構築子を受け取る関数

[CaseDynamic](CaseDynamic.lean) は同じ関数を、enum の型引数と追加引数の型
（整数または真偽値）に対して一度だけ単相化する。呼び出しごとにタグも値も変えてよい。
`complete` は生成の成功が、宣言、実引数の型の個数、全腕と外側の制約を満たす
割り当ての存在と同値であることを示す。`required_exact` と `required_size` により
各特殊化で追加する不等式は二本以下になる。

[CaseBundle](CaseBundle.lean) の `pack_at` は異常終了する腕を命令列から除いた後の
タグと入口番号の対応を示す。`bound` ではタグの表の長さが腕を選択した後の構築子数に、
コード本数が値を返す腕の数に一致する。`invoke_eq` はリンク後の VM と
[ネイティブ実行モデル](NativeDrive.lean) で、どの入口でも一段の実行で返ることを示す。

`Dynamic.run` は一つの生成結果について、適合する**全ての実引数**に対し
元の最初に合う腕と実行結果が一致し、正常終了する値は全ての解で要求型に収まることを示す。
`rejected` によって、外部入力の拒否は、enum の所有者、タグ、値の有無と型、
追加の引数の個数と型の不一致に限られる。異常終了を選ぶ入力も同じ検査を通る。
`comparisons` が数えるのは追加引数の型比較回数であり、実引数と仮引数の個数の
小さい方を超えない。多倍長整数の処理や診断文の組み立てにかかる時間、
Cranelift 自体の正しさはこの保証に含まれない。

### 呼び出し側の制約から入力型を得る

[CaseInstances](CaseInstances.lean) は同じ定義を使う複数の呼び出しと、
呼び出し側の制約を一度に解く。`Instances.exact` は推論の成功と全ての呼び出しを
同時に型付けする解の存在が同値であることを示す。`sound` は得られた解が実際に
それらの制約を満たすことを示す。

`profile_exact` によれば、選んだ解で enum の型引数と追加引数の型が全て
`int` または `bool` のとき、かつそのときに限り、実行用の入力型が得られる。
入力型が得られない場合も型付けは残る。他の解で単相化できるかは判定しない。
`run` はこの入力型に合う全ての呼び出しで元の実行結果と単相コードの結果が一致し、
返り値が選んだ解で要求型に収まることを示す。`sharing` は入力型の列が等しければ、
要求型が違っても同じプログラムを生成することを示す。

[RunInstances](../RunInstances.lean) は `opt` の中身と既定値を返す二つの腕を持つ
関数について、呼び出し間で共有する変数と上下界を変え、受理、生成保留、単相コードを
[Rust の実装](../../crates/yu-core/examples/run_dynamic/instances.rs) と照合する。
Rust の共有表の操作回数や求解を含む実行時間は証明の対象外である。

## 普通の関数を handler 型として使うときの effect

[effect §5.2–5.5c](../../spec/05-effects.md) と
[推論 §10.3、§10.17](../../spec/10-inference-core.md) の解決済みの断片を
`Fresh.Effect` で扱う。例は [Audit.lean](Audit.lean) の `Fresh.Effect.Tests` にある。

### 起動時の cast と型推論

本体の行が E の普通の関数を、引数の計算の行が F、出力行が G の場所へ渡す。

```text
A → [E] B  ⟶  A [F] → [E ∪ F] B  ≤  A [F] → [G] B
force f arg = arg.bind f
```

左の変換で引数の計算を受け取れるようにする。変換した関数を起動すると、引数を評価し、
返ってきた値を f に渡す。f が値を捨てる場合にも引数の要求は伝播する。引数の途中で
処理を打ち切れば f は走らず、継続を複数回再開すれば各経路で残りの計算が走る。
本物の handler は受け取った計算を実行せずに返ることもできる。

- [Adapt と omitted_exact](EffectCast.lean) は左の変換を矢印の順序から分離し、
  適合条件が `E ⊆ G ∧ F ⊆ G` と同値であることを示す。入力行を省略した普通の関数と、
  入力行が空の計算を受け取る handler は区別する。既存の handler 同士には入力反変・出力共変を使う。
  cast_sound は任意の入出力の値の条件で成り立つ。universal_cast は値を自然数に絞っても、
  行 E を守る全ての関数について安全であるために両方の包含が必要なことまで示す。行は無限でもよい。
- [Offer.insert、pass、pipe](EffectDemand.lean) は解決済みの有限行で判定と挿入を実行する。
  [least_output と pipe_inferred](EffectChecked.lean) はパイプの出力に E と F の和を選べば
  必ず挿入でき、その和が最小であることを示す。要求の重複や列挙順には依存しない。
- [Site.solve_exact と generic_exact](EffectIntervals.lean) は複数の利用地点について、
  値型の変数を共有した区間制約と行の判定を一緒に検査する。前者は全地点を満たす代入の存在、
  後者は指定した変数の全ての具体化に対する残りの代入の存在と同値である。
  [solved_insert](EffectChecked.lean) は解が得られた全地点で、渡す関数が自身の宣言を満たせば、
  実際の挿入結果が期待する行を満たすことを示す。

### 同じ operation の二つの出所

内側で `arg | f` を handler で囲み、arg と外から渡された f が同じ operation を要求する場合を考える。
既定ではその場の arg の要求は処理できる。f の要求は外へ渡る。引数の要求に応答して再開した場合も
f は走るが、shallow handler が再開した継続を自動で囲み直すことはない。

- [要求木](EffectTrace.lean) は返り値、要求、payload、全ての応答に対する継続を持つ。
  [残余の計算](EffectResidual.lean) は無条件で全 payload を覆う arm だけで対象の出現を引く。
  guard 付きの arm では要求を行に残す。別の operation や保護された同じ operation も残る。
  Fits.handle_bound は継続に元の入力行を与え、残余に両 arm の行を加える。
  checkArm は外から来た計算を処理する arm の許可を検査する。許可した要求の出現は要求しない。
- [origin と move](EffectOrigin.lean) は親の宣言 ID、operation 番号に加えて、
  各境界の符号付き重みを区別する。全座標がゼロの要求が現在位置で見える。
  [capture_exact](EffectVisibility.lean) は任意の境界列について、呼び出し元の要求が内側の
  handler と一致する条件を、同じ key かつ途中の全境界で許可されたことと同定する。
  省略は全てを保護し、列挙は指定した family を許し、`[_]` はその境界で全てを許す。
  同じ境界を繰り返せる。もともと重みが −1 の要求は +1 で見えるため、任意の符号付き行に
  無条件の非捕捉を仮定しない。
- [carry と cross](EffectTransport.lean) は関数の入力を逆向きに、出力を順向きに運ぶ。
  引数の計算の途中の要求、ペアや返り値の中の関数も対象である。force_cross と
  [insert_across](EffectBoundary.lean) は境界の前後どちらで変換しても一致することを示す。
  imported_bound では移した関数本体の行に、その場で渡す引数の行がそのまま加わる。

### 式の実行と非捕捉の範囲

[Expr](EffectSyntax.lean) は変数、関数、計算を受け取る関数、ペア、束縛、適用、パイプ、
高階引数、要求、handler と境界を含む。式の添字は字句上の境界数である。
[reference](EffectEval.lean) は要求の発生位置を記録する。compile はその場で重みゼロの
要求と handler を作り、境界で環境と結果を変換する。両方とも解決済みの式を入力とする。

- [Expr.correct と closed](EffectCorrect.lean) は全構文について、位置を合わせると両者の
  要求木が等しいことを示す。閉じた式には境界ごとに別の座標を割り当てる。
- [Expr.local_origin](EffectLocal.lean) は式が使っていない座標での由来の条件を、
  環境から求める。閉じた式ではその条件を外から仮定しない。
  [Expr.probe_closed](EffectHygiene.lean) は入力が自然数の任意の閉じた普通の関数、
  任意の引数式、arm、payload 判定について、許可しない key の handler を
  パイプ全体から引数部分だけに移せることを示す。再開後の f の呼び出しは継続に残る。
- [Expr.adapter_isolation](EffectActivation.lean) は関数の内部で使う全座標の後に一つ座標を追加する。
  そこで許可されない key は、関数を得るまでの計算でも、挿入に成功した関数の本体でも捕捉されない。
  この等式では引数の計算が起こす要求を制限しない。関数本体の行宣言の検査は別の前提である。
- [Expr.escape_exact](EffectEscape.lean) は §5.4 の例で、callback の引数 x、内側の y、外側の z を
  任意に取る。パイプでも高階引数でも、非公開なら x、公開なら z を返す。仕様の例では x は 0 である。

値の基底、payload、応答は自然数、式の handler は一つの operation arm と恒等の value arm に限る。
region は保護と解除の対を明示した箇所であり、内側で発生した要求が解除で負の重みを持つ場合もある。
全ての呼び出しを region で囲む規則は置いていない。

## 親コンストラクタごとの effect 行と handler の型

[章5.1a](../../spec/05-effects.md) と [章10.3.1](../../spec/10-inference-core.md) の
2026-12-12 の決定を扱う。検証例は [Fresh.Effect.OpenTests](Audit.lean) にある。

### 関数を渡した先で親が残る条件

2026-12-26 のユーザー決定（[章5.5](../../spec/05-effects.md)、[章7.3](../../spec/07-display.md)）に従い、
[Callback.expand](ScriptCallbackParents.lean) は、通常の関数引数の潜在行にある各出現を
同じ親の全宣言操作に広げる。どの操作にも元の出現と同じ符号付き重みを与える。
直接の計算引数や局所の要求はそのまま扱う。

- `projected` は、広げた行から操作ごとに引いた結果と、元の行から全操作が除去対象の親だけを
  引いた結果で、残る親と重みの組が一致することを示す。重みが一つでも 0 でない出現は残る。
- `graph_projected` はこの同値を [Filtered.summary_exact](ScriptRowPermissions.lean) の
  各経路の残余に適用する。`upper` は、関数引数の出現が宣言済みであれば、元のグラフで
  必ず結果に届く出現が、入力を広げても必ず届くことを示す。
- [siblings.yu](../../papers/type-theory/examples/siblings.yu) に対応する `Examples.siblings` では、
  `get` だけを要求する関数を渡すと、`get` と `peek` の片方を捕捉しても `box` が残る。
  両方を捕捉すると消える。`Examples.outer_weight` では外側の保護が残り、両方の腕があっても
  行に残る。実行時には、要求が可視で、操作とパターンが合う腕を選ぶ。

この断片では、全操作の宣言表と関数引数の位置を入力とする。ソースからの抽出と Rust 実装との
対応は検証の範囲に含めていない。

### まだ未知の型引数を一つにまとめる

`ref_update` に書き込みと読み出しがあり、書き込みで `'a` と `'d` の値を送り、
読み出しで `'c` の値を要求する例を考える。この親の引数は一つである。その二つの面を次のように読む。

```text
受け取り側     'a | 'd
再開の要求側   'c
```

行の合流だけで `'a` と `'d` を単一化することはない。受け取った値をどれでもそのまま
読み出しの応答に使うなら `'a | 'd ≤ 'c` が必要になる。受け取りの後で計算を打ち切るなら、
この転送の制約は生じない。

- [Groups.together](EffectOpen.lean) は任意の未解決の二つの型引数列について、合流直後の
  親が一つで両方の由来が残ることを示す。support は重複のない列挙用の上界で、
  減算後に空になった欄も残り得る。実際の出現を読む events の所属条件は events_exact で与える。
- [Permission.by_parent と Events.after_arm](EffectParents.lean) は許可を親で共有し、
  handler の後に出現が一つでも残れば親が残ることを示す。
  [Groups.capture_exact と subtract_exact](EffectSubtract.lean) は、同じ親、同じ operation、
  同じ保護位置の要求を一緒に扱う。arm の入力は減算前に記録する。
- [Groups.parameter と captured_parameter](EffectShared.lean) は親の引数位置ごとに一つの区間を作る。
  各 operation の署名から与えられた payload 側と応答側の使用情報に従って型を集める。
  receive_union と resume_intersection は合流の意味を任意の代入について示す。
  ある arm には、その arm の対象となる operation の可視な出現だけが寄与する。
- [Use.generate_exact と Contracts.solve_exact](EffectContracts.lean) は、受け取り側への型要求、
  応答として送る型、任意の入力をそのまま返す場合の制約を区間ソルバーにつなぐ。
  応答側が空の型になっても、それだけで行を拒否しない。実際に再開する箇所に応じた検査になる。

### state の中心を共有する

[章5.1b](../../spec/05-effects.md) の `state` では、書き込んだ値を格納し、後で読み出す。
上の例の中心を `'b` とすると、下側は `'a | 'd | 'b`、上側は `'b & 'c` になる。
端点を列で保持するため、下界に何も加えない `never` と上界に何も加えない `any` は空列で表せる。
これは、既存の区間ソルバーが代入する有限の値型に任意の union や intersection を追加する操作ではない。

- [Parameter.endpoints_exact](EffectState.lean) は、両端に中心を含めて下側から上側への全ての
  比較を課すことと、全ての書き込みを中心に格納でき、中心から全ての読み出しに応じられることの
  同値を示す。state_interval は一回ずつの書き込みと読み出しを `'a ≤ 'b ≤ 'c` に帰着する。
  same_endpoint は両端が同じ型ならその型に中心が決まることを示す。
- [Cell.interval_exact と arms_exact](EffectStorage.lean) は、親、引数位置、保護位置を合わせて、
  `put` と `get` の出現から区間を求める。二つの arm に同じ [Use.store](EffectContracts.lean)
  の中心を渡して検査しても、まとめた区間の条件と一致する。他の親の出現や保護位置が異なる出現は
  その区間に入らない。
- [Cell.prepare と StateProblem](EffectCellSolver.lean) は、閉じた式を handler の入力として
  減算前の行を求める。中心には、行、記録済みの arm、既存の制約と予約済みの番号に出てこない
  番号を使う。allocate_exact は既存の代入を変えずに任意の適合する型を中心に置けることを示す。
  principal と extend_exact は全解の保存と後から届いた制約の検査を扱う。
  `put int` だけの表に後から `get int`、`get any`、`get str` を加える例は
  [Fresh.Effect.StateTests](Audit.lean) にある。

### 再帰する handler から状態の共有を推論する

`Cell.prepare` は読み書きの組を入力に取る。[StateHandler](EffectStateHandler.lean) は
一つの再帰関数の本体からこの組を求める。検証対象は、状態を一つ引き回し、二つの operation を
それぞれ全て捕捉する handler である。以下は [章5.2](../../spec/05-effects.md) の
浅い handler で、再開する計算に同じ handler を明示的にかけ直す場合の擬似コードである。

```text
loop(old, action) = catch action
    op1(x), k  → loop(x, k(()))
    op2(),  k  → loop(old, k(old))
    result     → (result, old)
```

各 arm の再帰呼び出しについて、次の状態と継続への応答がどこから来たかを調べる。
引数式は現在の状態、payload、単位値、変数とそれらを束縛する let からなる。
上の例では `op1` が書き込み、`op2` が読み出しになる。宣言順と operation 番号は任意である。
同じ親の異なる二つの operation が、全ての状態、payload、単位値の符号に対してこのように
振る舞うことと、infer がその組を返すことの同値を infer_exact が示す。
状態を変えない書き込みや、payload をそのまま返す `echo` はこの形に当てはまらない。
認識できない handler に対する型付けの可否はここでは決めない。

- [StateHandler.run](EffectStateRun.lean) は各 arm の式を評価する。write と read は
  任意の継続について更新と読み出しを示す。pass は捕捉しない要求を外へ送り、外側からの
  各再開に中断時の状態を渡す。residual と outside により、処理した二つの操作は残余行に
  現れず、同じ位置に同じ組を扱う handler を重ねても外側の状態は変わらない。
- [StateHandler.prepare](EffectStateCheck.lean) は、二つの操作の可視な要求に型引数が一つずつ
  あることを検査し、初期値も下界に加える。初期値が `'i`、書き込みが `'a`、読み出しが
  `'c` なら、中心 `'b` に対する条件は `'i | 'a ≤ 'b ≤ 'c` になる。checked は
  閉じた Source の区間と実行後の残余行を扱う。任意の数値 payload に型を与えるには別に
  根拠が要る。preserves は、書き込みの値が申告した型に収まり、読み出しの継続が要求型の
  全ての値を受け付けるなど、Cell.Client の前提を満たす計算を扱う。応答で次の処理が変わっても、
  結果の条件が成立し、最終状態が中心の型に収まる。
- [StateAction](EffectStateAction.lean) はリテラルの書き込みと読み出しの任意の有限列を
  Source の式にする。リテラル番号から基底型を得る表を一つ固定し、各応答を対に記録する。
  [principal](EffectStateSafety.lean) は推論表が許す代入と、既存の制約、初期値、各操作の
  区間条件を全て満たす代入の一致を示す。checked は Cell.Client の証明を入力に取らず、
  コンパイルした式の各読み出しが直前の書き込み（なければ初期値）と一致し、その箇所の要求型に
  収まること、最終状態も中心の型に収まることを示す。

一つの中心を保つ検査では、途中で `str` を書き、次に `int` を書いてから `int` を要求しても、
途中の `str` が下界に残る。この列の実行結果は最後の `int` だが、共通の中心は存在しない。
`any` を要求すれば両方の書き込みを許せる。[HandlerTests](Audit.lean) に両方の例がある。
このモデルは再帰引数として状態を渡す。任意の関数本体の解析やヒープ上の参照の別名解析は扱わない。

### 式から状態の型契約を導く

[Source.inferState](EffectPayloadSafety.lean) は、名前と値の形を解決した閉じた式から、
状態の中心、代入の制約表、結果の型情報を求める。上で扱った再帰する handler、初期値、
単位値の番号、リテラルの基底型の表を与える。既存の型制約と予約済みの変数番号も渡せる。
呼び出し側で `Cell.Client` を証明しておく必要はない。

例えば、読み出した値によって次に書く値を選ぶ場合を考える。以下は検証用の擬似コードである。

```text
x = get[int] ()
put[int] (if x == 1 then 2 else 4)
get[int] ()
```

初期値が 1 なら結果と最終状態はともに 2、初期値が 3 ならともに 4 になる。
分岐の一方で文字列を渡すと、両方の枝から得た型 `int | str` を `int` としては書き込めない。
この検査は両方の枝に条件を課す。実行時には選んだ枝だけが動く。

- [型付け規則](EffectPayload.lean) の ground は、値の型の集合を使って要求を直接表す。
  `put[t]` は全ての候補が `t` 以下であることを要求し、単位値を返す。`get[t]` は単位値を
  受け取り、`t` 以下の任意の型の値を返し得る。検証用の番号のうち一つを単位値専用とし、
  型木の `.app "()" .any` で表す。token_unit はこの型に収まる番号が一つしかないことを示す。
  その他の番号には表で指定した基底型を使う。
- symbolic は同じ構文上で、開いた型の列と不等式を生成する。
  [Same と require_exact](EffectPayloadExact.lean) は任意の代入について両解釈を結び付ける。
  関数については、対応する全ての入力で、呼び出しに必要な条件が同値であり、結果の型も対応する。
  関数を返すだけなら本体の要求は潜在したままである。
- [Program](EffectPayloadPlan.lean) と [関数と handler](EffectPayloadLambda.lean) は、
  元の行推論にこの二つの解釈を付ける。[Source.analyze_core](EffectPayloadSource.lean) は
  付加した情報を除くと元の lower と一致することを示す。
  [Live と Certified](EffectPayloadValues.lean) は推論した型と実行時の値、関数、遅延した計算、
  継続を関係付ける。[Cell.Client.handle](EffectClient.lean) は浅い handler の arm に
  元の継続を渡す。同じ継続は複数回呼べる。
- [Job.Typing](EffectPayloadSolver.lean) は ground の条件、既存の制約、初期値、読み書きが
  一つの格納型を許すことを要求する。[Source.state_principal と state_rejection](EffectPayloadSafety.lean)
  は、この型付けと推論結果の同値、失敗と解の不在の同値を示す。代入と格納型を任意に指定でき、
  表の解では新たな中心の番号だけを変更できる。state_witness は成功した表が必ず解を持つことを示す。
- [Source.state_safe と state_result](EffectPayloadSafety.lean) は、表が許す全ての代入で
  コンパイル後の実行が `Cell.Client` を満たし、状態処理後も残余行、返り値の型、最終状態の型を
  保つことを示す。原子的な返り値の型は、推論された列のどれかの型以下になる。

完全性の範囲は上記の型付け規則である。分岐の判定は番号に対する全域なテストを入力とする。
この断片では一つの状態を外側の loop が扱い、式の内部で同じ位置の同じ読み書きを再捕捉する arm は
対象に含めない。それ以外の操作や位置の異なる要求には任意の応答を許し、結果型を `any` とする。
この扱いから、個々の外部操作の署名の正しさや任意の handler の型付けは導けない。
[PayloadTests](Audit.lean) に、型引数の誤り、高階関数、保護位置、後から加わる型制約、
一度目の再開で書いた値を二度目の再開で読む例がある。

### 要求と継続の対応を残す場合との比較

同じ型引数が payload と応答に現れる `echo` を例にする。個々の要求では、受け取った値と
その継続が要求する値は同じ型である。全要求の受け取りを union、応答を intersection に
まとめると、その対応を使って型を付けられる式の一部を拒否する。

[Comparison.safe、strict、independent](EffectCorrelation.lean) は、型の間の応答関係を使って
この差を示す。全体で安全なら要求ごとにも安全である。`int` と `str` が混ざると、受け取った値を
同じ要求の継続へ返す関係は、要求ごとに見れば安全だが一括検査では通らない。応答が入力に依存しない
場合は、要求ごとに検査しても全ての応答要求を満たす必要がある。次の断片は、operation だけに
現れる型変数についてこの対応を保つ。

### rank 2 の echo と状態を同じ式で扱う

[章5.1](../../spec/05-effects.md) の operation 固有の多相性を、`echo : α → α` で調べる。
同じ親に `put`、`get`、`echo` がある例で、格納型を `S`、handler の結果型を `R` とする。
`S` は同じ状態への書き込みと読み出しで共有する。`α` は呼び出しごとに選び、親の型引数列や
捕捉の key に加えない。例えば次の式では、同じ arm が二種類の値をそれぞれの継続に返す。

```text
(echo(2), echo("a"))          結果の型は (int, str)
put[int] (echo(4))            int ≤ S
echo(get[int] ())             S ≤ int
```

文字列を `echo` に渡しただけで `str ≤ S` は生じない。その応答を状態へ書き込めば下界が増える。
最初の式に使うリテラル番号と結果の組、行の親が一つであること、各要求の親の引数列は
[EchoTests](Audit.lean) で検査する。

検証用の handler は、外側の state の loop と、その内側で `echo` を扱う再帰関数からなる。
内側の関数は、継続を再開した計算をもう一度自分で包む。浅い handler の再開規則は変えない。

- [Pick](EffectEchoTerm.lean) は payload、基底型のリテラル、局所変数、let からなる。
  arm はこの式の値で一度再開するか、値を直接返す。[Arm.field](EffectEchoRank.lean) は
  arm を `∀α. α → (α → R) → R` のフィールドに翻訳する。外側の `R` を固定しても、各投影は
  任意の `α` を選べる。再利用できる handler として、検査時には全ての `R` について確かめる。
  fast_rank は値の出所を調べる判定と [RankTwo.generic](IntervalRankTwo.lean) の同値を示す。
  `k payload` は通る。`k 1` は全ての `α` に渡せず、payload の直接返却は全ての `R` に収まらない。
- [Arm.run_exact](EffectEchoTrace.lean) は、受理した本体を実行すると、各要求を送った継続に
  元の値を返すことを示す。[Echo.handle と trim](EffectEchoClient.lean) は、別の操作の arm に
  元の継続を渡せること、可視な `echo` を処理後の行から取り除けることを示す。
  [request](EffectPayload.lean) は捕捉できる要求に限り、その payload の型情報を応答に使う。
  保護された要求の応答は引き続き `any` である。
- [Source.inferEcho](EffectEchoSolver.lean) は、同じ閉じた Source の型制約と状態の区間を解く。
  echo_principal は任意の代入と格納型での型付けと推論の一致、echo_witness と echo_rejection は
  解の存在と拒否を扱う。[echo_instances、echo_safe、echo_result](EffectEchoSafety.lean) は
  各投影での型付け、コンパイル後の実行における残余行、返り値、最終状態の型を保証する。

完全性はこの再利用可能な arm と上記の型付け規則に限る。結果型を一つに固定した arm だけに
許される処理や、arm 本体からの effect 送出、role の証拠を使う多相操作は含まない。
内側で同じ位置の同じ操作を再捕捉する式も対象外である。別の操作を処理する arm から
継続を複数回再開する例は検査に含めている。

### 関数を渡す多相操作と apply::twice

[章5.1](../../spec/05-effects.md) の `apply::twice f` では、呼び出しごとに一つの型 `α` を
選び、`f : α → α` を渡す。ここでは検証例として、handler が関数を継続へ返す場合を扱う。
次の応答型と本体は、この例のために置いたものである。

```text
F α = α → α
arm : ∀α. F α → (F α → R) → R
arm f k = k (λx. f (f x))
```

例えば、同じ arm に整数用の関数と文字列用の関数を順に渡せる。各関数はその要求で選んだ
型にだけ対応すればよい。arm 側では、結果型 `R` を固定したまま任意の `α` に対応する必要がある。

- [Arm.count_exact、project](EffectTwiceRank.lean) は、`f` を有限回合成して再開する arm、
  定数関数で再開する arm、`f` を直接返す arm を検査する。この構文での判定は、全ての
  `R` に再利用できる rank 2 フィールドの検査と一致する。反復は 0 回を含めて通る。
  基底型の定数は全ての `α` に渡せず、`f` の直接返却は全ての `R` に収まらない。
- [Events](EffectTwiceTrace.lean) は関数を要求に載せ、応答の関数を継続に渡す。
  [twice_run](EffectTwiceSource.lean) では `f` を作る式を一度評価し、その値を共有する。
  応答を `x` に適用すると `(f x).bind f` が走る。一度目が effect で中断した場合、
  二度目はその継続の中にある。再開しなければ実行されず、複数回再開すればそのたびに実行される。
  [Events.twice_exact](EffectTwiceCheck.lean) は、全ての `f` と `x` でこの実行と一致する
  反復回数が 2 に限られることを示す。`f x = x + 1` と入力 0 を選べば、結果の値が反復回数になる。
- [Source.endo](EffectSource.lean) は実行時に消える内部注釈である。
  [restrict_ground、restrict_sound](EffectEndo.lean) は、応答が未使用でも `α` 全体を
  入力として関数を検査し、出力が `α` に収まることを要求する。
  [response_exact](EffectTwiceCheck.lean) により、合成のために挿入した式を具体的な型で
  検査した条件と結果は、元の関数を一度この規則で検査したものと等しい。

[Batch](EffectTwiceBatch.lean) は同じ位置で同じ operation に届く有限列を表す。
先に受け取った関数を次の要求へ渡せる。各要求には、元の式、既存の制約、予約済みの番号と
重ならない変数を一つ割り当てる。この変数は呼び出し側が選ぶ型を表し、後続の使用箇所から
制約できる。arm の抽象型は rank 2 の検査内で束縛され、この変数列に含まれない。

[Batch.principal](EffectTwiceSolver.lean) は任意の代入と格納型について、推論結果が表す解と
rank 2 検査および変換後の式の型付けが一致することを示す。hide は呼び出し側に新設した変数を
存在量化した場合の一致、rejection は失敗と型付け不能の同値を示す。
[Steps.correct、unchanged](EffectTwiceSteps.lean) は再開ごとに handler を置き直した実行が
変換後の式の実行と一致すること、異なる印の handler は要求列を変えないことを示す。
[Batch.safe、result](EffectTwiceSafety.lean) は、外側の state、または echo と state を
通した後の残余行、返り値、最終状態を扱う。[TwiceTests](Audit.lean) には、関数の作成時に
状態を 1 にし、適用のたびに 2、3 と更新しながら文字列を echo で返す例がある。

呼び出し側の関数は原子値から原子値への関数で、内部で通常の effect を送出できる。
関数を運ぶ要求は通常の要求と別の構成子で表す。この節の Batch は捕捉先が決まった列に限る。
以下では捕捉先の推論と arm 本体の検査をそれぞれ拡張する。

### 捕捉先が後から決まる高階操作

一つの浅い handler の内側で同じ操作を二度呼ぶ場合を考える。[章5.3](../../spec/05-effects.md)
の規則により、一度目を処理した arm がそのまま継続を呼ぶと、二度目は外側に届く。
内側は受け取った関数をそのまま返し、外側は二回合成して返すとする。呼び出し側は返された
関数をそれぞれ一度適用する。[RouteTests](Audit.lean) の `short`、`targets`、`values` では、
整数と文字列を表すトークンを使う。一つ目の関数は 1 → 2 → 3、二つ目は 5 → 6 → 7 と進む。

| 判明している handler | 一度目 | 二度目 | 実行結果 |
| --- | --- | --- | --- |
| 浅い内側のみ | 内側 | 未捕捉 | 二度目の要求と継続を外へ渡す |
| さらに外側を追加 | 内側 | 外側 | `(2, 7)` |
| 内側で二回合成し、継続も明示的に巻き直す | 内側 | 内側 | `(3, 7)` |

[Route.pick](EffectRoute.lean) の入力は要求の印と内側から並べた handler の列である。
印は親、operation、衛生性のための位置を持つ。型引数は選択に使わない。
pick_exact と unique は、最初に印が合う arm と再開後の列が一意に決まることを示す。
途中で通り過ぎた handler は残す。保護された要求は同じ key の内側の handler を通り過ぎる。
[Route.capture](EffectRouteRun.lean) は、実際に handler を重ねた実行を、選んだ arm と
その継続に分ける。arm 自身は外側の下で動く。継続を破棄する場合も繰り返す場合も扱う。

[Flow.route](EffectRouteFlow.lean) は、要求、handler の設置、分岐、通常の式からなる有限木を
走査する。分岐の各枝に分岐前の列を渡す。結果の Diagram は、選んだ arm と未捕捉の要求を
分岐ごとに記録する。内側を `s`、後で判明した外側を `t` とすると、incremental は次の等式を示す。

```text
x.route (s ++ t) = (x.route s).fill t
```

fill は未捕捉の要求だけを再検索する。retained により決定済みの捕捉先の順序は保たれる。
この等式は捕捉先の計算を扱い、型制約の再求解にかかる時間には言及しない。

[Flow.infer](EffectRouteSolver.lean) は前節の反復 arm について、次の三つを区別する。

- `pending` には未捕捉の高階要求を含む Diagram が付く。型検査は保留となる。
  [pending_safe](EffectRouteResidual.lean) は、通常の部分式の変換に成功すれば、実行で外に出る
  高階要求がすべて残余に含まれることを示す。外部の応答は任意の関数でよい。
  両枝を合わせるため、残余には実行されない枝の要求も含まれ得る。
- `rejected` は、高階要求に未捕捉のものがなく、型付けも存在しない場合に限る。
  [link_exact、ready](EffectRouteSource.lean) は、各要求で捕捉先を選ぶ導出と変換の一致、
  および全ての高階要求が捕捉されたことと変換成功の同値を示す。
- `solved` には、別の枝にあるものも含め、各要求に別の型変数を割り当てて共有状態とともに解いた表が付く。
  principal は任意の代入と格納型で、表の表す解と変換後の型付けの一致を示す。
  [build](EffectRoutePlan.lean) は捕捉先を受け取らず、通常の部分式を個別に変換する。
  [Compiles.correct](EffectRouteEval.lean) は、この実行器と捕捉先を反映した式の実行の一致を示す。
  [safe、result、hide](EffectRouteSafety.lean) は、外側の state、または echo と state を通した
  結果の安全性と、新設した型変数を隠したときの型付けを扱う。

### handler 本体からの抽象型の流出検査

[章5.1](../../spec/05-effects.md) の operation 固有の型は payload と継続の引数に使える。
外側の環境と handler の結果に現れる型は、その選択から独立している必要がある。
例えば `f : α → α` を局所変数に束縛してから `k f` に使えるが、外側の変数の型に
`Box ((α → α) → any)` が残れば、arm がその変数を一度も読まなくても検査は失敗する。

[closed_exact、after_subst](EffectArmScope.lean) は、有限の名目型と関数型の木について、
外側の変数の値を固定して残りを任意に変えても型が変わらないことと、外側の変数だけが
型に現れることの同値を示す。置換後の検査は、元の型に現れる各変数の置換像を検査することと等しい。
型の独立性を調べる検査であり、実行時の値の同一性は要求しない。

- [Arm.check](EffectArmBody.lean) は任意の LetPoly.Expr を、継続、payload、捕捉した環境の順に
  束縛した文脈で検査する。継続の戻り型と handler の結果型は個別に指定できる。
  checkAt は外側の代入を一つ固定し、check は全ての外側の代入を扱う。
  [selected](EffectRouteArm.lean) により、検査済みの列から選んだ arm は任意の局所型で使える。
- [Signature.inspect](EffectArmEffect.lean) は任意の Source 本体を、与えられた型の形と
  [各入出力の型](EffectArmPort.lean) に照らして検査する。具体的な全代入での検査と、
  記号的に生成した制約の全称検査が一致する。結果、継続の戻り型、捕捉した環境に加え、
  [外へ残る行と返り値に潜む行](EffectArmRows.lean) の型引数も調べる。返した関数については、
  指定した抽象引数で適用したときの行が対象である。client は入力環境が契約を満たす場合の
  本体の実行を扱う。
- [checkBodies、captured_body、extend_bodies](EffectRouteChecked.lean) は、選ばれなかった
  arm も検査し、捕捉先を後で補っても選ばれた本体に検査結果が成り立つことを示す。

捕捉先の推論には解決済みの key と発生位置を渡す。高階操作の arm は印が合えば payload 全体に
対応する。Flow.infer が捕捉先の推論から state や echo まで一貫して扱う本体は反復 arm に限る。

### 浅い handler の本体と実際の継続

[章5.2、5.3](../../spec/05-effects.md) に従い、捕捉した時点の継続をそのまま arm に渡す。
例えば `k f` を二度呼ぶと、二度目も operation の直後から計算を始める。
外側の handler は arm 全体を囲む。各 `k f` の呼び出しに外側の handler を複製すると、
一度目の再開で外れたはずの handler が二度目の再開で復活してしまう。

#### 一つの捕捉を Source で検査する

[Call](EffectShallowCall.lean) は payload を作る式、応答を受け取る残りの計算、arm 本体の
三つからなる。correct と machine は任意の環境、境界の配置、値の形について、二つの
関数適用への展開と、本体に payload と継続を渡す実行の一致を示す。展開用の関数は
新たな保護を行わない。元の式に書かれた保護は残る。

型検査の例では前節の `F α = α → α` を使う。入力は閉じた一つの呼び出しと、
継続の戻り型 `R`、arm の結果型 `A`、外側で使える型変数の一覧である。
本体は `k : F α → R` と `f : F α` を束縛した任意の Source 式で、`R` と `A` は
ともに atom の形を持つ。ここで `R` と `A` を別にできるのは、この要求を既に捕捉したためである。
通常終了を含む catch 全体では value arm の結果にも検査が必要になる。

[ShallowTests](Audit.lean) では初期状態を 1 とし、`k g` は状態を 1 から 2、2 から 3 と
進めてから `g 1` を返す。payload の `f` は 1 に対して 2、2 に対して 3 を返す。
同じ `k` を二度呼び出すとき、二度目は一度目の書き込みを観測する。

| arm の計算 | 返った値 | 最後の状態 |
|---|---:|---:|
| 定数を返して再開しない | 5 | 1 |
| `k f` | 2 | 2 |
| `k` を補助関数に渡し、そこで `f` を引数に呼ぶ | 2 | 2 |
| `k (λx. f (f x))` | 3 | 2 |
| `k f` を二度呼び、後の値を返す | 2 | 3 |
| `k f` の後で `echo 4` を外に送る | 4 | 2 |

- [Invocation.infer](EffectShallowCheck.lean) は、まず抽象入力を使って本体を全称検査する。
  この段階では `k` と `f` の潜在行は空とする。次に、新しい型変数を一つ確保し、
  [payload と各応答](EffectShallowPort.lean) に同じ `F α` を要求する。
  この段階では実際の関数と継続を使い、呼び出した場所でその効果を追う。
  今回の `α` が int なら動く `k (λ_. 1)` も、最初の全称検査で失敗する。
- principal と rejected が扱う型付けは、署名に対する本体の検査と、展開した呼び出しの
  外側での型付けの連言である。[hide](EffectShallowRuntime.lean) は新設した局所型と
  状態の中心を隠した表の意味を与える。外側の変数への代入は変えない。
- [actual](EffectShallowResult.lean) は応答や結果に加えた検査を実行時に消去できることを示す。
  [result](EffectShallowSafety.lean) と [Invocation.safe](EffectShallowRuntime.lean) により、
  検査に通れば、任意の許された代入で、外側の state または echo と state を通した後に
  残る要求は推論した行に入り、返った値は `A`、最後の状態は状態の中心に収まる。

ここでは payload を作る式、本体、再開先が発生させる要求は通常の Trace で表せる。
[Binary.caught](EffectShallowEvent.lean) はその条件で高階要求の実行器と接続する。
継続を Trace に戻す際に高階要求を見つけた場合の処理を任意に選んでも同じ実行になる。
埋め込んだ継続にはその分岐が現れないためである。

#### 再開先がさらに高階要求を出す場合

[Checks.safe](EffectShallowStack.lean) はスタックの各段に意味論上の条件を置く。
要求ごとに一つの値の集合 `T` を選び、payload と応答の関数が同じ `T` を保つことを要求する。
arm はどの `T` にも対応する。浅い捕捉では継続に元の行を与え、明示的に巻き直す場合に
処理後の行を与える。各段が条件を満たせば、スタック全体が指定した結果の性質と行を保つ。

[具体的な arm](EffectShallowArms.lean) では次の性質を示した。

- 再開せずに値を返すときは、捕捉した印を行から除ける。正の有限回だけ再開し、
  各回で `f` の合成回数を変える arm は、浅い捕捉では元の行を上界にできる。
- rethrow は同じ印を再送すると、元の関数と継続がそのまま外側へ渡ることを示す。
  別の印への転送と、通常の要求を出してから続ける arm も扱う。
- second_escapes は、二度の再開がそれぞれ同じ印の要求を出すと、外側の浅い handler が
  一度目を処理し、二度目がその外に残ることを示す。all_handled は、高階要求がその印に
  限られ、外側で明示的に巻き直す場合に、通常の Trace だけが残ることを示す。

再開先に高階要求が残る場合の条件は、任意の Source 本体から自動で導出していない。

### arm 本体から継続の戻り型と残余行を推論する

前節の一つの捕捉について、`R` と `A` の指定を省く。操作の形は引き続き
`f : F α`、`k : F α → R`、`F α = α → α` とし、`R` と `A` は atom の形の型を取る。
[章5.1、5.3](../../spec/05-effects.md) に従い、要求ごとに選ぶ `α` を変えても、
同じ `R` と `A` で arm を使えることを要求する。推論結果は可能な割り当てを残した制約表である。

| arm | 本体から分かること | `k` の行の扱い |
|---|---|---|
| 文字列を返して終了 | `str ≤ A`。本体は `R` を制約しない | 使わない |
| `k f` | `R ≤ A` | 応答に `f` を渡した行を含める |
| `k f` の結果を `put[int]` に渡す | `R ≤ int`、`() ≤ A` | 再開の行に書き込みを加える |
| `k f` を二度呼び、後の値を返す | `R ≤ A` | 両方の呼び出しの要求を同じ親にまとめる |
| `k (λ_. 1)` | `int ≤ α` が任意の `α` では成り立たず失敗する | |

例えば `k f` だけなら `R = A = str` は候補に入る。実際の再開先が int を返すと
`int ≤ R` が加わるので、この候補は消える。[SynthesisTests](Audit.lean) では、
表を求めた後で `R` と `A` の上下限を指定し、残る候補を確かめる。

#### 局所型の全称量化

[Parametric.two](EffectParametric.lean) は、有限の名目型の木と Center.Le の規則について、
他の変数を固定したとき、次の二条件が同値であることを示す。

1. `L[α] ≤ U[α]` が任意の型 `α` で成立する。
2. 同じ代入の下で `L[int] ≤ U[int]` と `L[str] ≤ U[str]` がともに成立する。

木の同じ位置に両側とも `α` が来ると、任意の型で反射律を使える。片側だけが `α` なら、
異なる二つの基底型に共通する上界はこの順序では any に限られ、共通する下界は存在しない。
関数の引数で比較の向きを反転し、不変の引数で両方向を使う帰納法により、入れ子にも適用できる。
この結果は Center.Le に固有であり、union や intersection を木の内部に追加した場合には
再検討が必要になる。

[eliminate_exact、solve_exact](EffectEliminate.lean) は区間や等式も比較に展開する。
二組の制約の `R` と `A` は同じ変数である。例えば `α = R` は、各回で別々の `R` を
選べば成功するが、共通の `R` は存在しない。[Signature.generate_exact](EffectArmConstraints.lean)
はこの変換と流出検査を組み合わせ、選んだ外側の代入で全ての局所型に対応するという
条件との一致を示す。既存の Signature.Valid はさらに外側の全代入にこの条件を要求する。

#### 本体単体と呼び出し全体

- [Draft](EffectShallowDraft.lean) は本体と外側の型変数、予約番号を受け取り、
  `R`、`A`、`α` の番号を確保する。[Draft.infer](EffectShallowScheme.lean) は
  state や echo の設定の下で、具体的な payload や継続を使わずに表と行を計算する関数を返す。
  principal は表に入る代入と本体の型付けの一致、alternatives は後から条件を足したときの
  解の存在の同値を示す。ArmScheme.bounds は与えた潜在行に従う全ての関数と継続に対し、
  実際に外に出る要求が計算した行に入ることを示す。
- [Query](EffectShallowQuery.lean) は呼び出し元の型変数も避けて番号を割り当てる。
  同じ番号を予約した Draft と本体の制約が一致する。[compose、early_rejection](EffectShallowCompose.lean)
  は、本体の表と呼び出し元の条件が同じ代入で成立することと一度に解いた場合の型付けの一致、
  および本体の時点で失敗を確定できる場合を扱う。
- [Invocation.solve](EffectShallowSolve.lean) は本体で全称量化した条件と、呼び出し元が
  一つの局所型を選ぶ条件を[共通の表で解く](EffectOuterConstraints.lean)。
  [Query.infer_principal、rejected](EffectShallowReport.lean) は任意の外側の代入と
  `R`、`A`、状態の型について表と型付けの同値、および失敗と解がないことの同値を示す。
- [Binary.rows_eq](EffectShallowRows.lean) は payload の生成時に出る行と、本体が実際の
  `f` と `k` の潜在行を使って作る行を合わせたものが、展開後の行と一致することを示す。
  Report.remaining は外側が処理する印をそこから引く。分岐は両枝を含み、行に記録される
  要求の個数は実行時の呼び出し回数を表さない。
- [Query.safe、uniform、extend](EffectShallowSound.lean) は、表の各解について浅い捕捉の実行と
  返り値・状態・残余行の安全性、本体の全称条件、後からの制約追加を扱う。

対象は捕捉先が決まった一つの要求で、再開先の要求を通常の Trace で表せる範囲である。
この検証は operation 自体の署名の発見、関数を運ぶ要求と value arm の統合、
高階要求が繰り返し現れるスタックの各段の条件の自動生成には及ばない。

### case と catch の arm を一緒に推論する

次の四つの arm を例にする。検証では `ask::choose` の入力を bool、応答を int とし、
`action` は通常終了すると `:flag bool` を返し、行には `ask::choose` があるとする。

```yulang
catch action:
    ask::choose true, k -> {k 1}
    ask::choose false, k -> {k 0}
    :flag true -> 1
    :flag false -> 0
```

[Flag.inferred、union、retained](EffectCaseFlag.lean) が示す結果は
`int | :flag bool` で、行に `ask::choose` が残る。二つの区別が効く。

- [章3b.4](../../spec/03b-patterns.md) の網羅性検査では、guard のない二本で
  `:flag` の bool 全体を覆える。通常終了時にはその値を照合し、1 または 0 を返す。
  [章5.3](../../spec/05-effects.md) の浅い継続を呼ぶと、その戻り値は元の
  `action` の結果である。再開した計算が返す `:flag` に同じ value arm は適用されない。
- [章5.2](../../spec/05-effects.md) と [章10.33.2](../../spec/10-inference-core.md) の
  operation の引き算では、guard なしで payload 全体を受け取る arm が必要になる。
  二本のリテラルでは元の行から何も引かれない。両方の本体を定数に変えても同じである。
  一方、全体を一つの変数で受け取っても、本体が `k` を呼べば継続の行が結果に加わる。

[BranchTests](Audit.lean) の実行例では、再開後の計算が整数の応答を 0 と比較し、
その真偽値に `:flag` を付けて返す。応答後の計算をこの例に固定した場合の結果は次のとおり。

| `action` の最初の動作 | 選ばれる処理 | `catch` の結果 |
|---|---|---|
| `:flag true` を返す | 一つ目の value arm | `1` |
| `:flag false` を返す | 二つ目の value arm | `0` |
| `ask::choose true` を要求する | `k 1` | `:flag false` |
| `ask::choose false` を要求する | `k 0` | `:flag true` |

#### 共通の照合と網羅性

[Branch.Term](EffectCaseSyntax.lean) は解決済みの有限な式である。対象式、guard、本体の中に
さらに case や catch があってよい。値の束縛と継続は別々の添字で参照する。
[Code](EffectArmCode.lean) の各構成子は型付け判断、実行、推論とその対応の証明を持つ。
入力する式には証明や結果型を付けない。[変数、束縛、送信と再開](EffectArmExpr.lean)、
[タグの付与とゼロ判定](EffectCaseData.lean) を組み合わせられる。

- [Pat.pick_point、binding](EffectArmPattern.lean) は、実値を照合して得る束縛と、
  型から計算した束縛の関係を示す。[Scope.whole_tag](EffectArmCoverage.lean) は、
  一部の payload しか覆っていない間、残余の型にその tag の元の payload 全体を残す。
  入力の `:flag true` だけを処理した後も、残りをまとめて受ける変数の型には
  `:flag bool` が入る。両方を処理したらこの tag は残らない。
- [Arm](EffectArmSelect.lean) は pattern が合って初めて、その束縛で guard を実行する。
  [Cases.first](EffectCaseOrder.lean) は or pattern の左枝で照合できたらその束縛で確定し、
  guard が偽なら次の arm へ移ることを示す。guard が要求で中断する場合も含む。
- [Cases.coverage](EffectCaseArms.lean) は未処理部分が空になることと、入力型の全ての値に
  guard なしで合う arm があることの同値を示す。[case と通常終了](EffectCaseReturn.lean)
  はこの表を共有する。case は非網羅なら失敗する。catch の value arm を省略すると
  元の値を返す。明示した value arm については網羅する場合を検証対象とする。

#### 浅い捕捉と推論の保証

[operation の表](EffectCatchArms.lean) は全ての key について許可を検査する。
[実行器](EffectCatchRun.lean) は一つの表のまま印と payload を照合する。合えば元の継続を渡す。
合わなければ要求を外へ渡し、応答後も handler と通常終了の処理を残す。
[single_run、single_residual](EffectCaseBridge.lean) は guard なしの一本の場合に
Trace.handle と以前の行の引き算がそのまま得られることを示す。

[Handler.effects](EffectCatchInfer.lean) は action の残余、value arm の行、operation arm の行の
和を与える。[case_all、Handler.all](EffectCaseStatic.lean) は、各 guard と本体に型が付き、
その効果が全体の行に含まれることを示す。[章3.7](../../spec/03-expressions.md) の
到達しない case arm も対象になる。静的な行は実際に生じる要求の上界である。

- Term.exact と rejects は任意の型環境で推論成功と型付けの同値、失敗と型付け不能の同値を示す。
  [Term.principal](EffectCasePrincipal.lean) は、重複を取り除いた結果を指定された値の集合と行に
  含められることと、その上界を許す型付けの存在が同値であることを示す。
- Term.safety は型に適合する実行環境で、外へ出る全要求が行に入り、どの応答の後でも
  返った値が推論した型に入ることを示す。Term.returns は閉式で行が空なら型どおりの値を返し、
  照合失敗や未束縛の参照を表す none にならないことを示す。

この断片は閉じた値の集合、自然数で表す整数、bool、入れ子の tag を扱う。value pattern は一つの
値を束縛し、operation の payload pattern は bool のリテラルか全体の束縛に限る。再開の引数は
整数定数である。通常の要求は既存の Trace と印を共有する。許可と境界は解決済みとして受け取る。
次節ではこの断片の入力を開いた行に広げる。全 pattern 文法、前節の高階要求との統合、
ソースからの翻訳は別に残る。

#### 浅い handler の命令と継続

[Machine.compile](EffectMachineCompile.lean) はこの `Term` の閉式を検査して、重複を除いた要約と
[命令](EffectMachine.lean) を返す。位置を計算する関数は各 arm の印に置き換える。
実行中に許可表や型を読む必要はない。命令と実行環境に Lean の継続関数は残らない。
`compile_exact` は指定した上界を満たす命令生成の成否と元の `Term.Admits` を結ぶ。

[Executes](EffectMachineTrace.lean) は有限回の遷移で同じ値か外向きの要求に達し、
全ての応答について続きを実行できるという関係である。[環境の対応](EffectMachineEnv.lean) は
各継続を保存したフレーム列に対応させ、複数回の利用を許す。
[照合](EffectMachineArms.lean) は印の違う操作の guard を評価しない。捕捉した arm には
自分の内側だけを渡し、転送では自分も継続に残す。guard が別の操作で中断してから
偽を返した場合も元の環境と要求で次の arm を調べる。

`simulation` は任意の閉式について元の評価との対応を示す。`compile_safe` は受理した式について
推論した行と値の範囲を保証し、`pure_result` は行が空なら十分な実行ステップで型どおりの値を
得られることを示す。任意の固定ステップ数で実行が終わるとは限らない。

[resumeVar](EffectCaseData.lean) は継続の番号と局所変数の番号を受け取る。
引数の評価結果を一度束縛してから再開すると、外部操作から返った値もそのまま継続へ渡せる。
[未確定の型](EffectOpenBuild.lean) には整数という上界を課す。継続の出力行は
元の計算の行を保つ。整数はこの実行器で扱う自然数の範囲に限る。

#### 不変の配列を共有する継続

[Seg.Deck](EffectStackDeck.lean) は新たに積むフレームの配列と、保存済みの配列の
[区間](EffectStackWindow.lean) を持つ。外側へ転送するときは区間を継続に加える。
再開時は呼び出し側の作業中の配列を保存し、継続の区間をその上に復元する。
新しい計算は空の配列から始まり、保存した配列を書き換えない。
`coalesce` は同じ配列の隣接区間の結合を正当化する。
[resume_cost](EffectStackCost.lean) の計数単位は復元する区間の記述子一つである。
対応する配列の長さによらず、保存した区間数と等しい回数で挿入する。
この計数には捕捉時の探索、メモリ管理や実行時間は含めない。

[状態の射影](EffectStackState.lean) は guard や handler の環境に保存した過去の継続も含めて
配列を論理的なフレーム列に対応させる。[tick_exact](EffectStackExact.lean) は
[配列版](EffectStackStep.lean) の各遷移が射影後の一遷移と一致することを示す。
[run_exact](EffectStackRun.lean) は任意のステップ上限での一致、`Models.finite` は
外部に渡る値または要求に有限回で到達し、全ての応答で同じ対応が成り立つことを示す。

[cut_plain と cut_handler](EffectStackJump.lean) は、要求が一つの区間を丸ごと飛び越えても、
区間の長さだけステップを引けば結果が一致することを示す。途中で予算が尽きる場合も含む。
前提は、区間内に handler がないか、先頭に一つだけあること。
[Rust の配列](../../crates/yu-core/src/effect/stack.rs) は handler を積む前に配列を切り替え、
[実行ループ](../../crates/yu-core/src/effect/vm.rs) はこの配置を使って先頭だけを調べる。
Rust の全到達状態がこの前提を満たすことは形式検証していない。

#### handler から再帰関数を呼び、探索を一解ずつ進める

[NativeArm](NativeArm.lean) は操作の真偽値を直接、または二つの整数の一方に変換して
純粋な関数に渡す。関数の答えを真偽値またはゼロ判定で調べ、二つの自然数の一方で継続を再開する。
[NativeCombined](NativeCombined.lean) の `complete` は、この形の全ての規則に対する許可、
本体の型と行、全入口で同じ捕捉変数の解を用いた関数群の型付けをコンパイル成功と対応させる。
[NativeReplay](NativeReplay.lean) は一致しない操作の転送では handler を保ち、一致した操作で
継続を呼ぶときには外す。再開後に同じ操作があり得るので、元の行を上界に残す。

[探索の例と証明の範囲](Logic.md) では `msplit` を使い、外部の要求の前後で
左の解と右の継続を失わないこと、解を交互に取り出すときの順番を調べる。

#### 関数を返す handler と呼び出しの統合

[§3.3](../../spec/03-expressions.md) と [§5.2–5.5](../../spec/05-effects.md) のうち、
引数を値まで評価する通常の呼び出しに限定する。操作は真偽値を送り自然数を受け取る。
関数の生成式は、一つの計算と、操作に対する複数の arm と、通常終了の arm を持つ。
各 arm は単引数関数を返す。例えば `k` を捉えた `\i -> k i` は
`resumeVar 0 0` に、通常の値を捉えた `\i -> x` は `var 1` になる。
全ての本体と引数には case、guard、入れ子の handler を含む [Term](EffectCaseSyntax.lean) を使える。
関数を作る外側の操作 arm は印と任意の真偽値リテラルで選び、guard を持たない。

[Source.infer](EscapeInference.lean) は引数の型だけを未確定のまま残す。
入力の行から全域の arm が処理した印を引いたものが、関数を作る時点の行になる。
一方、各 arm の本体は元の入力の値と行を継続の型として参照する。
`infer_exact` はどの引数領域を与えても、具体化の成功と全 arm の型判断が一致することを示す。
[安全性](EscapeSafety.lean) は、返された関数を許容する任意の値で呼べることを含む。
[閉包変換](EscapeMachine.lean) は捕捉した値と保存した配列区間を保持し、
[compiled](EscapeReplay.lean) は全ての再開と各回の適用での評価の対応を示す。

[Expr.compile](EscapeCall.lean) は `f(g(x))` のような式で引数の型を内側から求め、
関数を作る行、引数の行、関数を呼ぶ行を合流する。`principal` は任意の要求に対する
型付けとコンパイル成功・要求の充足との同値である。
[実行時](EscapeDrive.lean) は外側の関数から順に作って保存し、引数を評価してから逆順に適用する。
[correct と pure](EscapeCompile.lean) は同じ式からの命令生成・安全性・実行を結ぶ。
[Runs.finite と Runs.observe_exact](EscapePaths.lean) は各観測に十分な有限予算があり、
観測に成功した全予算で結果と各応答後の計算が対応することを示す。

[emitted と initial_cost](EscapeBound.lean) では、適用の深さを h とすると
生成する段数は 2h + 1 であり、各 VM 呼び出しの予算を d としたとき最初の観測までに
配る予算は最大 (2h + 1)d となる。外部要求から先は保存した段階から再開する。
印の比較や型推論の費用、外部応答の数、全ての分岐を列挙する総時間はこの上限に含まれない。
[Rust の照合](../../crates/yu-core/examples/check_calls.rs) には [RunCalls](../RunCalls.lean) から
拒否例も渡す。印と内側の許可は解決済みであり、任意の高階関数や一般化の検証は含まない。

#### 名前付き enum の構築と case

[章4.1・4.5](../../spec/04-types.md) の `enum opt 'a = nil | just 'a` と
`result 'ok 'err` を含む、引数なし、または型引数一つを位置で受ける constructor を扱う。
[宣言](NominalLayout.lean) は宣言番号、型引数の個数、各 constructor が使う型引数の番号を持つ。
`case just 42: nil -> 0, just x -> x` の網羅性は宣言全体で判定する。
同じ constructor が複数の腕にあれば先頭の腕を実行する。全ての腕を型検査する。

[利用側](NominalDemand.lean) で `just f -> f 42` などの引数を型引数の番号ごとに集め、
[構築側](NominalInput.lean) で分岐を合流する。`nil` は型引数に制約を加えない。
値は [Term](EffectCaseSyntax.lean)、関数は [handler が返す閉包](EscapeInference.lean) を使う。
[exact と principal](NominalCase.lean) はこの判断と推論の一致、要求する値と行への包含を扱う。
[構築時](NominalValue.lean) と [分岐時](NominalSafety.lean) の安全性は外部操作への全応答を含む。
同じ型引数に値と関数が混ざると、無視する腕以外での利用はこの核の対象外となる。

[命令生成](NominalMachine.lean) は各 constructor に先頭の該当 arm の行き先を付ける。
payload を無視する場合も構築側の計算は残す。[execute](NominalCompile.lean) は型付けを
仮定せず、直接評価とこの命令列が外部操作への全ての応答について対応することを示す。
[initial_cost と decreases](NominalBound.lean) により、条件分岐の最大深さが h のとき、
最初の観測までに VM を起動する回数は h + 3 以下となる。最後の最大 3 回は閉包の生成、
引数の評価、本体の実行に使う。VM 内のステップ数や推論時間の上限は含まない。
`Runs.finite` と `Runs.observe_exact` は、各観測に十分な有限予算が存在し、
観測に成功したどの予算でも結果とその後の再開が対応することを示す。

Lean への入力は名前解決済みで、一つの宣言、一つの case と任意の深さの条件分岐からなる。
外側のパターンは guard なしの constructor に限る。再帰的な型引数、record payload、
複数の位置引数、部分適用、一般の関数を含む言語全体の判定結果は主張しない。

[Rust の実装](../../crates/yu-core/src/effect/nominal.rs) は宣言ごとに最初の腕の番号を
配列に保存し、分岐を前向きのジャンプに変換する。判定と再開に宣言表の再探索は要らない。
[照合用の入力](../RunNominal.lean) は拒否例も含み、[check_calls](../../crates/yu-core/examples/check_calls.rs)
で受理、値の型、行、操作と各応答後の値を比較する。標本による照合であり Rust の形式検証は含まない。

### 開いた variant 行と case・catch の型区間

[章4.5](../../spec/04-types.md) の tag の一意性と [章3b.4](../../spec/03b-patterns.md) の
網羅性を別々に扱う。たとえば二つの入力が `:id 'a` と `:id 'b` なら、
型変数が未解決でも欄は一つで、型は `:id ('a | 'b)` になる。

| 式の形 | 入力の tag に対する条件 | `id` の二つの payload に対する条件 |
|---|---|---|
| `case x: :id y -> y` | `id` のみ | 追加条件なし。結果は `'a | 'b` |
| `case x: :id y -> isZero y` | `id` のみ | `'a ≤ int` と `'b ≤ int` |
| `case x: :id y -> 0, rest -> rest` | 任意 | 追加条件なし。`rest` には `id` 以外が残る |

`isZero` はこの断片の整数検査を表す。最初の二行では、入力に課す上限により
`:other` を含む行は代入できない。三行目では `:other` が `rest` に渡る。
いずれも `'a` と `'b` を等置しない。[one_input、accepts_every_rest、returned_rest](EffectOpenRest.lean)
が入力条件と残りの集合を示す。[one_accepts、one_integer](EffectOpenId.lean) は追加の利用条件が
ないとき、元の任意の型制約と上表の条件を合わせたものが、推論表の許す解にちょうど一致することを示す。

#### 行の代入と合流

[Branch.Open.plan](EffectOpenSyntax.lean) は解決済みの式と、値や継続の型に変数を含む環境から
[結果と検査条件](EffectOpenPlan.lean) を生成する。結果には値の型と effect 行の両方がある。
[基本式](EffectOpenBuild.lean)、[二種類の arm](EffectOpenArms.lean)、
[浅い捕捉](EffectOpenCatch.lean) で、行の代入後の成否と出力が前節の推論と一致する。
入力が計算の要約だけの場合は `catchPlan` を使える。

- [fields、partition、together_exact](EffectOpenFields.lean) は、明示された tag ごとに欄を
  一つ作り、まだ開いた部分からも同じ tag の payload を集める。各欄と残余で元の値の集合を
  分割できる。[Ty.read_reduce](EffectOpenReduce.lean) は束縛の取り出しや処理済み tag の除去を
  型変数のまま進めても、代入後の値の列が変わらないことを示す。
- [Plan.sub、instantiate、instantiate_catch](EffectOpenSubst.lean) は生成済みの結果と条件に、
  別の開いた行を同時代入する。式の再走査は不要である。`:id 'a | 'r` の `'r` に `:id 'b` を
  入れる場合も、later_payload と later_integer が最初の二行の結果を与える。
- [Limit.infer](EffectOpenLimit.lean) は未処理部分が空という条件から、入力が満たすべき
  pattern の上限を取り出す。guard による被覆は認めない。前節の四つの arm では
  [flag_limit](EffectOpenRest.lean) の上限が `:flag true` と `:flag false` の並びになる。
  [Ty.leftover](EffectOpenVariant.lean) は、一部しか覆っていない tag の残余に元の payload
  全体が入ることを示す。
- [Grows.success、feasible](EffectOpenGrowth.lean) は各変数の既知の下界を集合包含で広げる場合を扱う。
  広げた先に型付けが一つでも存在することと、下界自体で型が付くことが同値になる。
  この存在判定を経ても、代入には引き続き上限と本体の検査条件がかかる。

#### 型区間の解と保証の範囲

[window](EffectOpenBounds.lean) は一つの欄に寄与する型を下界の列にする。
整数検査と guard は各下界をそれぞれ int、bool と比較する。[Eff.rest](EffectOpenEffects.lean)
は印付きの要求を型引数ごと残すか、印が一致する全体捕捉なら取り除く。
[Port.family](EffectOpenUse.lean) で捕捉前の行と残余のどちらからでも、親、引数位置、重み、
対象 operation を指定して既存の型区間を取り出せる。共通の格納型を要求するのは
`Use.store` を指定した箇所である。

[検査条件の変換](EffectOpenSystem.lean) と [Plan.principal、extend](EffectOpenSolve.lean)
は、入力の割当てを固定したときの区間制約の全解と、後から制約を加えたときの解の存在を扱う。
Plan.complete と rejects は、値の各変数に有限な集合を与える場合に、前節の型付けと
外部の型制約・利用条件を合わせた判断について成功と失敗を特徴付ける。
変数に名目型の項も対応させる場合、Plan.typed と safe は、その項と値の集合が int と bool の
二つの検査で一致するという Represents を仮定する。safe はさらに実行環境の適合を要する。

[OpenRowTests](Audit.lean) の int と str の例は名目型の制約を検査する。実行器の値は前節と同じで、
文字列の実行や一般の構造部分型を扱わない。tag そのものは二つの基本型検査で any として扱い、
内部の値は射影してから調べる。通常の送信は bool を渡し int を受け取る。一般の effect 型引数と
その利用条件は外から与える。次節では同じ plan から再帰的な variant 行を求め、
payload に対する要求を構造部分型の比較へ渡す。

### 再帰的な variant 行と構造部分型

[Branch.Regular.Chain](EffectRecChain.lean) では、一つの `case` の結果を入力の型変数
`R` に戻す。二つの arm がそれぞれ次の下界を作る。

```text
:done int ≤ R
:next R   ≤ R
```

結果は `:done int`、`:next (:done int)`、`:next (:next (:done int))` と続く。
Chain.inferred は任意の値について、結果のグラフがその値を受理することと、
ある自然数 `k` 回だけ `:done int` を `:next` で包んだ値であることの同値を示す。
一方、二行目の下界しかないとき、最小解に有限の値は一つもない。
この違いは、部分的に覆った tag を残すかどうかの判定にも必要になる。

#### 最小解と網羅性

入力は有限個の正の下界 `E ≤ Rᵢ` と上限の検査である。個々の値は有限だが、各変数に
割り当てる集合は無限でもよい。相互再帰、同じ変数に対する複数の下界、tag の付加、
取り出し、除去、合流、未処理部分がある tag の復元を組み合わせられる。

- [Form](EffectRecForm.lean) を [グラフの規則](EffectRecGraph.lean) に展開する。
  [compile](EffectRecCompile.lean) は終端と tag の辺を有限の [Horn 節](Horn.lean) にする。
  辺を加えるには遷移先に値が必要である。飽和では新しい結論を一つ得るごとに、その結論を
  持つ節を除く。停止の根拠は残る節の数であり、再帰の深さを指定する必要はない。
- [solved](EffectRecClosed.lean) は計算結果が元の規則を満たすことを示す。
  [forced、productive](EffectRecLeast.lean) と [read_forced](EffectRecBounds.lean) は
  各辺に実際の値があり、計算結果に含まれる値が全解で強制される値と一致することを示す。
  [Fields.names、slot、merged](EffectRecFields.lean) は、同じ tag の全遷移先を一つの欄にまとめる。
  `:id 'a` と `:id 'b` に対して返す欄は `:id ('a | 'b)` の一つだけである。
- [pattern の変換](EffectRecPattern.lean) では or pattern の右側には左側が外した値だけを渡す。
  [lower_exact](EffectRecLower.lean) と [term_iff、catch_iff](EffectRecFinite.lean) は、
  有限の割当てで前節の行の計算と、元の `case`・`catch` の型付けをそれぞれ復元する。
- [上限のグラフ](EffectRecDemand.lean) は tag を一つ読むごとに対応する要求へ進む。
  同じ tag に複数の要求があれば全てを課す。[Demand.rejected](EffectRecDecide.lean) は、
  拒否と、要求に違反する有限の値の存在を同値にする。[infer_exact、later](EffectRecSolve.lean)
  は下界と上限を同時に満たす解の存在を判定し、計算後の出力への追加要求も扱う。
  [Profile.analyze](EffectRecPlan.lean) は前節の plan の検査条件をこの判定に渡す。

#### 式の結果を別の式の入力に使う

[Block](EffectRecBlock.lean) の各定義は、結果を戻す変数、環境、解決済みの式を持つ。
環境の型から自分や別の定義の結果変数を参照できる。Block.Typing は任意の定義と、
提案された解に含まれる任意の有限な入力について、元の Term.Typing で型が付き、
その結果が指定された変数に入ることを要求する。
[finite_witness](EffectRecSlice.lean) により、ある値が結果に入ることは有限な入力だけで
証明できる。残余の復元に二つの根拠が必要なら、両方が入る入力を取る。

Block.exact と rejected はこの判断に対し、成功と解の存在、失敗と解の不存在をそれぞれ同値にする。
Block.principal は、成功時に指定した変数の結果が全解に共通する値と一致することを示す。
これらの定理は前節の整数・真偽値・tag を扱う `simple` について、任意の effect 行の割当てで成り立つ。
効果の割当ては固定し、ここで再帰するのは値の型である。

#### tag の中身に対する構造的な要求

[章4.7b](../../spec/04-types.md) の要求による比較に従い、合流した全ての供給元を同じ要求に対して調べる。
[Structural.check_exact](EffectRecStructural.lean) は [章10.16](../../spec/10-inference-core.md) の
[構造部分型判定](../Yulang/StructuralDecisions.lean) に、印付き effect 行の包含を渡す。
record の幅と先頭 field の優先、組、union・intersection、関数の引数と結果の分散、
関数の両方の行を比較できる。

[Target.joint](EffectRecTarget.lean) によると、`:id (A | B)` に対して `:id T` を要求できる条件は
`A ≤ T` かつ `B ≤ T` である。例えば `{x: int, y: str}` と `{x: int}` なら両方とも
`{x: int}` の要求を満たす。後者が `{x: str}` でも合流できるが、同じ要求は満たさない。

取り出した結果に外側の tag が残らなければ、[collect](EffectRecCollect.lean) で終端の構造型を
union に合流できる。[interval_exact](EffectRecInterval.lean) は、任意の候補型について、
求めた下界と指定した全上界の間に入ることと、入力制約・plan・利用条件を同時に満たし、
結果をその型で受け取れる解があることを同値にする。interval_solved と interval_rejects は
下界自身の適合と拒否の正確さを示す。外側の tag が残る結果には Target の行の要求を使う。

[検証例](Audit.lean) は深い再帰、相互再帰、guard、通常終了と浅い再開、負の重みを持つ
関数の行を含む。ここまでの構造型は変数を含まない有限の木を終端に置く。

### variant の中で型変数を共有する

`:id {x: int, y: bool}` と `:id {x: bool}` が同じ `:id r` に届き、`r` に
`{x: α}` を要求すると、`int ≤ α` と `bool ≤ α` が生じる。どちらの record も
`x` を持つ。両方を受け取れる型に `int | bool` がある。この後に `α ≤ int` を加えると、
`bool ≤ int` が必要になって失敗する。

[one_exact、catch_exact、same_tag](EffectNestedMerge.lean) は、任意の行の割当てについて、
一つの tag を取り出して返す `case` と、同じ通常終了 arm を持つ操作なしの `catch` を扱う。
検査が通り、結果を型 `T` で受け取れることは、全入力がその tag を持ち、
どの中身も `T` で受け取れることと同値である。同じ tag の供給元が二つあれば両方に
同じ要求がかかる。型の異なる中身を加えても、網羅性のために別の tag が必要になることはない。

#### 二つのグラフを解く

[Nested.Problem](EffectNestedModel.lean) は、前節の variant 行の下界と利用条件、
[章10.21](../../spec/10-inference-core.md) の構造型グラフ、初期の部分型制約、
結果として読む型の節点を受け取る。行の終端は構造型の節点を参照する。
節点 0 と 1 はそれぞれ `int` と `bool` で、残りの `k` 個には型変数、基本型、
`never`、`any`、組、variant、record、関数を置ける。子は同じグラフの節点を参照する。

1. [Batch](EffectNestedBatch.lean) は行の最小解を求める。
   行の制約は正の下界で、利用条件は届く全ての値に対する要求である。
   構造型の割当てを変えずに、任意の解の行を最小解に縮められる。
2. [Policy](EffectNestedNeed.lean) は tag を読むごとに次の要求へ進む。
   [collect_exact](EffectNestedReach.lean) は行の節点と要求の状態の対をたどり、
   届く全ての値を検査することと、集めた有限個の条件を満たすことを同値にする。
   この段階では節点間の比較関係を任意に取れる。
3. [RegularSchemeInference](../Yulang/RegularSchemeInference.lean) が構造型の制約を解く。
   比較の意味は再帰型を任意の有限深さで観察したときの部分型関係である。
   関数では引数の型と入力行を反変、結果の型と出力行を共変に比較する。
   構造型の比較のキャッシュは最大 `(k + 2)²` 対である。展開の深さを指定する必要はない。

[analyze_exact](EffectNestedPlan.lean) は相互参照できる式の組と、続く plan の検査を合わせ、
外側の tag を取り出した結果を一つの節点に渡す。成功と、この組の全ての下界・検査・結果への
要求を満たす割当ての存在が同値になる。tag を含む結果をそのまま保つには `Batch.plan` を使う。
[later_exact](EffectNestedLater.lean) は成功後に出力への要求と構造型の制約を追加する。
行の表を再利用し、保存した比較と追加分を合わせて構造型の制約を解き直す。

#### 解の範囲と再帰が必要な例

- [sound、feasible、rejects](EffectNestedModel.lean) は、任意のパラメータで具体化した
  結果が最小の行とともに元の問題を満たすこと、成功と解の存在、拒否と解の不存在の同値を示す。
- [models_exact、principal、output_exact](EffectNestedPrincipal.lean) は、行の割当てを
  存在量化した全節点の解を相互部分型の範囲で復元する。指定した節点を上位型で受け取れる
  範囲も元の制約と一致する。行の表が受理する記号列は全解で結果に含まれるものと一致する。
- [Cycle.separation](EffectNestedCycle.lean) では `:id` から取り出した関数を `X` で受け取り、
  逆向きの制約も課す。すると `X` と `X → int` は相互に部分型になる。実際の推論が成功し、
  有限の型の木では解けない。後者には、関数の引数に入るたびに真偽を反転する単調な観察を使う。
  有限の木ならこの観察が定まり、相互部分型の二つの型で真偽が逆になると矛盾する。

pattern で分解する tag と真偽値は行に明示する。構造型の節点は pattern から見えない。
後から節点の型が決まっても、その型から行の選択肢を作り直す処理は含まない。
関数の印付き effect 行と record の field 列は固定する。ここでの完全性は、この有限の単相グラフと
行の制約に対するものである。任意の式からのグラフ生成、構造型を含む式の実行時安全性、
再帰関数の実行時の停止性は対象外である。

### 省略可能な引数と名前つき引数

[式 §3.3](../../spec/03-expressions.md) の呼び出しと、
[pattern §3b.3](../../spec/03b-patterns.md) の既定値、
[型 §4.3](../../spec/04-types.md) の record の合成を扱う。
`my f {x = 0} y = x + y` を例に取る。

| 呼び出し | 適用するときの扱い |
| --- | --- |
| `f(2)` | `f({}, 2)` と同じ。先頭の record の全 field を省略できる。 |
| `f(2, x = 1)` | `2`、`1` の順で評価し、`{x: 1,}`、`2` の順で渡す。 |
| `f(x = 1)` | record だけを渡す。`y` を受け取る関数が残る。 |
| `f(r)` | `r` が record ならそのまま渡す。合わない field があれば型エラーとなる。 |
| `f(u)` | `u` が record か不明な間は保留する。 |
| `f()`、`f 2` | それぞれ unit、整数を直接渡す。どちらもこの関数の record 引数に合わない。 |

#### record の合成と既定値

[Row](EffectArgsRecord.lean) は field 名から値への部分写像である。合成では左側に値が
あればそれを使う。`Shape` は各 field の有無と中身、record 全体の選択肢、合成を表す。
例えば `{x: 1,}` と `{y: 2,}` の二択を、両方を持つ場合もある record に広げない。
[Shape.exact](EffectArgsLookup.lean) は、ある field の候補を求める計算が、その形に属する
record 全体で実際に取りうる候補と一致することを示す。合成の左右の入力は独立に選ぶ。

- [spread_exact、forward](EffectArgsEquiv.lean) によると、`{..base, x: 3}` の `x` を
  `T` で読むには、`base` に `x` があればその型を `T` 以下にし、無い可能性があれば
  `int ≤ T` も課す。有無が未知で中身の型が `α` なら下界は `α | int` となる。
  `{x: 3, ..base}` では `x` への要求は先頭で満たし、他の要求だけを `base` に回す。
- [Pattern.exact、empty_exact](EffectArgsPattern.lean) は、関数の引数で照合が必ず
  成功する条件を検査する。`{x = 0}` は `x` があればその中身、無ければ `0` を束縛する。
  束縛の型には中身と既定値の両方から下界が入る。宣言で必須とした field に既定値を
  書く場合と、省略可能とした field を既定値なしで必ず取り出そうとする場合は拒否する。
  個々の呼び出しで `x` を渡したときも、関数の定義にある既定値の型を検査する。

#### 呼び出しから主型まで

1. [group、pack](EffectArgsCall.lean) は名前つき引数を一つにまとめる。
   `insert_exact` と `wait_exact` は、先頭の仮引数を省けるか、最初の位置引数が
   record かという二つの情報について、補完するかどうかが全ての具体化で一致すれば決定し、
   両方の解釈が残る場合だけ補完の判定を保留することを示す。
2. [prepare](EffectArgsPrepare.lean) は先頭の仮引数が record pattern と分かっている
   関数を扱う。[prepare_exact](EffectArgsSupply.lean) は独立した四つの適用規則との同値を、
   [Site.omitted、Site.packed](EffectArgsEquiv.lean) は明示的な適用と推論結果が等しいことを示す。
3. [walk、check_exact](EffectArgsApply.lean) は record を適用した後の型から、
   渡された位置引数の数だけ関数の型をたどる。各引数への要求を前節と同じ制約に加え、
   残った型を結果として読む。引数が尽きれば、結果が関数でもそこで止まる。
4. [Site.infer](EffectArgsInfer.lean) は成功・拒否・保留を区別する。`sound` は任意の
   具体化の健全性を、`feasible` は現在の情報で導出できる型付けと成功の同値を、
   `principal` は上位型も含む全ての結果型の一致を示す。`rejects` は保留を除いた場合に
   拒否と型付け不能を同値にする。
5. [Site.retry](EffectArgsResume.lean) は周囲の制約を解いて呼び出しを再検査する。
   [Site.resume](EffectArgsRefine.lean) は、新たに採用した形の節点と元の節点が
   周囲の全ての解で相互に部分型になることを示す。実装はキャッシュにある双方向の比較を
   根拠にする。片側の比較だけの場合は保留が残りうる。例えば `f(u)` に対して
   `u ≤ int` と `int ≤ u` がそろうと `{}` を補う。record の節点との比較が両方向に
   そろうと、`u` が明示的な record 引数となり、`y` を受け取る関数が残る。

#### 評価順と証明の前提

[Eval.order、state、strict](EffectArgsEval.lean) は、状態を受け渡して値を返す任意の計算を
書いた順に評価する。合成で隠れる field の式も評価する。
[Eval.bind](EffectArgsDefault.lean) は既定値を欠けたときだけ評価する。
それまでに束縛した名前を環境に加え、照合が外れると後続の既定値を評価せずに止まる。
[Eval.inferred](EffectArgsSafety.lean) は推論が返した型の任意の具体化について、
実際の record が入力の形を満たし、部分型が値の所属を保ち、既定値の計算がそれぞれ
先行する束縛の下で型を守れば、照合が成功して結果の環境も束縛の型を守ることを示す。

入力には解決済みの field 名、引数と既定値の型の節点、先頭の pattern、関数本体の制約、
各引数について分かっている形を渡す。幅の部分型で見えなくなった field の有無は未知とし、
中身の型を表す節点を呼び出し側から受け取る。正確な record リテラルでは欠けた field を
不在と指定できる。未知の関数の型から仮引数の列を発見する処理、保留が必ず解消する条件、
引数の計算が途中で中断する場合の handler との相互作用、構文木からの自動変換は扱わない。

### 省略可能な引数を持つ関数の式からの推論

前節の `Site` に渡す型の節点、field ごとの情報、本体の制約を、名前を解決した純粋な式から
作る。[Program](EffectFromProgram.lean) は先頭の record pattern、後続の仮引数の名前、
本体、実引数を一組にしたもの。例えば `my f {x = 0} y = x + y` と `f(2)` は次のように書ける。
番号 7 は field 名、10 と 11 はそれぞれ束縛した `x` と `y` の名前である。

```lean
import Fresh.EffectFromNamed
open Fresh.Effect.Branch.Regular.Nested.Args.Source

def exampleCall : Program :=
  ⟨[{ label := 7, name := 10, fallback := some (.num 0) }],
    [11], .add (.var 10) (.var 11), .ordinary (.c [.pos (.num 2)])⟩

#guard exampleCall.run = some (.num 2)
#guard {exampleCall with args := .ordinary (.c [.pos (.num 2), .named 7 (.num 1)])}.run =
  some (.num 3)
```

#### 式から制約を作る

- [Term.exact](EffectFromTerm.lean)、[Record.exact](EffectFromRecord.lean)、
  [Arguments.exact](EffectFromArguments.lean) は、生成された制約を満たすことと、
  同じ環境でその式を型付けできることの同値を示す。整数、真偽値、変数、整数の加算と
  零判定、局所束縛を扱う。record 式には field、合成、条件分岐、変数、局所束縛がある。
  分岐は両側を検査し、合成で隠れる field も式自体を検査する。
- [fresh、unique](EffectFromSlots.lean) は pattern の各 field に入力と束縛の二節点、
  各位置引数に入力と関数の二節点を割り当てる。明示的な record を識別するために
  一節点を別に取る。[defineFn](EffectFromFunction.lean) は既定値を記述順に検査し、
  先に束縛した名前を次の式から見えるようにする。位置引数は本体の環境で初めて見える。
- [Chain](EffectFromChain.lean) は呼び出しの結果を単相の名前に束縛し、次の呼び出しの
  実引数、既定値、本体から参照できるようにする。例えば `my a = g(true)` の次に
  `f(a)` があり、`g` が位置引数をそのまま返すと、両方からの要求で `bool ≤ int` が
  必要になり、推論は失敗する。各呼び出しに[別々の節点を割り当て](EffectFromSeparate.lean)、
  参照先の節点を共有して[制約をまとめる](EffectFromCombine.lean)。
  [Chain.exact](EffectFromTogether.lean) は、一つの割り当てが全体の制約を満たすことと、
  同じ割り当てですべての呼び出しを型付けできることの同値を示す。

#### 主型、書き換え、評価

[Program.principal](EffectFromPrincipal.lean) と [Chain.principal](EffectFromSolve.lean) は、
任意の目標型について、推論が成功してその型が得られることと、元の式にその型が付くことが
同値だと示す。両側とも型グラフの拡張と上位型への拡大を許す。`feasible` は解の存在と
成功の同値を示す。位置引数が宣言の個数以下なら、部分適用を含めて保留がなく、
[Program.within_arity](EffectFromArity.lean) と `Chain.rejects` により、拒否と型付け不能が
同値になる。位置引数が多く、本体の結果が関数か決まらなければ保留が残りうる。

- [Program.omitted](EffectFromOmission.lean) は全 field に既定値があり、非 record の
  位置引数だけを一つ以上渡す C 風の呼び出しで、先頭に `{}` を書いても推論結果が等しい
  ことを示す。`omitted_run` は評価結果の一致を示す。
- [namedRow](EffectFromPacking.lean) は名前つき引数を記述順に合成する。
  [Program.packedAt、packed_instance、packed_run](EffectFromNamed.lean) は名前つき引数が
  一つ以上あるとき、この record を先頭に渡す形との型付け、結果型の集合、純粋な評価結果の
  一致を示す。元の呼び出しは[書いた順に評価する](EffectFromActuals.lean)。
- [Program.safe、Chain.safe](EffectFromSafety.lean) は、すべての呼び出しが位置引数を
  過不足なく受け取り、推論が成功したなら、評価が値を返し、その値が推論結果の任意の
  具体化に属することを示す。[式](EffectFromEvaluate.lean)、[record](EffectFromSpreads.lean)、
  [既定値と引数の束縛](EffectFromBinding.lean) の安全性も同じ型付けから導く。

この断片では先頭の明示的な record 式と、それ以外の式を入力で区別する。未知の式が
record かを判定する処理は前節の `Site` に残る。呼び出しごとに関数の定義が与えられ、
束縛は単相で、effect 行は空とする。部分適用は型推論までを扱う。構文解析器の出力からの
変換、再帰的な関数定義、let 多相、effect を持つ既定値はこの節の定理の対象外である。

### 部分適用した関数を束縛して呼ぶ

[式 §3.3](../../spec/03-expressions.md) の例では、最初に `x` を束縛し、後で `y` を渡す。

```yulang
my f {x = 0} y = x + y
my g = f(x = 1)
g 2
```

[Program.start](EffectFromClosure.lean) は record を照合し、欠けている field の既定値を
評価してから、渡された分の位置引数を束縛する。仮引数が残れば、ここまでの環境、残りの
仮引数、本体をクロージャに保存する。`g 2` は保存した環境に `y = 2` を加えて本体を評価し、
`3` を返す。呼び出し側で `x` を `30` に束縛し直して `g x` と書けば、`g` の中の `x` は
`1`、引数は `30` なので結果は `31` になる。

```lean
import Fresh.EffectFromOnce
open Fresh.Effect.Branch.Regular.Nested.Args.Source

def firstCall : Program :=
  ⟨[{label := 7, name := 10, fallback := some (.num 0)}],
    [11], .add (.var 10) (.var 11), .ordinary (.c [.named 7 (.num 1)])⟩

def useLater := LetCall.once firstCall 20 (.num 2)
def shadowed : LetCall :=
  ⟨20, firstCall, .letVal 10 (.num 30) (.call 21 20 (.var 10) (.result 21))⟩

#guard firstCall.start.map Returned.arity = some 1
#guard (useLater.run.bind Returned.value?) = some (.num 3)
#guard (shadowed.run.bind Returned.value?) = some (.num 31)
```

[LetCall](EffectFromFlow.lean) は最初の呼び出しの結果を名前に束縛する。後続の
[Steps](EffectFromSteps.lean) は、その名前への一引数の適用、結果の束縛、スカラー式の
計算を任意の回数つなげる。同じクロージャを繰り返し呼ぶことも、途中のクロージャを
そのまま返すこともできる。[各束縛](EffectFromScope.lean) は型の節点と残りの引数の数を持つ。
後続の適用は、元の関数の型を一段ずつたどり、[同じグラフに制約を追加する](EffectFromContinue.lean)。

- [LetCall.principal](EffectFromInferred.lean) は、残りの引数の数と目標型を任意に固定すると、
  推論でその組が得られることと、その組で元の式が型付けできることが同値だと示す。
  `feasible` は推論の成功と解の存在の同値を示す。`rejects` は最初の呼び出しが位置引数を
  渡しすぎていない場合に、拒否と解の不在を同値にする。
- [Program.limit](EffectFromLimit.lean) は閉じた最初の呼び出しに型が付くとき、
  位置引数の数が宣言の範囲内になることを示す。[Program.returns、LetCall.safe](EffectFromReturn.lean)
  の前提は推論の成功だけである。同じ一つの実行結果が、推論した型のすべての具体化に
  適合する。残りが 0 個ならスカラー値、1 個以上ならその個数の仮引数を持つクロージャを返す。
  [Returned.Typed.resume](EffectFromResidual.lean) は、型に合う引数を一つ渡すと残りが
  一つ減り、結果が次の型に適合することを示す。
- [LetCall.together](EffectFromOnce.lean) は、空でない C 風の呼び出しの結果を束縛し、
  さらに位置引数を一つ渡すと、最初から末尾にその引数を書いた場合と同じ評価結果になる
  ことを示す。`Program.start_value` はスカラー値だけを取り出すと前節の評価と一致することを示す。

ここでも式は純粋で、関数の束縛は単相である。同じ関数の複数の使用箇所は入力の型を共有する。
クロージャを引数として渡す高階の適用、使用ごとの多相な具体化、effect を伴う評価順の
同値はこの節の対象外である。

### 関数の多相な利用と既定値の effect

[型 §4.7](../../spec/04-types.md) と [推論 §10.5](../../spec/10-inference-core.md) の
値制限により、関数の定義は使用ごとに具体化できる。部分適用で計算した結果は共有する。
例えば `ask::number` が整数を受け取り整数を返すとする。

```yulang
my f {x = ask::number 0} y = y
my g = f({})
my a = g true
my h = f({})
my b = h 2
b + 1
```

`g` と `h` で別々に `y` の型が決まり、`b + 1` に型が付く。既定値は `g` と `h` の作成時に
一度ずつ評価される。`h` の定義を削って `my b = g 2` に変えると、同じ引数型に対する
`bool` と `int` の下界が結果にも届く。`b + 1` には整数が必要なので、型が付かない。
異なる型の引数を渡しただけで直ちに矛盾するわけではない。

#### 定義と使用箇所

入力は [Joint.Function](EffectJointRows.lean) 一つと、[Poly.Uses](EffectPolySyntax.lean) による
有限の束縛列である。`call` はその関数を直接呼び、`apply` は束縛済みの関数に一引数を渡す。
`letVal` はスカラー式を評価し、`result` は指定した名前の値またはクロージャを返す。
定義の捕捉環境には整数と真偽値を置ける。引数式は呼び出し側の環境、既定値と本体は
定義側の環境を使う。

- [Lambda.declare](EffectPolyDeclare.lean) は未使用でも定義を検査する。関数の定義だけでは
  既定値を実行しない。[Uses.compile](EffectPolyCompile.lean) は直接呼び出すたびに
  [仮引数と本体の制約を新しい節点で作る](EffectPolyCall.lean)。計算済みの関数を使うときは
  保存した節点をたどる。[Block.lower_exact](EffectPolyLower.lean) は、これらの制約を一度に
  解くときの全割り当てを、元の各使用箇所の型付けに対応させる。
- [Rhs.Types](EffectDefaultExpression.lean) は既定値の要求に渡す値と、応答を束縛した後の式を
  検査する。応答型は operation ごとに固定する。型推論用の式では、要求を payload の
  整数検査と応答型の代表値に置き換える。この置換は [Checks](EffectDefaultJudgment.lean)
  と同じ型制約を生む。実行には [要求と継続の木](EffectDefaultTree.lean) を使い、
  代表値で実際の応答を代用しない。
- [pattern §3b.3](../../spec/03b-patterns.md) の記述順に従い、先行する束縛を後続の
  既定値から参照できる。[effects_exact](EffectDefaultEffects.lean) は、ある field が
  欠ける入力が一つでもあれば、その既定値の要求を採る。[shape_same](EffectJointShape.lean)
  は field の有無を型の節点番号によらず判定できることを示す。条件分岐で片方の枝が
  必ず選ばれる場合も、静的には両枝を考慮する。

#### 推論の保証

[Joint.Block.Typing](EffectJointJudgment.lean) は既定値の式、各呼び出しの入力の形、引数と
結果の型、必要な親の行を同時に検査する。この判断は推論の成功を前提としない。
[Joint.Block.infer](EffectJointPrincipal.lean) は、成功すると型スキーム、残りの引数の数、
起こりうる operation の列を返す。`Report.row` は列を親の集合に射影する。

| 定理 | 保証 |
| --- | --- |
| `failed` | 拒否と、型グラフ・割り当て・結果型・残りの引数数・行の解が存在しないことが同値。 |
| `models_exact` | 成功後、全節点の割り当てが相互部分型の意味でスキームの具体化と一致し、指定の行が推論行を含むことと、その割り当てによる型付けが同値。 |
| `principal` | 任意の目標型・残りの引数数・親の行について、推論から得られることと、元の型付けから導けることが同値。目標のグラフを構造を保つ写像で解と同じグラフに移し、結果型から目標型への部分型関係を調べる。 |
| [safe](EffectJointSafety.lean) | 推論に成功すると、型に合うどの応答を選んでも途中で失敗せず、各経路の結果が型の全具体化に適合する。クロージャでは、保存した環境と残りの関数型を表すグラフについても、同じ割り当てで整合性を示す。 |
| [conservative](EffectJointPure.lean) | 純粋な既定値だけなら、推論結果は [純粋な多相版](EffectPolyTotal.lean) に空の列を添えたものと等しく、実行結果も一致する。 |

この閉じた断片の本体はスカラー式である。[Program.limit](EffectFromLimit.lean) と
[Poly.Block.limit](EffectPolyTotal.lean) は、型が付けば位置引数が仮引数の数を超えないことを示す。
[閉じた式の判定](EffectJointClosed.lean) では未解決の過剰適用も拒否できる。外側から型の
情報が届きうる開いた `Site` の保留規則は変えない。

#### 浅い handler の残余と衛生性

上の例では親の行は `[ask]` だが、`number` は二度現れる。
[浅い handler](../../spec/05-effects.md) が一度再開してその結果を返すとき、
二回目の要求は外側に届く。静的な上界には、この区別のために操作の順序と重複を残す。

1. [Bounded](EffectJointTrace.lean) と [execute_safe](EffectJointExecution.lean) は
   実際の各要求列が静的な列の部分列であることを示す。実行されなかった既定値の要求は
   部分列から抜ける。
2. [Bounded.handle](EffectJointHandler.lean) は、対象の operation を先頭から一回だけ
   取り除いた列が残余の上界になることを示す。別の operation は同じ親でも残る。
   この結果は payload 全体を受け、純粋な応答で一度だけ再開する arm に限る。
3. [trace_exact](EffectJointOrigin.lean) と [Arm.compatible、protected、visible](EffectJointBridge.lean)
   は、符号付きの境界を持つ既存の `Trace` との対応を示す。親が許可されていれば
   捕捉と再開が一致し、隠れていればその handler を置いても元の要求の木は変わらない。
4. [Block.check](EffectJointPolicy.lean) は各 arm の親に対する許可と、外へ残る具体的な
   親に対する出力注釈を検査する。[checked_principal、checked_closed](EffectJointContract.lean)
   は検査後の結果型と残余の上界を特徴付ける。出力に空行を指定して通れば、外に要求を出さず、
   同じ値またはクロージャが両方の実行モデルで得られる。

空行の検査には静的な上界を使う。例えば、record の両枝のうち一方だけが `x` を持ち、
実行時には必ずその枝が選ばれる場合でも、他方で必要な既定値の要求が行に残りうる。
したがって、ある実行で要求が外に出ないことから空行の検査の成功は導けない。

この節では実引数と本体は純粋で、既定値からの要求は整数の payload と整数または真偽値の
応答を持つ。未解決の effect 行、任意の handler 本体、多相な operation、高階の実引数、
複数関数の再帰 SCC、method 解決、rank 2、一般の case はこの統合定理には含まれない。
入力は名前解決後の核であり、parser からの変換は検証していない。

### 再帰関数群と省略可能引数を同じ式から使う

[§4.7 の単相再帰](../../spec/04-types.md#L251) と [§6.4 の method 選択](../../spec/06-roles.md#L279)
を、上の部分適用と組み合わせる。入口は [Link.Rec.Module](EffectLinkRecProgram.lean) である。
[Link.Tests.demo](Audit.lean) を Yulang の記法で表すと次のようになる。
`ask::number` の署名は前節と同じとする。

```yulang
struct box 'a { value: 'a } with:
    our b.next = down(b.value)

my wrap x = box { value: x }
my down(n: int) = if n == 0: 42 else: wrap(n - 1).next
my add {x = ask::number 0} y = x + y
my keep {} y = y
my g = add({})
my n = g 1
my v = down(n)
my h = keep({})
my w = h v
w + 1
```

`g` を作るときに `number` を一度要求する。応答が 1 なら `n` は 2 になる。
`down(2)` は `wrap(1).next` に進み、`box.next` が `down(1)` を呼ぶ。
同じ手順で `down(0)` が 42 を返す。最後に部分適用した `keep` に 42 を渡して 1 を足すと、
結果は 43 になる。既定値を明示的な引数で置き換えた例では要求が発生しない。

#### method 辺と一般化

[Definitions.group](EffectLinkRecBody.lean) は引数の型式と純粋な関数本体から、
各宣言の制約、通常の呼び出し、dot を作る。dot ごとに receiver を作る呼び出しと
method の呼び出しが中間の型を共有する。上の例で使う宣言番号は次のとおりである。

| 宣言 | 最初の依存先 | `next` 選択後の依存先 | 型を決める時点 |
| --- | --- | --- | --- |
| 0 `down` | 1 | 1、2 | 2 と連立する。 |
| 1 `wrap` | なし | なし | 先に一般化できる。 |
| 2 `box.next` | 0 | 0 | 0 に未解決の dot がある間は待つ。 |

[Online](IntervalOnlineRun.lean) は保存済みの `wrap` を具体化して receiver の下界を調べる。
`box.next` が選ばれた後、0 → 2 の辺と 2 → 0 の辺で再帰が分かる。
[cycle、frozen、fixed](EffectLinkFrozen.lean) は、戻り経路のある method 辺の両端が同じ成分に属し、
その成分内の呼び出しを一つの型割り当てで検査し、後の具体化で選択が変わらないことを示す。
[実行時の検索](EffectLinkRecCalls.lean) は呼び出し元、receiver の生成元、名前、引数型式、
中間の型に対応する解決済みの宣言を使う。

[Link.Tests.delayed](Audit.lean) では、宣言 1 自身も別の関数の結果に `.wrap` を適用する。
入力に現れる順番は `next`、`wrap` である。最初に `inner.wrap`（宣言 4）を解決し、
次の回に宣言 1 の結果から `box.next`（宣言 2）を選ぶ。検査ではこの順序、0 と 2 が
同じ成分になること、上と同じ応答で 43 が返ることをまとめて確かめる。

#### 二つの推論器の接続

[Link.Uses](EffectLinkSyntax.lean) は複数の関数を直接呼び出せる。`call` は先頭の record
引数を持つ関数を具体化し、`apply` は計算済みの関数を使う。`invoke` は純粋な再帰関数群が
公開した一引数関数を呼ぶ。この境界で引数型と結果型に使うのは `int` と `bool` で、
呼び出す側がこれらを指定する必要はない。例えば `down(n)` には次の二つの検査がある。

1. [呼び出し側](EffectLinkCompile.lean) では `n` の型に引数型の上界を課し、
   戻り値型を `v` に束縛する。後続の `h v` と `w + 1` も同じグラフを使う。
2. [再帰関数群](EffectLinkInfer.lean) には宣言 0 への関数型の要求を渡す。
   すべての `invoke` の要求を同じ外側の型割り当てで満たす必要がある。
   例えば恒等関数を `bool` と `int` で一度ずつ使えるのは、その引数型が各使用で
   具体化できる場合である。捕捉した一つの型変数に両方の型を要求すると、
   個別の要求を満たせても同時に満たせないことがある。

推論結果は型スキームと外側への条件の組を並べた有限のリストである。
解の一例も各組に持たせる。`Offers ρ` は条件を再び任意の割り当て ρ で解釈する。
同じ入力に複数の組が残ることがある。例えば自分自身をそのまま呼び続ける関数を
整数に適用すると、この境界では戻り値型を `int` にも `bool` にもできる。
その結果に整数を足すときは `int` だけが残る。

[全探索](EffectLinkRoutes.lean) の候補は `invoke` が n 箇所なら 4ⁿ 通りになる。
[枝刈り](EffectLinkPrune.lean) では後ろの呼び出しから要求をまとめ、
どの外側の割り当てでも満たせない組を、それより前の呼び出しとの組み合わせから除く。
[pruned_eq](EffectLinkPruneBlock.lean) は全探索と同じ順で同じ解の例を返すことを示す。
最悪時は候補数が指数的に増える。推論時の効率に関する保証はこの候補数の上界までである。

#### 完全性と実行の安全性

| 定理 | 保証 |
| --- | --- |
| [checks_exact](EffectLinkRecCheck.lean) | 関数本体の各枝を直接検査する判断と、生成した型区間制約・呼び出しの検査が任意の成分、外部環境、局所割り当てで一致する。 |
| [source_principal、rejected](EffectLinkRecSource.lean) | 任意の外側の型割り当て、残りの引数数、目標型、親の行について、結果のいずれかで表せることと元の型付けが同値。リストが空であることと、解が存在しないことも同値。 |
| [models_exact](EffectLinkPrincipal.lean) | 結果型に加え、正則型グラフの全節点の型割り当てについて相互部分型の意味で一致する。 |
| [preserves](EffectLinkRecEval.lean)、[implements](EffectLinkRecExport.lean) | 再帰の深さに関する帰納法で、選択済みの関数本体の実行が公開されたスカラーの署名を守ることを示す。 |
| [safe、checked_safe、closed](EffectLinkRecProgram.lean) | 任意の評価深さで、型の不一致による停止がなく、応答後の操作列は静的な列の部分列になる。空の出力行で検査が通れば、浅い handler の外に要求は残らず、符号付き境界を持つ実行でも同じ結果になる。 |
| [stable、unique](EffectLinkRecStable.lean) | 一度返った値やクロージャは、深さを増やしても変わらない。同じ handler 列で完了した二つの結果は推論候補や深さが違っても一致する。 |
| [embed_principal、embed_rejection、embed_run](EffectLinkConservative.lean) | 再帰関数群が空で record 引数を持つ関数が一つなら、前節の推論で表せる型、拒否、実行結果が保たれる。 |

[評価の深さ](EffectLinkOutcome.lean) は再帰関数群を実行するときだけ指定する。
例の `number` への応答が 1 のとき、深さ 4 なら打ち切り、5 なら 43 を返す。
打ち切りは型エラーを表す `fail` と区別する。型が付いたすべての式がいつか値を返すことや、
打ち切った実行が発散することは主張しない。

入力の宣言番号、仮引数の型式、捕捉する型変数、中間の型変数、名前の可視範囲は解決済みとする。
再帰側の本体は純粋で、一引数、共変な単項コンストラクタ、整数のゼロ判定と減算、
通常の末尾呼び出し、receiver を作る呼び出しに続く method 呼び出しを扱う。
完全性は [Online.Resolves](IntervalOnlineStage.lean) の探索規則を含む。
最後まで未知の receiver を role や field に振り分ける規則、union の cast、全注釈の多相再帰、
再帰側から record 引数を持つ関数への呼び戻し、再帰本体の effect、任意の型を渡す境界、
構文木からこの核への変換はこの定理の対象外である。

### 再帰関数群の単相化と実行

入力は前節の `Link.Rec.Module` である。[Mono.compile](MonoCompile.lean) は型推論で最初の解を見つけ、
純粋な再帰関数群と呼び出し側を変換する。`compile_none` は失敗と元の式に型付けが存在しないことの同値を示す。
`compileChecked` はさらに handler の許可と残余行を検査し、`accepted` は元の検査との受理の同値を示す。
全体の主性を記述するには前節の解の集合を用いる。最初の解だけで全ての型を表せるとは限らない。

1. [呼び出し箇所の変換](MonoClient.lean) では各 `invoke` に、その位置で推論された
   [引数と戻り値の型](MonoEntry.lean) を付ける。恒等関数を真偽値と整数に適用すると、
   同じ本体を指す `boolBool` と `intInt` の二つの入口ができる。
2. [再帰側の命令](MonoCode.lean) は整数一つを受け渡す。真偽値は 0 と 1 に対応し、
   この断片の単項コンストラクタと射影は実行時に消える。消去前に型が合わない実行については
   [シミュレーション](MonoSimulation.lean) が結果を制約しないため、入口の証明では元の型安全性も用いる。
3. [組み立て](MonoAssemble.lean) は各関数の両枝を準備し、解決計画を一度走査して
   [呼び出し箇所、引数の型式、receiver の型式](MonoSelect.lean) が一致する最初の選択を埋め込む。
   `chain i j x` は `i` に `x` を渡し、その結果で直接 `j` を呼ぶ。実行時に method 名は残らない。
4. [Image](MonoImage.lean) は有限の関数表と出現順の入口列を持つ。`linked` は関数番号の一意性と、
   全ての入口および分岐の参照先が表にあることを示す。
   [load](MonoRelocate.lean) で疎な関数番号を配列の位置に置き換える。
   [実行ループ](MonoMachine.lean) が保存するのは `chain` の後段の位置と深さだけである。
   前段と後段にはそれぞれ親の深さから 1 を引いた値を渡す。

[runDense_correct、runDense_checked、runDense_closed](MonoExecutable.lean) は配列を使う実行を扱う。
コンパイルが成功すると、任意の推論解と評価深さで、再開後を含む要求の木が元の実行と一致する。
出力行を空として検査が通れば、handler 適用後は型に合う結果か深さによる打ち切りになる。
呼び出し側の record 引数、既定値、クロージャの実行には前節のモデルを使う。
単相の命令列にしたのは再帰関数群とその入口までである。

#### 費用の範囲

| 対象 | 証明した上限 |
| --- | --- |
| [最初の解の探索](MonoSearch.lean) | [metered_bound](MonoSearchCost.lean) は呼び出し箇所が k 個なら完全な候補の検査が 4ᵏ 回以下、途中の検査が (4ᵏ − 1) / 3 回以下であることを示す。最初の候補が通るときは完全な検査が 1 回、途中が k 回となる。 |
| [関数表の添字操作](MonoCost.lean) | 定義数を N、関数番号 i の高さを h(i) = ⌊log₂(i + 1)⌋ + 1 とする。[解決済みの計画](MonoCostBound.lean) で、読み取り時に調べる節と書き込み時に作る節の総数は 7 Σ h(i) 以下。最大の高さが H 以下なら 7NH 以下となる。 |
| [生成物](MonoCostSize.lean) | 命令は両枝を数えて 2N 個以下。関数表の節は Σ h(i) 個以下。 |

途中の検査では捕捉変数を共有する外側の解が存在するかを調べる。そこで得た一例には固定しない。
[firstResult_eq](MonoSearch.lean) は全候補を調べた場合の最初の解と、証人を含めて一致することを示す。
最悪時の探索は指数的である。制約ソルバー内部、リストの走査、型式の比較、任意精度整数の演算、
配列への変換、実メモリ量や実行時間はこの費用に含めていない。

#### 呼び出しの型が一つに定まる場合

[compileSelected](ScalarCompiler.lean) は、呼び出し箇所ごとに署名が一つに定まるかを調べてから探索する。
[selectResult_eq](ScalarDecision.lean) により、受理、拒否、最初の解とその証人は
前節の探索と常に一致する。handler の検査を含む `checkSelected` でも生成物が一致する。

1. [survey](ScalarProfiles.lean) は呼び出し先の関数番号を添字として、4 通りの署名のうち
   単独で成立するものを保存する。成立する署名が空でも、その関数番号の検査は繰り返さない。
2. [shape](ScalarFacts.lean) はリテラル、解決済みの加算・ゼロ判定、局所束縛から引数の型を求める。
   [predict](ScalarPrediction.lean) は確定した呼び出しの戻り値型を後続へ渡す。
   record 引数を持つ関数の呼び出しや部分適用で変数が上書きされたら、それまでの情報を消す。
   型が分からない引数については、引数の型による候補の除外を行わない。
3. 署名が一つも残らなければ拒否し、複数残る箇所に出会えば前節の探索に戻る。
   全箇所で一つに絞れたら、その組だけを [attempt](EffectLinkInfer.lean) で検査する。
   例えば恒等関数を真偽値と整数で使うと、一つずつは成立しても、関数群の外側に
   仮引数の型変数を捕捉している場合は共通の割り当てが存在しない。最後の検査は省けない。

[queries_le](ScalarProfiles.lean) により、異なる呼び出し先が D 個なら単独の署名の検査は 4D 回以下となる。
[simple_bound](ScalarBound.lean) の十分条件は、各引数がリテラル、加算、ゼロ判定のいずれかで、
各関数で同じ引数型に対して可能な戻り値型が高々一つであること。このとき探索途中の検査はなく、
全体の検査は高々 1 回で済む。局所変数を使っていても、実際に曖昧さが残らなければ
[single_attempt](ScalarBound.lean) で同じ上限が成り立つ。
これらは問い合わせ回数の上限であり、個々の制約を解く時間は含まない。
曖昧さが残る場合は単独の署名の検査が加わり、探索の最悪時の上限も指数的なままである。

#### スカラーの呼び出し側の直接検査

呼び出し側に record 引数を持つ関数の宣言が一つもないとき、局所束縛、整数と真偽値の捕捉、
再帰関数群の呼び出しにはスカラーの環境だけを使える。関数群の内部の型はこの制限を受けない。

- [Local.typed](ScalarLocal.lean) は整数加算とゼロ判定の引数も調べ、束縛のスコープを復元する
  検査と `Term.Types` の同値を示す。前節の型の予測だけでは `zero true` の誤りを検出できない。
- [Local.run](ScalarClient.lean) は署名列を一つ受け取り、呼び出し先、引数の型、出現順、個数を調べる。
  結果は最後に指定した変数の型である。部分適用できる値はこの環境にはないので、適用は拒否する。
- [Local.inferred](ScalarFeasible.lean) は関数群の推論成功後、任意の署名列について、
  直接検査の成功と関数群の制約の可解性がそろうことと、元の推論結果にその署名列が存在することの同値を示す。
- [Local.select_eq と Local.rejected](ScalarSelect.lean) は関数群の推論が失敗する場合も含む。
  先頭の解について、署名列、出力の型ノード、残りの引数の数、外側の型変数の証人が一致する。
  解が返らないことは、このブロックに型付けが存在しないことと同値である。
- [Local.linear](ScalarWork.lean) は署名列一つの検査について、成否と出力が直接検査と一致し、
  訪問する式と文の数が構文上の節点数以下であることを示す。適用で即座に拒否するときはその先を数えない。
  変数表の読み書きに要する時間、署名の探索、型区間の求解は含まない。

#### union の区間と never

[章10](../../spec/10-inference-core.md) の包含、分岐の union、[章4](../../spec/04-types.md) の
`never` について、互いに素な型の集合を扱う。[UnionInterval](UnionInterval.lean) の型変数は
任意の集合を取れる。下界を与える要素、変数間の包含、上界から除く要素を入力とする。
空集合は `never` を表す。未知の変数が空集合を取り得ることと、その変数を `never` に固定する
ことは異なる。入力側に到達する上界を残すので、恒等関数も引数型を固定せずに一般化できる。

`accepted` は解の存在を判定し、`least_value` は下界の伝播で得た解がすべての解に含まれることを示す。
`principal` は単引数関数の入力と出力を残し、ほかの変数を隠したときの全インスタンスを特徴付ける。
入力に許す要素、出力に必要な要素、入力の型が出力に含まれるかの三つで十分である。
この射影は一回の独立した具体化を扱う。再帰群の内部には同じ変数間の包含を置く。

[UnionReach](UnionReach.lean) と [UnionBatch](UnionBatch.lean) は、型の種類を A、
下界・除外・包含の件数を L、H、E、一般化する入力数を K としたとき、
重複も含めた作業リストからの取り出し回数が A(L + H + 2E) + K(1 + E) 以下であることを示す。
参照実装のリスト探索、隣接表の構築、関数の SCC 分割はこの回数に含めていない。
構造を持つ型同士の部分型関係は別の問題であり、ここでは各要素が独立であると仮定する。

#### 分岐と異常終了を含む再帰群

[UnionExpr](UnionExpr.lean) の式は、整数、有理数、浮動小数点数、真偽値、文字列、変数、単相束縛、単引数関数の呼び出し、
数値演算、分岐、表示、文字列連結と異常終了を含む。変数と式には名前解決で番号を付ける。
`Typed` は両方の腕を要求する。結果に両腕の union を含める。`abort` の引数には文字列を要求し、
結果の中心は空集合に固定する。`generate_exact` はこの型判断と区間制約の同値を示す。

[UnionGroup](UnionGroup.lean) は依存先を先に並べた再帰群の列を受け取る。各群の中では一つの
割り当てを共有し、先行する群の関数を呼ぶたびにその群の型判断を独立に満たせばよい。
`interface_exact` は射影した各関数の型がこの判断の全解を保存することを示す。
`result` は入口に基本型一つを与えたとき、出力を含む任意の型と宣言的に許される戻り型が一致することを示す。
空の union での成功と、型付けの失敗とは異なる。

[UnionSafe](UnionSafe.lean) は評価の深さを任意に取り、型で行き詰まらず、通常の結果は推論した
union に含まれることを示す。`never_returns` は出力が空のときの結果を深さ切れと異常終了に限定する。
[UnionCode](UnionCode.lean) は式をスタック命令に変換する。`compiled` は型付けと命令生成の成否が
一致すること、`correct` は生成した命令が元の評価結果をメッセージも含めて保存することを示す。
型の中心は実行時に渡さない。値には種類の区別が残る。ここでの出力は群ごとに共有するコードで、
全関数の型別の単相化は含まない。

#### 数値の部分型と実行時の表現

[§4.1](../../spec/04-types.md) の順序を [Primitive](Primitive.lean) で定める。
基本型をそれ以下のタグの集合で表すと、和と積はそれぞれ和集合と共通部分になる。
`absorbs` は比較できる二型の和が大きい側、積が小さい側に一致することを示す。
単相化に使うタグの集合は別に保持する。例えば `int` と `float` の二つの経路に
同じ公開型 `float` が付いても、実際に渡されたタグで入口を選べる。
[publicRow](UnionPrimitiveView.lean) は各列を下に閉じる。[Program.primitive](UnionProgramProof.lean)
はこの公開型を含む下に閉じた行がちょうど型判断で許される行であることを示す。

[Number](Number.lean) は有理数の四則演算と binary64 への変換を定義する。
`nearest` と `overflow` は丸めの両場合を扱う。ゼロ除算と literal の受理条件は
`divide_zero` と `decimal_exact` で確認できる。[cast_exact](UnionNumber.lean)
は注釈への適合と変換後のタグの所属を結ぶ。

[Precision.end_to_end](UnionNumericProgram.lean) は単引数のスカラー式で、
演算の精度の決定から単相化と実行までを扱う。[精度の制約](UnionPrecision.lean) では
整数、有理数、浮動小数点数の順に大きくなる三段階の値を使う。各 SCC の内部と、
先に処理した関数から取り込む制約を同じグラフに載せる。四則演算では入力から結果への
辺を足し、除算では結果の下限に有理数を置く。等値比較の結果にこの辺は足さない。
精度だけを伝える辺を通常の型の伝播に使うと整数のタグが浮動小数点数の結果にまで
現れてしまうため、精度の選択後は元の式に選んだ演算を付けて型を検査する。
`least` は最小解、`order_independent` は初期情報と辺の並びや重複に対する独立性を保証する。

`Selected.reuse` は、確定した式から型を推論し直した場合も同じスキームが得られることを示す。
実装では推論を繰り返さず、保存したスキームから入口を生成する。
群の式の大きさが N、関数の数が K なら、精度を決める取り出し回数は高々 28N、
通常の伝播と合計して高々 `88N + K(1 + 6N)` である。
精度の根拠がない場合は整数演算を選ぶ規則であり、全ての role の多相な選択までは扱わない。
enum と handler を含む `Returns.Program` では演算の種類と精度は入力に含まれる。
浮動小数点の全演算の IEEE 適合性と任意精度演算のビット計算量はこの定理に含めていない。
有限木に対する数値の順序は別の [IntervalNumeric](IntervalNumeric.lean) で扱う。

#### 宣言全体から実行までの統合定理

[UnionSchedule](UnionSchedule.lean) は両腕と引数式の呼び出しをすべて集め、
[既存の SCC 分割](IntervalComponentOrder.lean) から型の表を取り除いた手続きを使う。
`arrange_eq` は関数番号だけでも同じ群に分かれることを示す。未宣言の呼び出し先や入口は拒否する。
[UnionLaws](UnionLaws.lean) の `Law` は各宣言について、同じ SCC の全体に型が付くことと、
その群から得られる全ての入出力の組が公開されることを要求する。群の内外は双方向の到達可能性で決まる。
`solution` は全宣言が同時にこの条件を満たすことと、順番に群を検査して同じ関係を得ることの同値を示す。
このため未使用の宣言の誤りも拒否する。

[UnionProgram](UnionProgram.lean) の `build` は命令生成の成否と、実際に処理した群での
作業リストからの取り出し回数を返す。`verified` は任意の宣言、入口、引数型について次を示す。

- 呼び出し先がすべて宣言されていれば、各宣言はちょうど一つの群に入る。
- [UnionCost](UnionCost.lean) の上限は群ごとに `60N + K(1 + 6N)` の総和。
  `N` はその群の式の節点数、`K` は関数の数である。失敗した群も数える。
  隣接表の探索、SCC 分割、実行時間の上限は含めない。
- 生成に成功することと許される戻り型が存在することは同値。生成された結果型を含む型がちょうど
  許される戻り型である。どの深さで実行しても入力の評価結果と一致し、型で行き詰まらない。

[UnionOrder](UnionOrder.lean) の `reorder` は、名前解決後の番号と本体を固定して
宣言番号の列を並べ替えても、重複を除いても、成否・結果型・生成コードが変わらないことを示す。
ソース上のシャドーイングや初期化順は変更しない。
[UnionFatal](UnionFatal.lean) は同じ実行結果を [Fatal](Fatal.lean) のトレースに写す。
空の結果型なら、深さ切れ以外では継続にも handler の腕にも戻らず、異常終了のメッセージを保存する。
構文木からの番号付け、Rust 実装の同値性は証明に含まない。
[RunUnion](../RunUnion.lean) で Yulang の入力例ごとに Lean と Rust を照合する。
enum を値として返す例では `Returns.Program.compile` または初期化を含む `boot` で親を推論し、
全入口の親と列ごとの戻り型を比較する。参照実行、末尾に handler を配置した後の評価、ロード後の結果を照合する。
他の例では `Tail.Package.compile` と `withHeads` の成否、入口の型、実行結果も Lean 内で照合する。
Rust とは再帰本体の呼び出し先と戻り型に加え、
handler では各命令と腕の並びも照合する。相互再帰をまたぐ例には、明示呼び出し、
呼び出し元での dot 選択、部分的な捕捉、同名の候補による拒否を含む。
リポジトリ直下で以下を実行すると、保存前と読み戻し後の結果を複数の深さで比較できる。

```sh
(cd lean && lake build Fresh Fresh.HandlerExport --wfail)
(cd lean && lake env lean --trust=0 --run RunUnion.lean) |
  cargo run --locked -q -p yu-core --features syntax --example run_program -- --check
```

#### 同じ型判断から全ての単相な入口を生成する

[UnionSpecialize](UnionSpecialize.lean) は、引数を基本型一つに固定して式を一度たどる。
局所変数については束縛式の結果を使い、関数を呼ぶときはその引数の型に公開スキームを適用する。
関数番号を `i` とすると、整数、真偽値、文字列、有理数、浮動小数点数の入口番号は順に `6i` から `6i+4` までとなる。
一つに決まれば呼び出し先を直接記録する。複数の候補があるときは `6i+5` を記録して、
実行時の値の種類で入口を選ぶ。引数が `never` なら値が到着しない。戻り型が `never` の関数は、
許される引数型のそれぞれに空の戻り型リストを持つ入口を生成する。

[UnionSimulation](UnionSimulation.lean) は具体化で絞った型と型判断の割り当ての両方が実行値を
含むことを示す。[UnionInstances](UnionInstances.lean) は受理可能な入口だけを列に保存し、
[単相化の索引](MonoIndex.lean) に読み戻す。表に型変数、元の定義、スキームは残らない。
[UnionInstanceRun](UnionInstanceRun.lean) は再帰群内の呼び出しも公開スキームの許す使い方であることを示し、
任意の深さで元の評価と一致することを証明する。
[UnionInstanceExact](UnionInstanceExact.lean) の `projection` は従来の一入口の推論と
読み戻した結果型の一致を、不受理の場合も含めて示す。

[UnionMono](UnionMono.lean) の `verified` は、一つの生成物に対し全ての入口の完全性、主性、
実行の一致と[出力量](UnionInstanceSize.lean)を保証する。`F` 個の宣言と合計 `N` 個の式の節点に対し、
入口は重複なく高々 `5F` 個、スタック命令は全部で高々 `15N + 5F` 個。分岐の両腕と復帰命令も数える。
閉じた handler を含む場合、`N` には各使用箇所に展開した handler の式、腕、guard の節点も含める。
文字列や多倍長整数のバイト数は数えない。`measured_verified` は同じ生成物について制約伝播の上限も与える。
これは基本型五つの単引数言語における引数型の単相化であり、結果には union と実行時のタグが残る。
整数・真偽値専用の `Mono.Image` や Cranelift への変換は含まない。

[UnionSharing](UnionSharing.lean) の `shared` は、同じ関数の入口から呼び出し先の番号を取り除くと、
引数の種類によらず同じ命令列が得られることを示す。両腕とその後の継続を含む順序で番号を保存する。
[UnionBodyTape](UnionBodyTape.lean) は本体を後置記法の命令列に変換する。各 handler も
[UnionHandlerTape](UnionHandlerTape.lean) で命令列に変換する。腕は末尾の腕から順に保存し、
読み戻すときに先頭に足す。腕の残りや guard の有無を命令に記録するので、空の表と guard の省略に
追加の命令は要らない。両方の `roundtrip` が元の命令木の復元を、`count` と `count_write` が
handler 内の腕まで含めた保存要素数と命令木の大きさの一致を示す。
[UnionPacked](UnionPacked.lean) の `emitPacked` は関数ごとに本体を一つだけ残し、
各入口には戻り型と番号の列を保存する。`restored` はこの表から元の全入口の命令列を復元できることを示す。
`packed_verified` により、読み戻した表についても完全性、主性、実行の一致が成り立つ。
これはコンパイラが出力した表についての証明であり、任意の外部データに対する検証器の証明は含まない。

同じファイルの `end_to_end` は、伝播回数と保存した表を同時に返す `produce` について次をまとめる。

- `success` は全ての参照先が宣言され、全宣言が同時に型判断を満たすことと、表の生成成功が同値であることを示す。
  例えば、同じ引数を真偽値の条件と整数の加算に使う関数の入力上限は `never` になる。
  この関数だけを定義した場合、生成に成功し、本体を一つ保存する。具体的な入口はゼロ個である。
- `once` と `propagation` は SCC の重複がないことと、上記の伝播回数の上限を保証する。
  `storage` は、保存した本体の命令数が合計で高々 `3N + F`、入口の個数が高々 `5F`、
  呼び出し先の番号の個数が高々 `5C` であることを示す。`C` は元の式中の呼び出し箇所の総数である。
- `reload` は保存に成功した表を必ず読み戻せることを示す。`verified` はその結果について
  全入口の型と実行を保証する。戻り型が `never` のときの異常終了と handler の関係は、
  同じ展開結果に [never_handled](UnionMono.lean) を適用すると得られる。
- `stable` は名前解決後の番号と本体を固定し、宣言の順序や重複を変えた場合を扱う。
  生成の成否と、番号で取り出す各入口の戻り型と命令列が一致する。保存時の列の順序は変わり得る。
  [plan_congr](UnionInstanceExact.lean) は分岐の両腕で各呼び出しの引数が型判断の範囲に収まることを示す。
  その範囲で入出力の関係が一致すれば、内部のスキームの表現に依存せず、直接呼び出しとタグによる
  呼び分けの選択が一致する。

#### enum の構築と case をまとめて推論する

[§4.5](../../spec/04-types.md) の名前付き enum のうち、各タグが引数を持たないか、宣言の型引数を
一つ受け取るものを扱う。[Cases.Site](UnionCase.lean) は構築する式と、それをすぐに分解する
関数の腕を組にする。各腕はペイロードを引数に取る単引数関数に変換済みとする。
引数のないタグでは、腕の本体から参照できない仮引数に真偽値を渡す。

[validate_iff](UnionCaseIndex.lean) は親、タグ、引数の有無、型引数の番号、全タグの網羅の条件と、
配列を使う検査の成否が一致することを示す。
`Tail.Part.dispatch` が受け取るのは、この条件を満たす式である。
一つの呼び出しでは同じ型引数を使う全タグに一つの区間を割り当てる。
構築する全ての値から下界を集め、使う全ての腕の要求が上界を制限する。
`nil` のように型引数を使わないタグは、その型引数の下界を増やさない。
後ろに同じタグの腕があるときも、全腕の戻り型が結果に流れる。

`check_iff` が、元の型判断と変換後の [Typed](UnionExpr.lean) の同値を任意の呼び出し関係について示す。
`cover` は各腕の呼び出しを依存辺に加え、[SCC 分割](UnionSchedule.lean) と型推論に渡す。
`evaluation` が、実行する経路で構築する値と最初に一致する腕を使った参照結果との一致を示す。
[命令生成](UnionCode.lean) では `cover` を消す。条件式とペイロードをその場で評価し、
該当する腕だけを呼ぶので、enum の中間値を格納する命令は要らない。
`Site.nodes` は構築式の重み、腕数の 2 倍、定数 1 の和を
[推論の費用上限](UnionCost.lean) に渡す。これは番号付けとタグの検索費用を含まない。

[Site.prepare](UnionCaseIndex.lean) は、各タグが参照する型引数と最初に一致する腕を配列で引く。
[CaseTable.tabulate](CaseTable.lean) は腕を逆順に登録し、同じタグの最初の腕を残す。
この処理は [実行時にタグを受け取る関数](CaseDynamic.lean) と共通である。
`Ready` は検査した式と変換結果を保持し、依存辺の収集と命令生成で使い回す。
`Ready.typed`、`Ready.runs`、`Ready.size` が、それぞれ型判断、実行結果、式の重みを保証する。

`Site.probe_bound` は検査の成否によらず、1 か所の `case` について次の上限を示す。

| 操作 | 配列の参照または書き込みの回数の上限 |
| --- | ---: |
| 腕の登録と、腕が使う型引数の取得 | 腕数の 2 倍 |
| 網羅性の検査 | 宣言のタグ数 |
| 各構築式が使う型引数と呼び出し先の取得 | 構築箇所数の 2 倍 |

構築箇所数は、条件分岐の両方をたどって数える。親が違って配列を読む前に失敗する場合も、
参照を 1 回と数える。初期化、リストの走査、型推論、実行時間はこの表に含めない。

#### 関数から enum を返して後から分解する

[Returns.Heads.Source.end_to_end](UnionHeadProgram.lean) の入力は、スカラー引数を一つ取る関数群、
タグから型引数への対応表、タグごとの呼び出し先を解決した式である。
関数、束縛、呼び出し、分岐の戻り値に親の注釈は要らない。例えば次の式では、
`produce` から `choose` へ `opt` が伝わり、`stop` の戻り型は `never` のままである。

```yu
my choose b = if b: produce "ok" else: stop 0
my stop x = builtin::abort "stop"
my produce x = just x
choose true
```

- [Source.model](UnionHeadSource.lean) は、式の規則と親を伝えるグラフの制約が同値であることを示す。
  [到達可能性](UnionHeadEvidence.lean) により、構築式などの根拠から有限本の辺をたどれる場合にだけ
  親が決まる。根拠のない相互再帰だけでは決まらない。異なる二つの親が同じ位置に届くことと
  親の推論の失敗が同値である。この断片で各位置に置けるのはスカラーの集合か一つの宣言の値である。
- `complete` は親の最小解のもとで区間の型付けが存在することと、入口表の生成に成功することの同値を示す。
  `principal` は各入口で許される戻り型の全体を特徴付ける。
  `execute` は任意の呼び出し深さで、入口表の実行と[注釈を付ける前の評価](UnionHeadEval.lean)の一致を示す。
  `stable` は番号と本体を固定して宣言番号の列を並べ替えたり重複させたりしても、
  [各入口の有無、結果型、命令列](UnionHeadOrder.lean)が変わらないことを示す。
- 親の推論の[計数](UnionHeadCost.lean)は、初期情報が S 個、辺が E 本なら取り出しが高々
  `S + E` 回となる。位置 i の重みを `⌊log₂(i + 1)⌋ + 1` とし、初期情報の位置、辺の始点、終点の
  重みの総和をそれぞれ A、B、C とすると、索引の構築と伝播で読み書きする木の節点数は
  `2B + 3(A + C)` 以下である。どちらも失敗を含む。
- [output](UnionHeadSize.lean) は入口番号が重複せず、入口数が異なる関数の数の 5 倍以下であることを示す。
  単相化の入力が `int`、`bool`、`str`、`rat`、`float` の五つなので、戻り値の型引数ごとに入口を増やす必要がない。
  関数 i の式の大きさを Nᵢ、結果の列数を Pᵢ とすると、
  表全体の大きさは異なる関数についての総和 `5 × Σᵢ (1 + 3Nᵢ + 6Pᵢ)` 以下となる。
  Nᵢ は `Raw.nodes` で計算し、操作を含むスカラー部分と分岐表の宛先も数える。
  出力では入口の見出し、命令、分岐表の宛先、列の見出し、列に含む基本型をそれぞれ 1 と数える。
  列は見出しと高々五つの基本型からなる。命令列を入口ごとに数え、識別子やリテラルのバイト数は含めない。
  [Rust のテスト](../../crates/yu-core/tests/union_image.rs) は戻り値の型引数を 1 個から 19 個に
  増やしたときも保存後の入口が五つで、共有する本体の命令列が同じであることを検査する。

位置の番号は入力で与える。列の範囲が重ならないように取り、`case` の対象に親の根拠がない場合には
結果の列の直後に対象の親の列を確保する。スカラー式は一つのまとまりとして扱い、
親を決めない異常終了は `Raw.abort` で表す。`case` の腕が戻らないときも、
[requestEmpty_eq](UnionReturnTerm.lean) によりその腕が受け取る値の型を検査する。

親の決定後は `resolved` から [Returns.Module.end_to_end](UnionReturnProgram.lean) を使う。
例えば `result 'ok 'err` なら
`ok` の値は第 1 列、`err` の値は第 2 列に流れる。第 0 列は引数のないタグを受ける腕用の
真偽値である。スカラーだけを返す式では第 0 列がその型を表す。

- [Term.gen_eq](UnionReturnTerm.lean) は型付けと制約の同値を示す。分岐は同じ親の対応する
  列を合流させる。異常終了する枝は戻り型の下界に何も加えない。
- [simultaneous](UnionReturn.lean) は各列の射影を同時に使えることを示す。引数から到達できる
  位置にその引数の型を加えた最小解が、全列で共通の証人になる。
  [projected](UnionReturnInfer.lean) がこの性質を一般化に使う。
- [Module.solution](UnionReturnLaws.lean) は宣言全体の規則と、SCC を順に処理して得た
  呼び出し関係を結ぶ。式の評価順序にかかわらず分岐表の全ての呼び出し先を数える。
- [evaluate_ok](UnionReturnRun.lean) は一度計算した値を束縛し、後でそのタグに対応する腕に
  中身を渡す。生成した[命令列](UnionReturnCode.lean)を[入口表](UnionReturnImage.lean)から
  呼び出すと、値、異常終了、深さ制限による中断のいずれも参照実行と一致する。

`bounded` の単位は制約伝播の作業リストから取り出す項目数である。各 SCC のシード数を S、
禁止条件数を B、辺数を E、関数数を F とすると、各群の上限は
`5 × (S + B + 2E) + F × (1 + E)` となる。列ごとの制約はこれらの数に含む。
親の決定の上限とは別に数える。名前解決、グラフの抽出、SCC の構築、入出力の費用は含まない。
[RunUnion](../RunUnion.lean) の `ReturnCalls` で [Rust の例](../../crates/yu-core/tests/union_returns.rs)
と共通の入力を照合する。`callsAfterStartup` は例ごとに全関数番号を調べる。
公開入口の呼び出しでは元の式と両方の表を実行する。Rust 側では復元前後の結果に加えて、
引数型の合わない呼び出しと非公開の初期化式への呼び出しが拒否されることも調べる。
Rust の構文木から番号や辺を得る変換、腕の関数化、重複した腕を含む表の作成、
命令列の共有と JSON の復号、Rust コードそのものの同値性はこの定理の範囲外である。

#### 型の名前を列挙しない区間推論

[OpenFlow.Variance.principal](UnionOpenVariance.lean) は、解決済みの宣言、呼び出し側の制約、
一般化の対象になる包含グラフ、実引数と戻り値の対応、戻り値への要求を入力とする。
型名は等号を判定できる任意の型でよい。宣言の仮引数を調べるための有限表と、
実引数に現れ得る型の集合を区別する。後者の全列挙は不要である。

- [OpenFlow](UnionOpen.lean) は上限を述語で表す。例えば整数限定なら、届いた値の頭を
  `int` と比較する。後から追加された型にも同じ判定が働く。以前の個別禁止は `embed` で表せる。
- [区間](UnionOpenBounds.lean) は中心と下界列と上界列を持つ。辺も保存する。
  `within` は任意の割り当てについて元の制約との同値を示す。最小解を使って受理を判定しても、
  未知の中心をその下界で固定する必要はない。
- [単引数の構築](UnionOpenLiteral.lean) では、構築位置ごとに割り当てた中心を参照する。
  cast を入れる前の `[1]` は `list(int|?a&any)` で、`singleton_all` は中心が取り得る値の全体を示す。
  `[]` でも外側の頭と中心の参照は残る。別々の構築で同じ頭が出現しても中心を共有しない。
- [内側の値への要求](UnionOpenNamed.lean) は個々の中心をたどる。例えば `Need.app` は
  要素を読み出して要求を調べるための形であり、構築済みの二つの型を比較する規則は別にある。
  [§6.5](../../spec/06-roles.md) の同じ親の同じ仮引数に対する比較には
  [宣言の向きの計算](../Yulang/CommonDeclarationVarianceTable.lean) を使う。
  使われる引数が即時に辿る再帰を通るときは不変となり、実引数の一致を両方向の辺で課す。
  共変・反変なら一方向、未使用なら辺を作らない。各比較の辺は高々二本である。
- [Order.arrow](UnionOpenArrow.lean) は、任意の上下界で
  `(Ua & a → a | La) ≤ (b | Lb → Ub & b)` と、両区間の充足および中心の相互包含が
  同値だと示す。必要なのは union と intersection の順序法則だけである。
  `literal_fixed` は `La = Ub = int`、`Ua = any`、`Lb = never` のとき両中心が
  `int` に決まる例を、任意の型名集合について示す。
- [呼び出し](UnionOpenCall.lean) は全引数に共通の呼び出し側の解を一つとり、
  一般化後の各使用に独立な解を許す。同じ使用の各出力には共通の解が必要になる。
  `principal` は推論が成功して出力が指定した型に収まることと、この判断との同値を示す。

[射影の適用](UnionProjectionScan.lean) は上の五種類用のマスクと[開いた型名の列](UnionOpenApply.lean)
で同じ定理を使う。後者では包含グラフの辺数 E、下界の出現数 S、使用数 R に対して、準備時の
キューからの取り出し回数が高々 (S + R) × (1 + E) となる。型引数の具体化時に訪れるセルの数は
使用ごとの出力列数の和以下である。型名の列の操作、上限の判定、宣言解析、入れ子の要求の検査を
含む全時間の上界はここからは得られない。

対象は解決済みの中心、型名と一引数の適用、包含辺、有限の要求である。中心を参照する値はその参照を
保つ。別の中心を参照する任意の再帰型の同値判定、構築時に遡る cast、構文木からの制約生成、
任意の型名での単相化と VM 実行はこの定理の範囲外である。

#### リストを返す関数と一つの弱型変数

[§4.7](../../spec/04-types.md)、[§6.5](../../spec/06-roles.md)、[§7.2b](../../spec/07-display.md)
に沿って、単引数関数の本体が引数の参照と既知の型の値だけからなるリストの場合を扱う。
[Spine](UnionOpenSpine.lean) は `[]` を**一度具体化した後**の中心を扱う。
`::` は要素を検査し、末尾と結果で同じ実引数を要求する。
`literal_typed` はこの構築の繰り返しと、下界の列、中心、空の上界列で表す区間の同値を示す。

- `[1]` は `1 :: []` である。中心は末尾から残り、下界に `int` が入る。
  表示は `list (int | '_a)` となる。上界に追加の要求はまだない。
- `my f x = [1, x]` で、変換なしの公開型は `'a -> list ('a | int)` となる。
  `function` は引数が一度以上現れる任意の本体について、許されるすべての実引数を
  一つの量化変数で表せることを示す。結果から入力側の変数への代入も構成する。
- `my ys = f v` では、`computed` が後から加わる任意個の要求を同じ一つの中心に課す。
  呼び出しごとの新しい中心は次節の `route` が割り当てる。
- [Builder.originals](UnionOpenList.lean) は変換前の下界と構築位置の型の集合が一致することを示す。
  重複する位置は、変換の検査では一つずつ残す。`[1, x, x]` の三箇所も同じ中心を参照する。

#### 分岐・再帰の中での list の添字

[§3.2](../../spec/03-expressions.md) の list 用 `Index` を選択済みで、要素は評価済みの
連続したスカラー束縛に置ける場合を扱う。入力は開始番号と要素数、添字の式である。
list 自体を返したり、未知の関数に渡したりする表現は含まない。

- [ListSpan.shared_reads](UnionIndexBinding.lean) は、単引数のリスト構築の各位置に
  定数または引数の型が付くとき、全読み出しの型要求を同時に満たす条件を示す。
  読み出し先に各位置から辺を張る制約と、同じ一つの中心で `Spine` が成り立ち、
  その型を各読み出し先へ広げられる条件が同値である。型名の集合に制限はない。
  この段階で構築時の変換が保留されていないことが前提となる。
- [ListSpan.get_exact](UnionIndex.lean) は位置の加算による取得が整数添字の定義と一致することを示す。
  [indexed_code](UnionIndexBinding.lean) はリストを順に評価してから添字を読む評価と、
  連続した束縛に値を保存して添字命令で選ぶ実行を結ぶ。`observed` は失敗も含めた結果を
  [Fatal.index](Fatal.lean) に接続する。
- 既存の `Expr` と `Code` に添字を加えた。`generate_exact`、`eval_safe`、
  特殊化、同一本体の共有、命令列の保存と復元、`Returns.Heads.Source.end_to_end` の対象に含む。
  この VM のスカラーは整数、有理数、浮動小数点数、文字列、真偽値を扱う。計算量の式では一つの読み出しにつき
  参照するスロット数も `Expr.nodes` に加える。生成する添字命令は一つである。

#### 参照の順序と空リストの捕捉

[§2](../../spec/02-declarations.md) の初期化では、計算する束縛だけが評価順の制限を受ける。
`my e x = []` では `my xs = e 1` を評価する前に別の関数から `xs` を読むことはできない。
スロットに保存する要素がなくても依存関係は残る。

- [Initialization.ordered_iff](Initialization.lean) は任意の
  [EvaluationOrder.Program](../Yulang/EvaluationOrder.lean) と文の列について、
  実行可能な検査の成功と宣言的な `Ordered` の同値を示す。`agrees` は従来の検査と
  真偽値が等しいことを示す。対象は名前解決後の直接の依存で、関数を値として渡す場合も
  既存の規則でたどる。呼び出し先が不明な場合のモジュール全体への拡張は含まない。
- `schedule` は検査する位置だけを昇順に並べる。ある位置で訪れた頂点は、
  その頂点から到達可能な依存先も含めて検査を終えるため、それ以降の位置で再利用できる。
  `at_site` がこの不変条件を示す。重複した辺や相互再帰があってもよい。
- `cost` は `check` が作業リストから取り出す回数を、全検査位置からの直接の参照数と
  全頂点の隣接リスト長の総和の和で抑える。ソートやグラフ構築、Lean のリストの
  所属判定の時間は含まない。Rust はソース順に参照を記録し、訪問済みの判定に配列を使う。
  [RunUnion](../RunUnion.lean) は関数三つと計算する束縛二つの全順列で
  依存の判定を照合し、成功時は生成した命令列からの呼び出しと実行も比較する。

#### 初期化済みの値を使う再帰関数

[UnionCapture](UnionCapture.lean) は、名前解決後の単項関数群に、計算する束縛の
初期化式を非公開の入口として加える。対象は `UnionFlow.Module` のスカラー値である。
読み出し `get` の型制約は、その入口に同じ引数 `false` を渡す呼び出しで表す。
この符号化では各束縛に使う入口は一つで、異なる呼び出し元が同じ結果型を参照する。

- [Capture.checked](UnionCaptureOrder.lean) は、各初期化式から依存辺を一つ以上たどって
  自分自身や後続の初期化式に届かず、入口が重複しない条件と検査の一致を示す。
  `cost` は全段で探索済みの頂点を共有したときの取り出し回数を、初期化式の直接参照数の合計と
  モジュールの辺数の和で抑える。隣接先やリスト内の検索は別費用である。
- `Capture.complete` は入口の順序、すべての初期化式と本体の型付け、要求結果型の条件を
  `prepare` が保存形式と要求を満たす結果型を返すことに対応付ける。
- `startUp` は各初期化式を順に一度だけ実行し、成功した値を保存する。未使用の式による
  異常終了や深さ制限での停止も引き継ぐ。元の評価規則は未初期化の読み出しで行き詰まる。
  `ready_source` はこの場合が起こらないこと、`end_to_end` は任意の深さで保存形式から
  復元した実行との一致と結果の型安全性を示す。`load_cell` により、保存済みの値を読む
  命令対は継続やスタックによらず一つの読み出しに置き換えられる。
  構文木からこの形式への変換、任意のクロージャや可変の捕捉変数は範囲外である。

#### モジュール内のタグ付きの値を捕捉する関数

```yulang
my down n = if n == 0: get y else: down (n - 1)
my get v = case v: nil -> 0, just x -> x + x
my a = if true: just 21 else: nil
my y = a
down 1
```

`down` が再帰先で使う `y` は `a` の初期化後に束縛される。上の例は `int` を返し、
呼び出し深さ 3 では上限に達し、4 で 42 を返す。条件を `false` にすると 0 を返す。

[Returns.Cells.end_to_end](UnionReturnStartup.lean) の入力は
[親を注釈しない式](UnionHeadSource.lean) と初期化順に並べた宣言番号である。
[専用の入口](UnionReturnPrivate.lean) への参照はダミー引数 `false` を付けて表す。
この引数の型は保存する値の型に依存しない。分岐表は公開関数のみを指す。

- `complete` は初期化順、上の参照規則、各初期化式と主入口の型付けを同時に満たすことと、
  要求する親と型引数の範囲でプログラムが生成できることの同値を示す。
  生成後は各公開入口と初期化用の真偽値の入口について `principal` が成り立つ。
- [ready_source](UnionReturnCells.lean) は各初期化式の処理中に間接参照を含めて
  未初期化の値を読まないことを示す。`dispatch_cell` は保存したタグに対応する腕への
  中身の引き渡しを扱う。`executes` はどの公開入口から開始しても、任意の深さで
  初期化を含む実行結果が一致し、正常時はその入口の各列の型を守ることを示す。
- 費用の上限は親の伝播、初期化順の検査、区間の伝播の作業リストと出力サイズについて示す。
  宣言の検索や SCC 分解を含む総時間、後述するリスト用の範囲との組み合わせ、Rust の命令列への
  変換は未証明である。[照合](../RunUnion.lean) では宣言順を変えた上の例も実行する。

#### モジュール内のリストを捕捉する関数

```yulang
my read i = ys[i]
my xs = [7, "second"]
my ys = xs
my v = read 0
v
```

[Captured.verified](UnionCapturedProgram.lean) の入力は名前解決済みの関数本体、
初期化式と読み出し範囲である。番号は本体を含む関数、初期化式、リストの順に並べる。
上の例では `xs` と `ys` が同じ範囲を指す。添字 0 の値は 7 で、型は `int | str` である。

- [IndexRule](UnionCapturedList.lean) は全要素を含む最小の下界を指定する。
  `shared` は、別名を含むすべての読み出しに一つの不変な型引数が存在する条件を示す。
  下界をそのまま点注釈にはしない。対象は暗黙の変換なしの読み出しに限る。
- 推論では一つの範囲に一つの宣言を追加する。`isolated` はその宣言が再帰成分の
  他の関数と一緒にならないことを初期化順から導く。`reader_exact` は
  入力が整数の部分型で、各要素の型が結果型に収まる条件との同値を示す。
- [typing_exact](UnionCapturedImage.lean) は通常の関数の規則と `IndexRule` を同時に満たす
  一つの型付け関係の存在を、生成の成功と返却型の包含に対応付ける。
  推論専用の宣言の本体と入口は保存しない。保存するのは各範囲の先頭と長さ、
  通常の関数と初期化式の共有命令列、型別の返却型と呼び出し先である。
- [list_read](UnionCapturedRun.lean) は保存済みの要素を並べてから読む評価と、
  範囲を検査して一つの位置だけを調べる実行を比較する。`startup` は初期化順と
  任意の再帰深さについて両者の一致を示す。範囲外の異常終了と初期化中の停止を含む。
  Lean の永続添字の探索段数は `read_bound` で抑える。
- `measured` が数えるのは初期化順の検査と型制約の伝播の作業リストからの取り出し回数である。
  `reader_cost` は各範囲の推論専用の成分について、要素数を n として 56n + 85 回以下を示す。
  利用側の費用、グラフ構築や SCC 分解、リスト内検索、値の複製はこの個別の上限に含まない。
  リストを引数や戻り値として受け渡す一般の型付け、CST からの変換、Rust の実装自体は未証明である。

#### 読み出しと型注釈

[UnionAnnotation](UnionAnnotation.lean) は暗黙の変換を使わない場合を扱う。
`my zs = xs` の前後で `xs` を読み、その後に `my ys: list int = zs` と書いても、
構築は一度で、全読み出しが同じ型引数を使う。要素がすべて `never` でも注釈があれば
読み出しの公開型は `int` である。要素の評価による異常終了や範囲外の失敗は残る。

- `file_iff` は空リストの独立な実体化を済ませた束縛列、各要素の型、各構築への
  読み出し要求を入力とする。別名の解決と `Weak.targets` が成功して構築位置と
  読み出し位置の制約が満たされることと、宣言的な名前解決の下で各構築に一つの型引数を
  割り当てられることが同値になる。未使用の束縛も調べる。型名の集合は任意で、
  注釈は単一の型名か `never` を指定する。`least` は未指定の下界を使う解の最小性を示す。
- `Expr.ascribe` は [§4.2](../../spec/04-types.md) の包含検査と公開型を分ける。
  内部の型集合は表面の注釈構文を拡張しない。`allocation_iff` は注釈を各要素に
  付けた式が生成するグラフのモデルを、元の式の型付けと公開型を介する制約で特徴付ける。
  空なら要素の束縛がないため読み出しに注釈を付ける。`indexed_as_code` はこの両方で
  元のリストの評価と生成コードの実行が一致することを示す。注釈は命令を増やさず、
  単相化には実際の引数から絞った型を引き続き使える。
- 束縛列への変換と要素・読み出しの型を再帰群の式から取り出す処理は、
  `file_iff` の外にある。CST から実行までの一つの完全性定理ではない。

#### 空リストの一般化から計算済みのリストの実行まで

[Weak.end_to_end](WeakProgram.lean) は単引数関数の呼び出しを本体、呼び出し位置、引数の型に
解決した後の宣言列を入力とする。扱うのはリストの構築と参照、具体的な要素型の注釈、結果の名前。

1. [WeakLet](WeakLet.lean) の `nil_universal` では、裸の `my e = []` を任意の型の列に具体化できる。
   `my a: list int = e` と `my b: list str = e` はともに通る。`::` の適用や関数呼び出しは計算であり、
   結果が空でも同じ計算の型引数は共有する（`restricted`）。未使用の一般化した空リストには命令を出さない。
2. [WeakRoute](WeakRoute.lean) と [WeakShape](WeakShape.lean) が計算に連番を割り当てる。
   名前を隠す前に右辺を解決する。計算済みの値の別名には元の番号を渡す。
   [WeakTargets](WeakTargets.lean) の `stable` は、同じ具体型の要求を繰り返す場合も含め、要求の集合が
   等しければ順序によらず同じ部分写像が得られることを示す。相反する要求には解がない。
3. [WeakCompile](WeakCompile.lean) と `program_exact` は受理と型付け判断の同値を示す。
   名前解決と要求収集の二つの trie には、添字のビット長に応じた訪問節点数の上界がある。
   出力量は具体化後の構築数とその要素数の和。型の比較、cast の探索、関数本体の展開などを含む
   推論全体の時間上界はこの主張に含まれない。
4. [WeakRun](WeakRun.lean) は構築順に元の位置で読み込みと変換を行う意味論と、命令列の結果が
   異常終了も含めて等しいことを示す。[WeakSafe](WeakSafe.lean) は各読み込みが元の型を持ち、
   許可された変換が成功時に目的型を返すなら、正常終了時に結果が存在して各要素が型を満たすことを示す。
   変換本体の正しさ、CST からの変換、任意の関数の型推論はこの定理の範囲外となる。

#### 構築位置で保留した変換を適用する

[Boundary.principal](UnionOpenBoundary.lean) は [§6.5](../../spec/06-roles.md) の不変引数について、
[既存の構築位置の検査](../Yulang/NominalConstructions.lean) を呼び出し側の区間に接続する。
入力は構築位置とタグ、各要素の位置と型、宣言の引数ごとの中心、後から確定した期待型、
既知の型に対する互換性判定と可視の cast 規則である。弱い中心の同定と期待型の決定は入力側で行う。

`my xs = [1]` に対して後から `list user_id` が必要になったとする。
`int → user_id` の変換が使えれば、元の `1` に検査位置を記録して、中心に `user_id` を渡す。
既に構築した値に要素ごとの変換は付けない。期待型が未決のままファイル末尾に来た場合は、
各位置をそのまま保ち、同じ引数の元の型だけを下界へ渡す。空の列だけから具体型を決めない。
同じ検査は不変引数を持つ struct と enum の構築にも適用する。

定理は生成した計画の型付けと、変換後の引数を使う呼び出しの型判断を同時に扱う。
変換本体の実行、可視規則の収集、型の正規化、未解決の role 制約の終了時検査は含まない。
有限の経路判定は [FiniteReachability](../Yulang/FiniteReachability.lean) の探索を使う。
`reference` は全モデルを調べる旧判定との一致を示す。`work` の上界は取り出し回数に限る。

#### enum 引数の型を呼び出しごとに選ぶ

[Returns.Consumer.Definition.end_to_end](UnionConsumerProgram.lean) は `case` で引数を分解する関数を扱う。
各腕の本体を含む単引数関数群、親の番号、タグから腕の関数番号への表、後続の重複する腕が入力である。
`compiled` から `Heads.Source.end_to_end` の保証を同じ入口表について使える。

```yu
my get v = case v: nil -> 0, just x -> x
get
```

この場合、`opt int`、`opt str`、`opt never` に対して戻り型はそれぞれ
`int`、`int | str`、`int` になる。最後の例でも定数の下界が残る。
`result 'a 'b` のように複数の型引数を持つ値では、タグに対応する型引数を選ぶ。
同じ型引数を運ぶタグは[同じ入力の列](UnionConsumerRows.lean)を使う。

1. [Supports](UnionConsumerSource.lean) は、全ての再帰群について共通の解を一つ取り、
   各腕がその入力の列を受け取り、指定した戻り型に収まることを求める。
   SCC 内の単相制約を解いた後で、公開する関数を呼び出しごとに具体化する。
2. [prepare](UnionConsumerPlan.lean) は各腕の上界、下界、入力を戻り値に含めるかを
   [有限のマスク](UnionConsumerMask.lean)に固定する。後続の重複する腕も検査する。
   戻らない腕にも引数の制約があり、出力が空であることを検査する。
3. `Library.link` で一度読み込み、異なる型引数で `Linked.bind` を呼べる。
   `complete` は具体化できることと戻り型が存在することの同値、
   `principal` は許される戻り型が推論結果の上位型全体であることを示す。
   `stable` は宣言番号の列を並べ替えてもこの関係が変わらないことを示す。
4. [execute](UnionConsumerRun.lean) は親・タグ・引数の有無・中身の型が不正な呼び出しを拒否し、
   正しい入力では先頭の腕を選び、任意の深さで元の評価と一致することを示す。

腕数を T、戻り値の列数を P とすると、保存するマスクの組は高々 T × P 個となる。
[具体化](UnionConsumerApply.lean) は各組を高々一度訪れる。出力先 j がある組ごとに、
索引で読み書きする木の節点数は合計 `2 × (⌊log₂(j + 1)⌋ + 1)` 以下である。
この上限は事前の推論、読み込み、腕の実行を含まない。

#### 呼び出し側で操作と継続を処理する

[UnionTail](UnionTail.lean) の入力は、通常の関数と、呼び出し側で処理する計算を返す関数を含む。
呼び出し側で処理するまとまりごとに入口の番号を一つ与える。
例えば `my check n = (walk n) == 0` で `walk` が操作を要求するとき、ゼロとの比較は継続に入る。
[§5.2–3](../../spec/05-effects.md) の浅い handler が `k 7` を呼べば比較結果は `false`、
再開せずに `8` を返せば比較を通らず `8` が結果になる。

`Frame` はゼロとの比較、後続の計算、case、handler を表す。各呼び出し辺は、
戻ったときに実行するフレームの番号列 `post` を持つ。入口の保存列は空であり、
呼び出し先の保存列が `post ++ 呼び出し元の保存列` に一致することを検査する。
[cycle_tail](UnionTail.lean) は、呼び出し先から元に戻れる辺では `post` が空になることを示す。

[termination](UnionFrameBound.lean) は、保存列をまだ割り当てていないグラフでも使える。
入口から空の保存列で出発し、辺を通るたびに `post` を先頭に足す。到達する関数と保存列の組が
有限であるための必要十分条件は、入口から到達できる各閉路の全ての辺で `post` が空となることである。
閉路で一つでもフレームが増えれば、周回を繰り返して任意の長さ以上の保存列を作れる。
逆にフレームを増やす辺から元の関数へ戻れなければ、その関数で再度フレームを増やすことはない。
`stack_bound` は保存列の長さを、入口から到達できる全関数の各辺の `post` の長さの合計で抑える。
この判定は静的な呼び出し辺を使う。実行時の分岐がどこを通るかや、実行自体が停止するかは判定しない。

統合定理の `expansion` と `saved` がこの同値と上限を与える。さらにコンパイルに成功すると、
`contexts` により、各入口で探索が列挙する関数と割り当て済みの保存列の組は、
空の保存列から到達できる組とちょうど一致する。

入口から全ての呼び出しをたどり、[到達可能な各末尾](UnionTailResolve.lean) に
継続を付けた後の値の型と行を合わせてから、各 dot を一度解決する。
そのため、選択時の候補は実行時の分岐や再帰の深さで変わらない。

[統合定理](UnionTailProgram.lean) の `stable` は、番号と定義を固定し、method 選択の前に
宣言番号の列を並べ替えたり、同じ番号を重複させたりした場合を扱う。探索では各番号の
呼び出し辺を一度だけ登録する。[choices_eq](UnionTailResolve.lean) は入口ごとに選ぶ handler 列が
一致することを示す。選択が失敗する場合も含めてコンパイルの成否が一致し、各入口を読み戻すと
型と命令列が一致する。保存形式での並び順は変わり得る。

`scopedVisits` は、文脈の検査を通った入力に対して、全入口の探索で作業リストから取り出す回数を
合計で `R + E` 以下に抑える。`R` は異なる文脈の入口数、`E` は文脈別に番号を割り当てた後の
計算を受け渡す辺数である。各入口がたどれる辺の集合が互いに交わらないことを使う。
隣接辺の検索、重複の除去、handler の推論や実行の時間は含めない。

[変換](UnionTailCompile.lean) は選んだ handler を各末尾に配置し、関数の呼び出し辺を保存する。
[元の型判断](UnionTailTyping.lean) と変換後の型判断が一致する。
[参照実行](UnionTailRun.lean) では呼び出しから戻るたびに保留中の計算へその場の `post` を付け、
入口で初めて実行する。生成時に保存列を用いて各末尾へ移した場合との一致を `simulation` で示す。
各深さでこの結果と変換後の実行が一致する。単相化と読み戻しの保証は同じ `Specialize.end_to_end`
から得られる。命令数の基準は選択した handler を配置した後の大きさである。

この証明は文脈別の関数番号とフレーム表を与えた入力から始まる。ソースからの番号割り当て、
通常の関数の局所変数を捕捉する継続、再帰ごとに長くなる保存列の実行は含まない。

#### 再帰群の式に閉じた handler を組み込む

[Method.Source](EffectMethodChain.lean) は [case と浅い handler の式](EffectCaseSyntax.lean) に、
一引数で `catch` を設置する act の method を重ねる。各段で式から推論した値の集合を用いて
所有型の候補を調べ、role の後に、現在位置で捕捉可能な出現の親を調べる。複数の親が該当すれば
曖昧となる。先の段で選ばれた field や role の実行は対象外であり、act への再選択は行わない。
`explicit_call` は選択した定義を明示的に適用した場合と展開結果が一致することを示す。
次の段には、処理した操作を差し引き、腕と再開の effect を合わせた行を渡す。

[Action.prepare](UnionAction.lean) はこの展開結果を保存する。
[局所式中のメソッド列](UnionLocalMethod.lean) は `Tail.action` で未解決のまま渡せる。
`local_iff` は許される型、`local_closed` は受理の必要十分条件を示す。
`local_emits` により、同じ一つの計算を呼び出し側で処理した場合と命令と実行結果が一致する。
この入力は [タグの引数や初期化式](UnionHeadEffects.lean) にも置ける。`Action.Admits` は、展開の型判断、
空の残余行、整数・真偽値の結果に対する上界を要求する。`addAction_eq` はこれが
[再帰群の制約](UnionExpr.lean)と同値であることを示す。引数や局所変数を自由変数に持つ
handler、handler 内からの再帰関数の呼び出し、再帰を経由する method の再選択は含まない。

呼び出しの深さと、各 handler 計算のステップ数の制限は独立である。基準となる式評価は
handler 部分に [Machine.run](EffectMachine.lean) を使い、保存したプログラムは
[分割スタック](EffectStackRun.lean)を使う。`Payload.execution` は同じ制限での一致を、
`Action.safe` は時間切れを含めた型安全性を、`Action.reaches` は十分なステップ数を取れば
式の意味論が与える結果に到達することを示す。`Action.emitted_nodes` は展開後の節点数と
handler 命令・腕の総数が一致することを示す。展開前のソースに対する大きさの上限や、
handler 自体の推論時間は再帰群の制約伝播回数の上限に含まれない。

#### 入れ子になった単引数の呼び出し

[ScalarCalls](ScalarCalls.lean) は名前解決後の呼び出し側を扱う。`my x = f (g x)` なら
右辺の `x` を読み、`g` の結果を束縛先に置き、同じ場所を読み書きして `f` を呼ぶ。
`Flow` は各呼び出しの入力型と一つ前の出力型が合うことを要求する。`exact` は中間結果を
同じ場所に上書きしても、可能な出力型が変わらないことを示す。

[principal](ScalarCallsCompile.lean) は外側の型変数の任意の割り当てと結果型に対し、
再帰関数群の宣言的な `Valid`、各適用の `Accepts`、呼び出し側の型付けが、解決計画と
署名列を介した一括検査に一致することを示す。`complete` は型付けの存在と単相コードの
生成成功が同値であることを示す。`generated` は生成したコードの出力型が実際に
型付けできることを示す。[execute](ScalarCallsRun.lean) は解決計画と評価深さを任意に取り、
元の入れ子の呼び出しとリンク後の結果が深さ切れも含めて等しく、型で行き詰まらないことを示す。

[費用](ScalarCallsCost.lean) では、各式の基底となる項の節点数、適用数、束縛先一つを
合計した数を N、適用数を C とする。型変数の捕捉がない場合、関数群の推論成功後の
二回の走査で訪れる節点は 4N + 2 以下、署名の検査は 12C 以下となる。事前の署名の
問い合わせは異なる呼び出し先一つにつき四回以下である。解析、名前解決、各問い合わせの
内部の求解や実行時間は数えていない。

[ScalarCallsImage](ScalarCallsImage.lean) は、有限の初期値、呼び出し側の命令、
関数群の単相コードと入口列、出力型を一緒に保存する。`recover` は各入口の種類から
型推論で選んだ署名列を復元できることを示す。`File.load` は復元した署名と
呼び出し側の型および出力型を照合する。`complete_file` は保存可能なコードを返す条件と
型付けの存在が同値であることを示す。`load_emitted` は生成したコードのラベルが全て
解決でき、読み戻した呼び出し側の実行が元の結果を保存することを示す。
任意に変更した関数本体の安全性、JSON の処理、パーサから名前解決までの変換は含まない。

#### 型変数を捕捉しない関数群の二回の走査

関数群の `captured` が空であれば、[Independent.permits_exact](ScalarIndependent.lean)
を使って、呼び出し先ごとに得た署名の表だけで推論できる。呼び出し側が外から受け取る値は
整数・真偽値のいずれでもよい。関数ごとに同じ入力型で複数の出力型が残る場合も含む。

1. [backward](ScalarBackward.lean) は末尾から各変数に必要な型を集める。
   [Needs](ScalarNeeds.lean) は整数と真偽値を許すかをそれぞれ記録する。どちらでもよい場合も、
   変数の読み出しには定義が必要である。各呼び出しで後続が許す出力型を記録し、
   それを返せる署名から入力型を求める。局所束縛の本体では同名の外側の要求を隠す。
2. [forward](ScalarForward.lean) は先頭から引数型を確かめ、記録した出力型を返せる最初の署名を選ぶ。
   [first_fits](ScalarFirst.lean) により、ある時点の環境が残りの要求を満たすことと、
   そこから完成できる署名列の存在が同値になる。従って先の選択をやり直す必要がない。
   [fastChoice_eq](ScalarTwoPass.lean) は従来の探索で最初に成功する署名列・戻り値型と一致し、
   拒否も一致することを示す。

[fast_bound](ScalarTwoPassCost.lean) では、式と文の節点数を N、呼び出し回数を C、
異なる呼び出し先の数を K とすると、二回の走査で訪問する節点は最大 2N、
候補署名の検査は最大 12C、表の作成に使う単独の問い合わせは最大 4K 件となる。
候補は各呼び出しで後ろ向きに二つの入力型について各四通り、前向きに四通りを計上する。
変数表の読み書きは基本操作とし、問い合わせごとの求解時間、SCC の推論、コード生成を含めない。

#### 直接検査から実行まで

[direct](ScalarImage.lean) は再帰関数の定義群、捕捉した値、上のスカラーの呼び出し側を受け取る。
関数群の推論で得た同じ結果から、型検査にはスキームを、単相化には method の選択計画を使う。
出力にはコードと呼び出し側のほか、戻り値型と外側の型変数の証人が含まれる。
`direct_eq` はそれらを除いたプログラムが従来の `compile` の出力と等しいことを示す。
`direct_rejected` はコンパイルの失敗と、[ソースの型判断](EffectLinkRecSource.lean) を満たす
割り当て、モデル、結果型、行が存在しないことの同値を示す。

[ScalarProgram.run](ScalarExecute.lean) は各呼び出しを出現順の入口で実行する。
呼び出しごとに同じ深さの上限を渡し、途中で深さを使い切ると呼び出し側もその時点で終了する。
`direct_witness` は出力の型と証人に対応する推論結果の存在を示す。
`direct_execution` はどの推論結果を使ったソースの評価とも全ての深さで一致することを示す。
`direct_safe` により、コンパイルに成功したなら任意の深さで、返る値は推論した型を持つか、
評価が深さ切れで終わる。`stuck` は起きない。再帰関数そのものの停止性は仮定も保証もしない。

[fast](ScalarFast.lean) は二回の走査で候補を一つ求め、型変数の捕捉が空なら外側の代入には
すべて any を選ぶ。捕捉があるときも、単独で成立しない署名はどの解にも含まれないので、
候補がなければ拒否できる。[validateFirst_eq](ScalarCandidate.lean) は、最初の候補の
共通の代入を一度求め、その検査で失敗したときだけ従来の探索に戻る方法で、
署名列、出力型、証人が一致することを示す。この再探索には二回の走査の上限は適用できない。

[Compact.compile](ScalarCompact.lean) は [単独の署名や探索途中の検査](ScalarCompactRoute.lean)
に `Exports.feasible` を使い、捕捉変数の解は `Pair.prepare` が返す表を環境に保持する。
`compile_eq` は任意の再帰関数群、ストア、スカラーの呼び出し側について、失敗と、
成功時のプログラム全体が `fast` と一致することを示す。解を選ぶ順序も変えない。
再帰関数群自体の解決は従来の `resolve` を共有する。
`fast_eq` と `fast_program` は
出力の型と生成するプログラムの一致を示す。`fast_witness` は選んだ代入が先頭の解に使えることを、
`fast_rejected`、`fast_execution`、`fast_safe` は拒否の同値、ソースとの実行結果の一致、
実行時の型の保証をそれぞれ示す。

### 入口ごとの型と共有する機械語の本体

[Native.build](NativeExports.lean) は再帰群と要求する入口の列を受け取る。
`complete` は、同じ method 選択と捕捉変数への代入で全入口を型付けできることと、
コード生成成功の同値を示す。署名ごとに整数と真偽値の変換は違っても、内部表現は整数一語である。
`sharing` は入口数が要求数に等しく、コード表が宣言名を過不足なく一度ずつ持ち、
同じ宣言に対する入口は再配置後も同じ本体を参照することを示す。
これはスカラーの呼出規約についての結果であり、表現の異なる任意の型への拡張は含まない。

[Native.jump](NativeLoop.lean) は同じ群の末尾呼び出しを直接の分岐でたどる。
二つの呼び出しをつなぐときは [attempt](NativeDrive.lean) が後続の番号と残りの深さを保存する。
入力、定数、減算結果が符号付き 64 ビットを外れた場合だけでなく、表にない番号を読んだ場合も、
純粋な入口の最初から任意精度版で実行できる。`invoke_exact` はこの再実行を含めて全ての深さで
[再配置後の実行](MonoDense.lean) と一致することを示す。`source` と `safe` は
`Compact.compile` が出力した呼び出し側全体について、ソース評価との一致と型の保証を与える。
ここで証明したのは機械語生成の前にある実行モデルである。実際の命令選択や ABI は含まない。

### 式からの行推論と SCC 一般化直前の検査

[Source](EffectSource.lean) は名前と値の形を解決した式で、境界番号、変換、出力行を含まない。
入力注釈の省略、列挙、glob から許可を読み、高階の引数や計算を受ける束縛に保護と解除の対を置く。
適用は両辺の形から呼び出し方を決める。lower_exact はこの断片の適用の形が全て合うことと
変換成功の同値を示す。注釈のない任意の式から値の形を発見する定理ではない。

- [Plan](EffectPlan.lean) と [関数・適用・handler](EffectLambda.lean) は、同じ構文の翻訳と
  行の計算を合わせて構成する。[Abstract](EffectSummary.lean) は入力の推論結果を受けて
  出力行と返り値の情報を計算する関数を持つ。ペアに格納した関数、その場で評価しない引数、
  元の行を持つ shallow な継続も扱う。handler の結果は通常終了と arm の両方を含む上界である。
- [Source.inferred と checked_execution](EffectInference.lean) は閉じた式について、
  変換後の実行が推論した行の上界を守り、返り値も潜在する行の条件を満たすことを示す。
  check はさらに、指定された署名の使用方向と arm ごとの型要求に共通の解を求める。
  型要求の充足と要求木の上界の両方を示す。型要求自体を arm の本体から抽出する処理や、
  自然数で表した payload と異種の実行時型の対応は含まない。
- [Block.finish](EffectBlock.lean) は局所の式、他のメンバーの行をそのまま伝える呼び出し、
  未確定の行変数からなるブロックを受け取る。[snapshot_exact](EffectPropagation.lean) は
  伝播結果の各項目が全モデルで強制されることとの同値を示す。T3 は具体的で重みゼロの親を観測する。
  [order_independent と later_tail](EffectSnapshot.lean) は、名前を保った収集順の変更で判定が
  変わらず、受理後の具体化で許可外の親が見えたなら、その親は行変数から来たことを示す。

ブロックは一つの binding または SCC として与える。再帰辺ごとに保護や減算を追加する行の求解、
一般化済みの辞書やユーザー定義 cast との優先順位、再帰するプログラム全体の実行は対象外である。
この検査の入力は Lean で表した断片であり、Rust の parser からの変換は扱っていない。

### effect 行からの method 選択

[§5.8a](../../spec/05-effects.md) と [§6.4](../../spec/06-roles.md) の確定時の探索を扱う。
[Dot.parents](EffectMethodRow.lean) は親ごとの slot を検査する。処理済みの親が
`support` に残っていても、その位置と同じ重みを持つ出現がなければ候補に入らない。
`after_arm` は処理した operation 以外の出現と、部分的な arm が残す要求を特徴付ける。
`hidden_parent` は保護された一つの要求だけでは候補を作れないことを示す。

[Site.choices](EffectMethodSelect.lean) は既知の receiver に対する field・型の method の一致、
可視 role、捕捉できる親の順で探す。値の型が未知なら最初の段を飛ばし、全段に候補がなければ
field 制約を残す。同じ親の重複を除くときも、異なる親が同じ宣言番号を指す場合は区別する。
[resolve_exact](EffectMethodExact.lean) は独立な適格性の条件から、候補なし、一意、曖昧の
三つをそれぞれ必要十分に特徴付ける。`finish_exact` は呼び出し辺が確定した再帰ブロックの
最小解で具体的に見える親を使う。後続の代入で初めて決まる tail は含めない。

[Site.call](EffectMethodCall.lean) は閉じた `Source` の式と、解決済みの宣言本体の表を受け取る。
`call_exact` は一意な effect method の選択と明示的な関数適用が同じ `Plan` を返す条件を示す。
`execution` でその計算に推論した行が実行の上界になる。
[work_bound](EffectMethodWork.lean) は測定版と選択結果が一致し、位置の比較で調べる座標が
境界数と残存出現数の積以下、宣言表の参照回数が可視 role 数と親の slot 数の和以下であることを示す。

### 再帰中の effect method の固定と一般化

[Feedback.run](EffectMethodWave.lean) は [§5.8b](../../spec/05-effects.md) の各回で
現在の行の最小解を求め、その時点で一意に決まる effect method をまとめて選ぶ。
選択先の結果の行を呼び出し元へ伝える。receiver の行は探索に使い、
そのまま外側へ伝えるかは入力の行制約に従う。未選択の呼び出しを先に加えることはない。
[history](EffectMethodGround.lean) は選択した各参照に対し、その回より前の呼び出しだけで
一意になった根拠を与える。後で別の親が届いても、既に選んだ参照を再検査しない。

[reordered](EffectMethodOrder.lean) は宣言と探索箇所の並べ替えについて、重複を含む選択と残りの箇所、
進行した回数、最終行の要素、注釈検査、残った箇所への回答が一致することを示す。
進行する回数は元の箇所数以下である。この上限は行の閉包を計算する時間を含まない。

[Feedback.publish](EffectMethodScc.lean) の対象は全箇所が effect method に解決する一引数の断片である。
producer と選択先への呼び出しを区間制約のプログラムに加え、合流後の SCC で型を検査する。
`unchanged` は未決の呼び出し元を含まない既存の検証済みキャッシュの保存、
`principal` と `solve_exact` は最終行の注釈検査と区間の型判断を合わせた要求の解を扱う。
先行する段の一致、宣言表、可視な行の伝播辺と値の型制約は入力である。
これらを同じソースから作ること、先行する段の再推論、残った role・field 制約の解決、
一般の handler の単相化はこの定理に含まれない。

## 一つの dot を持つ関数値の let 多相

[Qualified.lean](Qualified.lean) は [role §6.2–6.4](../../spec/06-roles.md) の
定義時の選択と呼び出し時の証拠を分けて検査する。対象は非再帰の一引数関数
`f(x) = r.k` 一つと、その任意有限個の具体化。r は引数、単一フィールドの record 構築、
局所的な値束縛からなる。局所束縛の本体から参照できる変数は直近の一つに限る。

- lower_exact は、局所束縛を展開して得た形に任意の入力を代入すると、元の式から計算した型に一致することを示す。
  この断片には循環も未解決の途中の dot もない。
- selection_exact は、全入力で k が見えるなら field、全入力で引数そのものを返すなら
  定義側に見える role の種類数に従うという判断との同値を示す。0 種なら field 要求を残し、
  1 種なら role を固定し、2 種以上なら曖昧となる。既知の record が別のラベルを持つ場合は
  対象外であり、generalize の none から Yulang での拒否は導けない。
- field は既存の synth で構造的なスキームを生成する。role は引数を暗黙の一つの型変数とし、
  role ID と宣言済みの結果型を保持する。追加引数のない、結果が固定の基底型である method に限る。
  呼び出しごとに閉じた Input と、その場で見える適合済み impl ID の一覧を与える。
  unique_exact は同じ ID の重複を許し、異なる ID があれば選ばないことを示す。
- instance_exact は具体化した結果型と証拠を検査する。let_exact は任意の定義側スコープ、
  receiver、名前、呼び出し列、結果列について、inferLet がその列を返すことと、
  一つの解釈を選び全呼び出しがその解釈で型と証拠を持つことの同値を示す。空列でも定義は検査する。

例えば `f(x) = x.size` が Size に決まると、size フィールドを持つ引数にも Size の証拠が要る。
一方、定義内で `{size: x}` を束縛してその size を読む場合は、同名の role が複数見えても x の型を返す。
一般の Raw への let の組み込み、環境変数の共有、SCC の反復、union、impl head の照合、
入れ子の where、関連型の等式、制約付き主型の一般定理は未検証。

## 名目型に紐づく method

[Companion.lean](Companion.lean) は [型 §4.4](../../spec/04-types.md) と
[role §6.4](../../spec/06-roles.md) にある `with:` の選択順を扱う。
対象は `f(x) = C(x).k` の形。名目型 C は一つの値を格納し、構築式から宣言 ID が分かる。
構造が同じでも別の ID なら検索先が異なる。構築式のない従来の receiver は Qualified に渡す。

World.member は宣言 ID と名前で引く可視メンバー表である。同一宣言内の field と method の名前は
互いに異なる場合に限る。field 参照は変数 0 に変換済みとし、method 本体はその格納値を
変数 0 で参照する Raw 式とする。例えば `box(x).get` が格納値を返す場合、本体は
`.var 0`、格納値の value を読む場合は `.get (.var 0) "value"` となる。

- method_principal は本体をラムダにして inferRaw が推論したスキームの全インスタンスと、
  そのラムダの型付けの一致を示す。内部の関数型の入力は格納値の型である。
- priority はメンバーがあればその結果に固定する。型検査失敗時も role の再検索はない。
  fallback_exact はメンバーがない場合の成功と、唯一の role および各呼び出しの証拠の存在との同値を示す。
- let_principal はメンバーがある場合の任意の呼び出し列と要求型列について、定義が型付け可能で
  各本体が要求型を持つことと、推論が成功して各結果が要求型以下で証拠を必要としないことの同値を示す。

追加の引数、入れ子のラムダ、型引数で特化した method、同名メンバーの衝突、
宣言からメンバー表への変換は対象外。
role の候補と impl は従来どおり入力とし、impl の検索には宣言 ID と格納値の型を渡す。

## 関数の戻り型からの receiver の推論

[推論 §10](../../spec/10-inference-core.md) と [role §6.4](../../spec/06-roles.md) のうち、
定義間の依存に循環がなく、最後に一つだけ dot を解決する場合を扱う。

[Flow.lean](Flow.lean) の Term は一引数関数の定義、先に定義された関数の呼び出し、
局所束縛、名目型の構築、単一フィールドの record 構築を持つ。関数の添字 0 は直近の定義を指す。
値の変数は現在の引数か直近の局所束縛の一つだけで、関数は外側の値を捕捉しない。
synthesize は関数の定義時に引数を穴とする戻り型の木を作り、呼び出し時に引数の木を代入する。
result_exact はこの結果を任意の型の木で具体化すると、各呼び出しで本体を再評価する
evaluate と一致することを示す。nominal_iff は全入力で同じ名目型と格納値の形を返すことと、
その形を推論することの同値を示す。

[Dispatch.lean](Dispatch.lean) の dispatch は関数列と receiver 式、名前、呼び出し列を受け取る。
例えば次の計算では receiver は `box {value: 'a}` となる。

```text
pack(x) = {value: x}
make(x) = box(pack(x))
f(x) = let y = make(x) in y.inner
```

- inner が格納値の value を読む場合、specialize は格納値の式を method 本体へ代入し、
  合成した本体を inferRaw で検査する。specialize_exact はこの代入が具体化した格納値での
  型付けを保存・反映することを示す。pack のラベルが異なると、f の使用がなくても検査に失敗する。
- dispatch_principal は戻り型の形、格納値の変換成功、メンバーの存在を仮定する。
  合成した本体を型付け可能な入力が一つ以上あり、すべての呼び出しで要求型を満たすことと、
  推論が成功して各結果が要求型以下となることが同値である。
- dispatch_fallback はメンバーがないときの role と証拠を扱う。dispatch_unknown は
  receiver が入力をそのまま返す場合に、従来の定義時の選択が維持されることを示す。

型の木の伝播は入れ子の名目型も扱う。dispatch が受け取れる最終形は、引数を単一フィールドの
record で任意回包み、さらに外側を名目型で高々一回包んだ形に限る。範囲外も none を返す。
この単一の dot の検査では、一般の Raw 関数からの名目型の復元、再帰 SCC での制約伝播は対象外。

## method の戻り型から次の dot を解決する

[Chain.lean](Chain.lean) は [role §6.4](../../spec/06-roles.md) の既知の receiver に対する選択を
任意有限長の列に拡張する。inferChain は最初の receiver 式、途中の名前の列、最後の名前、
呼び出し列を受け取る。途中の選択は各呼び出しの型を参照せず、直前の戻り型の木を使う。
例えば [検証例](Audit.lean) の `A(x).foo.bar` は次の順に進む。

1. A の foo が格納値 x を record で包み、B を構築する。戻り型は `B {value: 'a}` となる。
2. B の bar が格納値の value を読む。同じ名前の role が複数あっても B の宣言を使う。
3. 引数を int と str で具体化した二つの呼び出しはそれぞれ int と str を返す。

途中で使えるのは単一フィールド record の射影と、Flow.Term で本体を表せる名目型の
メンバー（producer）である。producer の変数はその段の格納値を指す。
follow_exact は各入力について、推論した木の具体化と、本体を順に再評価する関係 Path との
同値を示す。reaches_exact は全入力に共通する木を特徴づける。
chain_exact はその木と最後の選択 finish を結びつける。

最後は同じ宣言表から producer または Raw 本体を持つメンバー（structural）を検索する。
chain_producer は構造型で表せる結果の一致を示す。chain_principal は最後の名目型と格納値の形、
structural メンバーの存在を仮定し、dispatch_principal の型付けとの同値を引き継ぐ。
chain_fallback は最後の名目型にメンバーがない場合を、chain_unknown は途中の結果が
元の引数のままの場合を扱う。後者でも role と field の選択は定義時に固定される。

Chain 単体では途中の role 解決や Raw 本体、未知のまま途中の dot を保留して後から解く処理、
最終結果が名目型になる producer は対象外である。これらの none は言語上の拒否を意味しない。
宣言から二種類の本体への変換は入力とし、言語の method を二種類に分ける仕様は導入しない。

## 再帰で遅れて届く下界と関連型の連鎖

[推論 §10](../../spec/10-inference-core.md) と [role §6.2–6.4](../../spec/06-roles.md) のうち、
同じ再帰定義群での選択の保留と、確定後に持ち出す制約を扱う。入口は
[Recursive.lean](Recursive.lean) の inferRecursive である。

### 定義群での保留

対象は同じ一引数を渡す相互再帰関数の戻り型である。関数の番号が戻り型のスロットに対応する。
Body は Flow.Term で表す値、群内の関数呼び出し、呼び出し結果の dot、分岐を持つ。
分岐の条件は検査済みとして消去する。例えば次の式を考える。

```text
f(x) = g(x).next
g(x) = if ... then f(x) else A(x)
query = f(x).foo.bar
```

1. g の戻り型が未知の間、next は保留される。ここで同名の role が二つあっても拒否しない。
2. g の分岐から A が伝わり、A の next が A を返すと f の戻り型も A に決まる。
3. f から g へ戻る下界を検査し、安定した A に対して foo と bar を解く。

[Deferred.lean](Deferred.lean) では値、コピー、既知の field または producer の結果を
正の下界規則として集める。状態の順序は未知のスロットを埋める拡張である。
drain は一度に一つの空きスロットを埋め、その宛先を候補から除くため、未処理規則数が真に減る。
最後に全規則を再検査し、後から現れる矛盾も拾う。solve_exact と solvable はこの規則系に
閉じた状態が存在するとき、かつそのときに限り最小の閉じた状態を返すことを示す。
循環だけで根拠がないスロットは未知のままである。各スロットに許す木は一つで、
異なる下界の union や再帰型を求める規則は含めない。

### 安定後の一般化と証拠

[Resolve.lean](Resolve.lean) の resolve は定義群を解き、内部の dot がすべて解決済みであることを
検査してから、記録済みの Query を確定する。既知の receiver からは Chain の選択を進める。
問い合わせの未知スロットは一般化可能な入力変数を表すという前提を置く。
その変数に到達すると、残った列を [Associated.lean](Associated.lean) の Schema にまとめる。

```text
x.first.show
'a -> str where 'a: First(value = 'b), 'b: Show
```

Schema.link は関連型の出力変数を一つ束縛し、後続の制約がその変数を受け取る。
各 link の role ID は定義時に固定する。具体化時は呼び出し側で見える適合済み impl ID が
一意であることを先に検査し、その証拠が定める value を次の入力に渡す。
後続の Show による First の候補の絞り込みや、具体化後の field への切り替えは行わない。

- recursive_exact は関数の本体から定めた最小モデル、内部の dot の解決、Query の選択と
  resolve の成功の同値を示す。recursive_order は定義の順序と重複に関する不変性を示す。
- recursive_qualified_exact は任意のスキーム、呼び出し列、証拠列について、
  そのスキームへの確定と実行結果が、最小モデルでの選択と各呼び出しの制約充足に一致することを示す。
  known_exact は既知型で終わる場合を先の Chain に接続する。

定義群の切り分けと名前解決は入力である。途中の role は追加引数のない単一の関連型 value を返すもの、
最後は固定の基底型を返す role または field に限る。複数の共有変数、一般の impl 探索、
再帰関数全体の主型性は未検証。
内部の dot が保留のままのときも none を返す。範囲外と型エラーの区別は行わない。

## 捕捉した receiver の method と内側の let 多相

[role §6.2–6.4](../../spec/06-roles.md) と [推論 §10.8.1](../../spec/10-inference-core.md)
のうち、外側の入力 x を共有する再帰群と、内側の純粋な関数値を組み合わせる。
たとえば次の二つの show は、同じ role に決まっても証拠を受け取る場所が異なる。

```text
f(y) = if flag then (root x).show else y.show
```

1. [CapturedMethod.lean](CapturedMethod.lean) の select は、x の具体的な型や impl を受け取る前に
   再帰群を解く。群内の dot はすべて解決済みで、対象の戻り型に根拠があることを要求する。
   `root` が x そのものを返すと導けた場合には、未確定の x に対する role または field の要求を
   外側に残せる。根拠のない循環ではこの結論を導けない。select_exact は最小モデルでの選択との
   同値を、select_order は宣言順と重複に関する不変性を示す。
2. 外側の具体化で x の型とその場所の可視性を与え、残した要求の証拠を一度求める。
   role_fixed は、群の確定時に固定結果の role を選んだ後では、x に同名の field があっても
   一意な impl を要することを示す。field_first と producer_first は逆に、確定前に
   `{k: x}` や対象の producer を持つ名目型が判明したときの優先順位を示す。
3. [CapturedLet.lean](CapturedLet.lean) の Definition.run は、得られた結果型を環境に加えて
   [Capture](Capture.lean) で内側のラムダを一般化する。引数 y の型は利用ごとに選ぶ。
   再帰群の入力 x と、それに依存する method 列の証拠はこの一般化の対象に含めない。
   内側の関数が未使用の場合にも外側の要求と右辺を検査する。

replay は、外側の代入と可視性を固定したとき、任意の右辺の代入と利用側の代入列について、
一度求めた証拠を各箇所に渡す場合と、局所変数を加えた環境で毎回選択と本体の推論を行う場合の
一致を示す。失敗、各箇所の型、途中の関連型と辞書も比較する。let_exact は局所代入を存在量化し、
要求型列を受理する条件を群の選択、外側の証拠、右辺と各利用箇所の Derives に分解する。
既知の receiver の末尾の検査には既存の inferChain を用いる。

[CapturedLocal.lean](CapturedLocal.lean) の runBoth は、上の例のように内側の引数にも
同名の固定結果の role method がある場合を扱う。定義側では宣言の結果型を本体に渡す。
各利用箇所では y に与える型をそのまま role の入力にする。both_exact は、外側の証拠一つと
各利用箇所の証拠列、同じ環境で直接具体化した型列がそろうことと、推論成功の同値を示す。
[検証例](Audit.lean) では x と y が同じ型でも、外側で辞書 70 を、内側の二つの利用箇所で
それぞれ 80 と 81 を使う。どちらかの場所で証拠が不足しても他の場所の辞書は流用しない。

この断片では捕捉元の番号、再帰群、問い合わせる method 列、本体での参照先を入力で与える。
外側への残留は select の結果で表し、具体化時の型と可視性は呼び出し側から与える。
未確定の外側変数を内側の利用から求解する処理、任意の式からの dot の抽出、複数の捕捉元に
またがる role 要求、method 辺の追加による SCC 再分割との統合は対象外である。

## 関連型を再帰定義群に戻す

[Feedback.lean](Feedback.lean) は [role §6.2–6.4](../../spec/06-roles.md) のうち、
入力から証拠が一意に決まったときの関連型の等式と、[推論 §10](../../spec/10-inference-core.md)
の群内での method 選択を接続する。以下は [Audit.lean](Audit.lean) の anchored に対応する計算例である。

```text
f(x) = g(x).first
h(x) = f(x).back
g(x) = if ... then h(x) else A(x)
```

1. g の分岐が A を与える。A に first がなく、同名の role が First 一つで、
   First A の証拠が一意なら、その証拠の value が f の戻り型を定める。
2. value が B なら B の back を選び、h の戻り型 A を得る。
   back を持つ role が二つ見えても、B のメンバーを優先する。
3. h の結果は g に戻る。すでに埋まったスロットへの等式も最終検査の対象となる。
   f の別の下界が先に判明していても、First A の候補はその下界で絞らない。

Context は一つの解決地点で利用可能な証拠を入力として受け取る。
対象は `A 'a` の型引数によらず同じ候補が適合し、value が格納値を変数とする
Flow.Term で表せる場合に限る。choose は名目型と名前で検索し、with の本体または
一意の role と impl を選ぶ。step_exact は選択した証拠と型の両方を、本体を評価する規則 Step と照合する。
再帰辺では選択結果を既存の下界ソルバーに渡す。外に出す Query では元の宣言表を使う。

- solve_iff は任意の状態について、solve がその状態を返すことと、各スロットに入った型が
  値からの有限な導出 Grounded を持つ型全体と一致することの同値を示す。
  no_self_support は、値を含まず全依存先が集合内にある任意のスロット集合について、
  solve 成功時に集合内がすべて未知のままであることを示す。依存の輪の下流も含められる。
- solve は下界の整合性を検査する。未解決の dot はこの時点では残りうる。
  resolve は全内部 dot に根拠と選択結果があることを要求し、最終の Query を確定する。
  resolve_exact はこの条件との同値、resolve_order は定義の順序と重複への不変性を示す。
  witness_exact は返された状態から受け手の番号と名前で得られる証拠と結果型を特徴づける。
- infer は確定した計画を呼び出し列に適用する。群内で使う証拠環境は固定であり、
  呼び出しごとに群内の候補が異なる場合、型引数に特化した impl、入れ子の where の生成、
  未解決の内部 dot 自体の一般化、union は扱わない。resolve の none には範囲外や保留も含む。

## union と method 辺による SCC の再分割

[型 §4](../../spec/04-types.md) の SCC 内の単相推論と
[role §6.4–6.5](../../spec/06-roles.md) の union に対する選択、cast 境界を合わせた断片である。
入口は [UnionInference.lean](UnionInference.lean) の `Fresh.Union.analyze`。
入力には [Recursive.lean](Recursive.lean) の Group を再利用し、通常の関数と method 本体を
同じ番号空間に置く。定義ごとに戻り型の下界を集める。同一の引数 x を共有し、値から導入する型は
名目型 A に x を格納した形に限る。レジストリには型と名前から引く可視な method 本体の番号、
および変換元と変換先に適合する cast の候補 ID を与える。参照先の名前解決は済んでいるとする。

### 下界を求める間の依存関係

辺は利用側から依存先に向ける。次は [Audit.lean](Audit.lean) の loop の例である。

```text
main     = receiver.foo
receiver = if ... then A(x) else B(x)
A.foo    = if ... then C(x) else helper
helper   = main
```

当初は main → receiver と A.foo → helper → main がある。
receiver の下界に A が現れると main → A.foo が加わる。
main、A.foo、helper は同じ SCC に入り、receiver はその外に残る。
B → A の cast が一意なら main の下界は C になる。
B も foo を持つ場合は両方の method の結果が C でも曖昧となる。

- [Bounds.lean](Bounds.lean) の Has は、各定義が返しうる名目型についての有限な導出を表す。
  値、呼び出し、method 選択を [Horn.lean](Horn.lean) の正の規則に変換する。
  finite_heads により、列挙する型名は値から現れるものだけで足りる。summary_exact は
  一括計算との一致を示す。分岐では両腕の下界を残し、この段階で cast は挿入しない。
- [Components.lean](Components.lean) の same_exact は同じ SCC を相互到達可能性で特徴づける。
  merge_exact は辺 u → v を加えた後の u の SCC が、元の u の SCC と、
  元のグラフで v から到達できて u に戻れる全頂点との和であることを示す。
- [Split.lean](Split.lean) は一つの定義を基準に、その定義に到達しない部分を先に解く。
  残りのうち基準から到達できる部分が一つの SCC になる。その下界を使って残りを解く。
  split_exact は前提への依存を覆う任意のグラフについて、一括計算との集合としての一致を示す。
- [Regroup.lean](Regroup.lean) は最初に通常の参照と receiver への参照を登録する。
  各回、現在の辺で利用できる規則を SCC ごとに解く。receiver の下界から未登録の
  method 辺が判明したら追加して再分割する。method 本体の戻り型がまだ空でも辺を追加できる。
  一回ごとに有限な候補から追加済みの辺を取り除く。split_eq_batch はこの反復の最終結果が
  全規則を一括で解いた下界と一致することを示す。component_order は規則の順序や重複が
  最終 SCC を変えないことを示す。

### 安定後の検査

[Union.lean](Union.lean) の choose は名前を持つ型を一つに絞り、その型で一意な本体を選ぶ。
同じ型や同じ候補 ID の重複は無視する。選んだ型以外の各メンバーからその型への cast が
一意であることも検査する。choose_exact はこの判定と選択条件の同値を示す。

analyze はすべての選択を検査した後にグラフと下界を返す。accepted は検査成功の必要十分条件、
report_edges は成功時に残る辺が元の参照と実際に選んだ method への参照に限り、かつそれらを
すべて含むことを示す。final_bounds は選択と cast の条件を各段で要求する導出との一致を示す。
method_cycle は選択した method と利用側が同一 SCC に入る条件を、最終グラフでの戻り道で表す。

これは SCC を更新しながら単相の戻り型を解く参照計算である。新しい辺ごとに全体を再計算する。
一般化したスキームの破棄や再利用、SCC 間での多相な具体化、型引数の異なる名目型、
構造的部分型とこの union の統合、cast 経路の探索と実行、Feedback の関連型からの
候補表の生成は対象外である。未知の receiver が残るときも analyze は none を返す。
その場合に role 制約を一般化できるかは、この断片からは判定できない。

## 一般化の前に method 参照の確定を検査する

[Settlement.lean](Settlement.lean) は [型 §4.7](../../spec/04-types.md) の SCC ごとの一般化と
[role §6.4](../../spec/06-roles.md) の選択の固定に関して、上の単相断片で十分条件を検査する。
レジストリと規則の集合を固定し、通常の依存辺をすべて登録したグラフから始める。

canClose は現時点のグラフで対象から到達できる宣言を調べる。各 dot について、現在の下界で
method が一意に選べて cast 条件を満たし、その本体への辺がすでに登録されていることを要求する。
選択直後でその辺の影響をまだ下界に反映していない場合を除くため、検査には同じグラフで
SCC ごとに解いた roundFacts を使う。値の規則はこの断片の名目型であることも検査する。

- dependency_first はこの検査と、対象 SCC 内の検査および直近の外部依存先がすべて確定済み
  という条件の同値を示す。依存先を先に確定する順序なら、現在の SCC 内の検査で足りる。
- bounds_fixed と choice_fixed は検査を通った範囲の下界と選択が最終結果に一致することを示す。
  outgoing_fixed は新たな辺がこの範囲から出ないことを示す。外からこの範囲への参照は許す。
- component_fixed と stays_ready は、現在のグラフから最終グラフまでの任意の中間拡張で、
  対象の SCC の構成と検査成功が保たれることを示す。final_ready は analyze が成功したとき、
  最終グラフのすべての宣言がこの検査を通ることを示す。

[検証例](Audit.lean) の loop では helper は main を呼ぶだけだが、main の未確定の
receiver.foo が A.foo に決まると、A.foo → helper → main → A.foo が閉じる。
helper 自身に dot がないことだけでは確定できない。inbound では逆に、すでに確定できる
A.foo に後から呼び出し側の辺が入っても A.foo の SCC は変わらない。

この検査は一般化のうち method 依存に関する部分を扱う。構文上の値であること、量化する変数が
環境由来でないことなどは別の条件である。未知の receiver で role 制約に確定する場合や、
一般化済みスキームの多相な具体化まで含めた保存は、この定理の対象外である。

## SCC の確定から制約付き let 多相へ

[Poly.lean](Poly.lean) は [一般化 §4.7](../../spec/04-types.md) と
[role §6.2–6.4](../../spec/06-roles.md) のうち、一引数の関数値
`f(x) = (root x).first.show` のように、再帰群を通った引数に method 列を適用する場合を扱う。
再帰群の内部では一つの入力を共有する。列の途中では各 role の関連型 value を次の入力とし、
最後は結果が固定の role または field とする。定義側で固定する role の宣言と、
呼び出しごとに渡される impl の証拠は別々に保持する。

[Parameter.lean](Parameter.lean) では引数そのものにタグ 0 を、名目型番号 n にタグ n+1 を割り当てる。
引数のタグには名目型の method も cast も登録しない。parameter_exact はタグで導いた下界と
元の式からの導出の一致を示す。substitution は再帰群の内部の入力を任意の Input に具体化しても、
どの戻り値がその引数であり、どれが名目型で包まれるかが保たれることを示す。

Definition.generalizeAt は次の条件を検査する。

1. 対象の依存範囲が現在のグラフで canClose を満たす。
2. receiver の下界の集合が引数だけからなる。根拠のない循環の空集合や引数と名目型の union は除く。
3. 残る method 列が定義側で一意な制約付きスキームとして確定できる。

通常の依存辺をすべて登録済みとし、同じ規則と宣言表で最終グラフまで辺を追加する場合、
stable_export は、一度成功した一般化が途中のどの拡張でも同じスキームを返すこと、
対象の SCC が変わらないこと、全呼び出し列の推論結果が失敗を含めて変わらないことを示す。
concrete_let_exact は、最終グラフでの成功と、各実引数についての戻り型の導出および
早期に固定したスキームの制約充足との同値を示す。separate_calls は、呼び出し列を
分けて具体化してから結果を連結する場合と、まとめて具体化する場合の一致を示す。

[Audit.lean](Audit.lean) の exported は、再帰の途中で unwrap の辺が判明した後、
別の利用側の run への辺がまだない時点で First と Show を固定する。同じ関数を int と str に
適用すると、異なる関連型と辞書が選ばれる。具体化後の型に show field があっても、
Show の証拠がなければ失敗する。

対象は捕捉のない関数値であり、一般化する入力は一つである。環境から共有変数を発見する処理、
任意の let 式への値制限の適用、多相再帰、群内で未解決の role の一般化は扱わない。
再帰群の依存を解く段階と、末尾の method 列に対する辞書渡しは分けている。
後者が新たな静的な依存辺を追加する場合はこの定理の対象外である。

### Simple-sub との関係

Yulang の制約付き let 多相を記述する際に、一般化の時点、量化する変数、具体化を区別する。
[著者によるレベルの解説](https://lptk.github.io/programming/2020/03/26/demystifying-mlsub.html)
と [参照実装の Typer.scala](https://github.com/LPTK/simple-sub/blob/9bae772624c23b52a93c1b226157e16898b4d9db/shared/src/main/scala/simplesub/Typer.scala#L128-L196)
では、レベルをまたぐ部分型制約を extrude で処理し、具体化時に freshenAbove を使う。
[参考資料](../REFERENCES.md) にある Yulang の effect 境界での intrusion と区別する。
Poly の定理は明示的なスキームを使う。以下の実験は一般化のうち一つの境界を扱い、
Poly の method 選択や SCC の推論器には組み込んでいない。

## 再帰 SCC 全体の一般化

[型 §4.7](../../spec/04-types.md) と [推論 §10.8.2](../../spec/10-inference-core.md)
のうち、無注釈の純粋な一引数関数だけからなる SCC を扱う。SCC 内では各関数の引数型と
戻り型の上界を一組ずつ決め、全本体で共有する。SCC 外で関数を一つ使うたびに、
その関数を含む SCC 全体について一組ずつ選び直せる。捕捉した環境は同じままにする。

### 同じ再帰仮定による全本体の検査

[RecBlock.lean](RecBlock.lean) の compile は全本体の制約を一つのスキームにまとめる。
本体の変数は引数、SCC 内の参照先、外側の環境の順に並ぶ。環境の変数より後ろに
関数番号ごとに二つの変数を割り当てる。別の本体から同じ関数を参照するときも同じ番号を使う。
本体に入れ子のラムダがあれば、その引数型は本体ごとに与える。

- block_exact は任意の外側の代入 ρ と再帰仮定 σ について、検査を通る局所代入が存在することと、
  ρ と σ の下で全本体をそれぞれの戻り型の上界に導出できることの同値を示す。
- let_exact は任意の関数番号と要求型の列について、実行結果を各要求型に広げられる代入が
  存在する条件を示す。まず全本体を満たす σ が一つ必要で、利用がなくてもこの検査は残る。
  さらに、各利用で要求する関数が群内にあり、全本体を満たしてその関数を要求型以下にする
  σ が利用ごとに存在する必要がある。この二条件で十分でもある。

たとえば `f x = if flag then x else h x`、`h y = f y` を考える。separate_instances は
A ≤ B が成り立たないとき、外から f を A → A、h を B → B として使えても、内部の再帰仮定
一組では両方を同時に満たせないことを示す。一組で満たせるとすると、関数の引数の反変性、
引数を返す分岐、h から f への呼び出し、結果の共変性により
`A ≤ f の引数型 ≤ f の戻り型 ≤ h の戻り型 ≤ B` となる。

### method の確定と外側の証拠

[SccGeneralize.lean](SccGeneralize.lean) の Program.prepareAt は、宣言済みの対象が
canClose を通った段階で、同じ SCC に属する宣言を集める。same_block はその SCC のどの宣言から
始めても同じ候補を得ることを示す。peers_exact は通常の依存辺と確定した method 辺のうち、
同じ SCC に向かうものがちょうど本体の再帰参照先になることを示す。

通常の辺をすべて登録した後、最終グラフの範囲内で辺を増やすとする。stable は一度候補を
作れた SCC について、宣言と各本体の参照先の順序が保たれ、任意の代入と利用列に対する
検査結果が失敗も含めて変わらないことを示す。early_exact はこの候補の受理条件を最終グラフでの
型判断で表す。一括処理の Program.generalize は入力群全体の method 選択と cast を検査する。
checked_exact はこの検査の成功、対象が宣言済みであること、対象 SCC の全本体と各利用の型判断が
そろうことと、生成した候補が要求列を受理することの同値を示す。候補の生成だけでは本体の型は
保証されない。

[SccCapture.lean](SccCapture.lean) の Program.runWith は、別に与えた外側の receiver に
対する method 列の証拠を一度求め、結果型と receiver を SCC の環境に加える。Enclosing.fixed は
再帰仮定の具体化で外側の選択結果が変わらないことを示す。captured_exact は上の一括処理と
外側の選択・証拠の条件を合わせた必要十分条件を示す。途中のグラフを使う Program.runWithAt に
ついても、captured_early_exact が同じ範囲のグラフで受理条件を示す。この場合、入力群全体の
method 検査に代えて、対象から到達できる範囲の確定を要求する。

[検証例](Audit.lean) の ring では method 辺で三つの関数が同じ SCC に入る。captured では
その一つが外側の show の結果を使い、引数を int と str に具体化しても同じ辞書 70 を使う。
この辞書があっても循環を閉じる辺が未登録なら候補を作れない。その辺を登録した後は、
外から呼び出す側の別の method 辺を待たずに同じ結果を得られる。

RecBlock.Program は、名目型の依存を与える Group と構造的な本体 Raw を別々に入力する。
両者を一つの Group から得る入口は後述の BodySource.Block である。再帰仮定の引数型と戻り型の上界は
Input に限る。式の結果に union は現れうる。全注釈による多相再帰、effect や計算を伴う値の
一般化は対象外である。

## 再帰 SCC の型変数の自動求解

[BlockSolver.lean](BlockSolver.lean) の `solveBlock Δ ms ρ` は、外側の環境 Δ とその代入 ρ、
解決済みの関数群 ms を受け取る。成功時には全関数の引数型と戻り型の上界、本体に入れ子に
なった全ラムダの引数型を Witness として返す。候補型や探索の深さを指定する必要はない。

| 定理 | 主張 |
| --- | --- |
| solve_checked | 返された Witness は元のスキームの Scheme.check を通る |
| solve_block_exact | 任意の Δ、ms、ρ について、Witness を返すことと、全本体で共有できる再帰仮定 σ が存在することは同値 |
| Problem.solve_exact、Problem.rejection | 一つの σ に複数の型上界を課した場合も、解があれば検査を通る代入を返し、解がないときに限り none を返す |
| principal | inferBlock が返すスキームは、任意の Ty の要求列について、定義と利用の直接の型判断が許す具体化をすべて、かつそれだけを許す |
| realize_exact、replay | Input で表せる要求列について、実際に型列が得られることとスキームの受理は同値。得られた型列を元の Scheme.run で再現できる |

例えば前節の相互再帰で、f に `int → int`、h に `str → str` を一組の再帰仮定で同時に
要求すると Problem.solve は失敗する。外部からこの順で利用する場合、realize は右辺を一度検査し、
利用ごとに同じ SCC を新たに解いて両方の型を返す。inferBlock は、定義の検査で見つけた
一つの解によって一般化後の型を制限しない。利用が一度もない場合も全本体の検査を行う。

### 解を見つけるまで

1. [BlockPass.lean](BlockPass.lean) は参照する宣言番号を詰め、全関数の引数、戻り型、
   各本体の局所変数を一つの配列順に並べる。同じ関数への参照は同じ二つの位置を読む。
   捕捉した型は固定する。test_ok は、穴を any として成功したときには実際に検査が通ること、
   失敗したときにはどの解も報告された要求を満たさなければならないことを示す。
2. [BlockBound.lean](BlockBound.lean) の small_model は、解が存在すれば入力から計算できる
   大きさの範囲に解があることを示す。環境に含まれる関数の入力型と要求型の部分木を固定し、
   元の解のすべての変数から同じ深さまでの部分木を集める。この共通の集合で全関数の型を
   同時に縮め、各本体の導出と戻り型の上界への適合を保つ。環境の高さに 1 を加えて、
   再帰仮定の関数型の層も数える。
3. [RefineWitness.lean](RefineWitness.lean) の findModel は、必要な構成子を穴に一つずつ置く。
   解を保って進むたびに構成子数が増えるため、上の上限を超えた場合は解がない。判定には
   reached を使い、巨大な上限値や型候補の集合は実行時に構築しない。成功時は穴を any で
   埋めた実際の代入を返す。回数制限付きの `Problem.search (some n)` で未判定を表す
   pending は、制限なしの求解では起きないことも search_ok が保証する。

### 有限型では満たせない循環

[BlockCycle.lean](BlockCycle.lean) は、入力型のフィールドの値または関数の結果へ降りられる
段数を使う。例えば `f(x) = h(x).tail` と `h(y) = f(y)` では、h の結果は f の結果より
少なくとも一段深く、同時に f の結果は h の結果以上に深い必要がある。有限木では両立しない。
引数側でも `f(x) = f(x.tail)` には同じ矛盾がある。no_conflict はこの検査で型付け可能な
群を拒否しないことを示す。本体内のラムダには単一式で使った偶奇の検査も適用する。
どちらの早期検査も全種類の矛盾を検出する保証はない。残りの探索の理論上限は非常に大きく、
実用的な時間やメモリで常に判定できることは示していない。

### method 選択との接続

[SccSolver.lean](SccSolver.lean) の Program.inferScc は、名目型の解析から対象 SCC を取り出し、
全本体を求解できたときにスキームを返す。scc_principal と scc_rejection は一括解析の妥当性、
対象の宣言、最終 SCC の型判断によって受理と拒否を特徴づける。Program.answer は各利用の型列を
返す。Program.answerWith は外側で選んだ method の証拠も返す。

途中のグラフには inferSccAt、answerAt、answerWithAt を使う。通常の辺をすべて登録し、
最終グラフの範囲内で辺を追加する場合、solved_stable は確定済み SCC のスキームと求解した
型列が失敗も含めて変わらないことを示す。answer_with_at_exact は、捕捉した証拠、到達範囲の
確定、対象の宣言、最終 SCC の直接の型判断がそろうことと、自動求解の成功の同値を示す。
確定前の answerAt の none は、その時点で結果を出せないことを表す。

[検証例](Audit.lean) の BlockSolverTests では、関数 19 から 700000 への呼び出しを条件式に
使い、呼び出された関数が引数の enabled フィールドを返す。引数型を与えずに両関数の引数に
`{enabled: bool}` が必要と分かる。ほかに method 辺による合流、外側の辞書の共有、未使用の
不正な本体、互いに異なる局所変数、循環による早期拒否を検査する。

## 同じ本体からの method 選択と構造的な型推論

[型 §4.7](../../spec/04-types.md)、[role §6.4–6.5](../../spec/06-roles.md)、
[推論 §10.8.2、§10.14.1](../../spec/10-inference-core.md) のうち、上の名目型の再帰群を
構造的な求解器までつなぐ。入口は [BodySolver.lean](BodySolver.lean) の
`Fresh.BodySource.Block.inferScc` と `answer` である。Block には method と cast の登録表、
名前解決済みの [Deferred.Group](Recursive.lean)、対象 SCC の外で具体化した名前付きの型環境を渡す。
本体の記述は Group 内の各 Body 一つで済む。

例えば [検証例](Audit.lean) の closedGroup は次の三つの本体に対応する。

```text
main(x)     = receiver(x).foo
receiver(x) = if ... then A(x) else main(x)
A.foo(x)    = if ... then A(x) else main(x)
```

最初は main と receiver が同じ SCC で、A.foo から main への辺がある。receiver の下界に
A が届くと main から A.foo への辺が加わり、三つの宣言が一つの SCC になる。main の構造的な
本体は `A.foo(receiver(x))` になる。引数、receiver、A.foo の順に並べた環境では
`#2 (#1 #0)`、宣言順を逆にして A.foo が receiver より先に並ぶと `#1 (#2 #0)` になる。
どちらでも外から main を `int → int` と `str → str` で利用できる。この例の外部環境は空である。

### 元の式に対する判断と生成結果

1. [BodyBounds.lean](BodyBounds.lean) の Head は、元の分岐の各腕、呼び出し先、receiver と
   method 本体から導ける名目型を表す。Pick は所有型と本体の一意性、他の所有型からの cast を要求する。
   head_exact、pick_exact、valid_exact はこの判断と生成した規則での判断の同値を示す。
2. [BodySource.lean](BodySource.lean) の Ref は、通常の参照、receiver を返す関数、選択した
   method 本体を参照先とする。dependencies は解析成功時のグラフの全辺と Ref の一致を、
   same_at は確定した範囲の SCC と Ref による相互到達の同値を示す。
3. [BodyTyping.lean](BodyTyping.lean) の Yields は、宣言番号で関数を参照し、dot の場合は
   receiver を返す呼び出しの結果型を選択先の引数として検査する。lower_exact は選択を固定して
   Raw を一度生成すれば、その後の任意の型代入と任意の結果型について、元の式の Yields と
   生成した式の Derives が一致することを示す。
4. [BodyBlock.lean](BodyBlock.lean) の Stage.build_exact は、この対応を SCC の全本体に
   持ち上げる。群内の同じ宣言は同じ再帰仮定を使う。群外への参照には外部環境の型を使い、
   見つからない場合は型を導出できない。Stage.build_fixed は確定済みの二つのグラフで
   再帰参照の順序と生成した式が一致することを示す。

Block.principal は任意の入力群、対象、外側の代入、Ty の要求列について、推論が返すスキームで
その列を受理できることと、次の三条件の同値を示す。

- 入力群全体の名目型と method 選択が ValidGroup を満たす。
- 対象の宣言がある。
- 元の本体を直接調べると、対象 SCC 全体を満たす再帰仮定が存在し、利用ごとにもその要求型を
  満たす再帰仮定が存在する。外側の代入は共有する。

Block.rejection は定義の拒否条件を示す。Block.answer_exact と answer_sound は、Input で
表せる要求列に対する自動求解の成否と、実際に返した型列が元の式でも同じ利用順で導出できることを
扱う。途中のグラフでは通常の辺をすべて含み、最終グラフの範囲内にあることを前提とする。
principal_at と answer_at_exact では対象から到達できる範囲に Ready を要求する。stable は
確定後に辺を増やしてもスキームと自動求解の結果が変わらないことを示す。

### 対象範囲

入力は既存の Deferred.Body である。分岐条件は検査済みで消去されており、Raw の分岐には
bool の印を置く。値は Flow の評価で共通の引数 x を一つの名目型で包むものに限り、構造側では
その中身 x を扱う。cast は既存の登録表に基づく選択条件を検査する。cast 本体による値の変換は
モデル化していない。Block の構造的な求解は指定した一つの SCC が対象である。次節では他の SCC
から取り込む型もその定義から求める。任意の Yulang 構文から Body への変換は範囲外である。

## 閉じた関数群での SCC 間の一般化と具体化

[型 §4.7](../../spec/04-types.md)、[推論 §10.5、§10.8.2](../../spec/10-inference-core.md)、
[role §6.4](../../spec/06-roles.md) のうち、上の Body で表せる純粋な一引数関数を扱う。
`Fresh.BodySource.Program` の入力は method と cast の登録表、名前解決済みの関数群だけである。
外部の型環境、型代入、SCC の分割、処理順は不要である。

- [infer](LinkedScheme.lean) は全宣言を検査し、宣言番号ごとのスキームを保存する。
- [answer](LinkedSolver.lean) は宣言番号と要求型 Input の列を受け取り、具体化した引数型と
  結果型の組を要求順に返す。推論済みの表に対しては `Exports.answer` を使う。
- [schedule](LinkedPlan.lean) は依存先から順に SCC を処理する。各段階で、先に保存した表から
  読み出したスキームを inputs に、今回一般化したスキームを output に残す。返すリストは新しい順である。

### 例

[LinkedTests.chain](Audit.lean) は、前節の外部環境に receiver の型を渡していた例と同じ本体を使う。
`B` から `A` への cast が一意にあり、`foo` は `A` だけが提供する。

| 処理順 | SCC 内の本体（番号） | 他の SCC から読む宣言 |
| --- | --- | --- |
| 1 | `receiver(x) = A(x) または B(x)` (1) | なし |
| 2 | `main(x) = receiver(x).foo` (0)、`A.foo(x) = C(x) または helper(x)` (2)、`helper(x) = main(x)` (3) | 1 |
| 3 | `C.bar(x) = main(x)` (4) | 0 |
| 4 | `run(x) = main(x).bar` (6) | 0、4 |

2 番目の SCC は、receiver の下界から `main → A.foo` の辺が見つかることで成立する。
ここでは三つの宣言の再帰仮定を一組に固定する。一般化後には同じ run に
`int → int` と `str → str` を同時に要求できる。`main` に `int → str` を要求すると失敗する。

### 元の式に対する主性

[LinkedTyping.lean](LinkedTyping.lean) の Instance は一つの SCC の全本体を同じ再帰仮定で
検査する。外部参照には出現ごとに独立した導出を許す。dot では receiver の呼び出しと
選択済み method の適用を別々に検査し、前者の結果型を後者の引数に渡す。
導出の高さは存在量化し、SCC の外に出るときだけ一段下げる。

Program.principal は任意の関数群、登録表、Ty の要求列に対して、
infer が返す表でその列を受理できることと、次の三条件の同値を示す。

1. 群全体で名目型と method 選択が ValidGroup を満たす。
2. 未使用の宣言も含め、各宣言に少なくとも一つの Instance がある。
3. 各要求に対し、指定した宣言に要求型以下の Instance がある。

Program.rejection は要求を与える前の拒否条件を示す。Program.answer_exact と answer_sound は
Input の要求列で自動求解の成否と、実際に返した各型の元の式での導出を扱う。
Ty に含まれる任意の union や never を要求する実行手続きはここには含めていない。

### この断片でスキームが二種類になる理由

構造側に値を供給する式は、共通の引数 x を名目型で包むものに限られる。
[LinkedModel.lean](LinkedModel.lean) では各宣言について、次の族から部分型による拡大で
得られる型が、元の式で提供できる型にちょうど一致することを示す。型変数の範囲は Input である。

| 宣言に対する判断 | 構造側のスキーム | 理由 |
| --- | --- | --- |
| 戻り値の名目型を表す Head の有限な導出がある | `∀α. α → α` | 値の生成、呼び出し、dot をたどると、引数型は結果型の部分型になる。 |
| その導出がない | `∀β. any → β` | 全宣言の引数型を any に置き、Head のある宣言の結果を any、残りの結果を β に置ける。 |

例えば LinkedTests.mixedScc では、関数 0 が `receiver(x).foo` を返し、receiver は
`A(x)` または関数 0 の結果を返す。`A.foo` は自分自身を呼ぶだけである。0 と receiver は
同じ SCC に入るが、Head を導けるのは receiver だけである。`int → str` は 0 では受理され、
receiver では拒否される。この分類は実行時の停止性を判定するものではない。

### 処理順、途中の確定、既存の求解器との対応

[LinkedOrder.lean](LinkedOrder.lean) の rank は到達可能な宣言を数える。同じ SCC では等しく、
別の SCC への参照で必ず減る。[LinkedStep.lean](LinkedStep.lean) の targets_exact は必要な
外部宣言を特定する。checks_exact は任意の再帰仮定について、外部参照を先の SCC のスキームで
検査する場合と、依存先の本体まで導出をたどる場合の同値を示す。

schedule_once はすべての SCC が一度ずつ処理されることを、frame_exact は実際に読み出した
inputs について checks_exact の同値が成り立つことを示す。scheduled_infer は保存した出力を
元の宣言順に集めた結果と infer が、失敗を含めて一致することを示す。一括処理と順次処理は
ともに名目型の解析結果を使って上の二種類を判定する。処理時間やメモリ量は比較していない。

途中のグラフでは [inferAt と answerAt](LinkedStage.lean) を使う。初期の辺をすべて含み、
最終グラフの範囲内にあることを前提とする。principal_at と answer_at_exact は対象から
到達する範囲の Ready、対象の Instance、対象 SCC 内の各要求に対する導出と成功の同値を示す。
無関係な SCC の成功は仮定しない。stable はこの範囲内で辺が増えても一度保存した表が変わらない
ことを示す。確定前の none は最終的な型エラーを意味しない。

[viaBlock](LinkedBlock.lean) は一つの要求から各外部宣言の具体型を選び、前節の Block.answer
を実行する。via_block_agrees は Program.answer に同じ要求を一つ渡した場合と成否が一致する
ことを示す。この断片では一つの要求を解く間、同じ外部宣言の具体型を共有できる。
別の要求にその具体型を固定することや、一般の Raw での共有は、この定理からは従わない。

## 一つの let 境界での extrusion

[型 §4.7](../../spec/04-types.md) と [推論 §10.5](../../spec/10-inference-core.md) に従い、
外側の変数を共有し、局所変数には利用ごとに独立の型を割り当てる。
[Extrude.lean](Extrude.lean) では局所と外側の区別を入力で与える。
局所制約は変数間の不等式 `i ≤ j` で、循環を許す。境界をまたぐ不等式を
`i ≤ 外側` なら正、`外側 ≤ i` なら負と呼ぶ。比較には [Inference.lean](Inference.lean) の
Ty と Below を使う。

- Direct は右辺と各利用箇所で局所制約と境界の不等式を調べる。
- extrude は一つの境界で局所変数と極性の組ごとに補助変数を一つ作る。
  正では下界、負では上界を再帰的にたどり、外側にその向きの制約を複製する。
  keys_exact と copies_exact が到達する組と複製する辺を特徴付ける。
  右辺と各利用箇所では局所制約を残し、正では `i ≤ q⁺ᵢ`、負では `q⁻ᵢ ≤ i` を課す。
  外側では補助変数を使って境界の不等式を一度だけ課す。
- boundaryOnly は境界に直接現れる組だけを使い、局所制約を外側に複製しない。

extrude_exact と boundary_exact は、外側の割り当てと任意の有限列の局所割り当てを
固定したとき、Direct が成立することと、全箇所で共有する補助変数の解が存在することの
同値を示す。正の補助変数には全箇所の型の union、負には局所制約を通ってその変数へ
届く外側の下界の union を使える。witness_least は extrude が作った各補助変数について
これが最小解であることを示す。利用箇所が増える前に補助変数の解を固定できるという主張は含まない。

補助変数自体を観測すると両方式は異なる。different_proxies の例では
`int ≤ x₀ ≤ x₁` と `never ≤ x₁` がある。どちらの局所変数にも int を割り当てると、
boundaryOnly では `q⁻₁ = never` が許される。extrude では `q⁻₀ ≤ q⁻₁` も必要なため
`int ≤ q⁻₁` が導かれる。補助変数の下界を参照して method を選ぶ場合は別途検証が要る。

[ExtrudeShape.lean](ExtrudeShape.lean) の Shape.project_exact は左右の関数と field の
構造が一致する Input の比較を扱う。関数の引数で極性を反転し、葉の不等式に分解する。
利用がゼロでも右辺の割り当てを含める。polarity_matters は `α → α ≤ int → any` で
`α = int` と `α = any` の両方を許すには、同じ変数の正負を一つの補助変数にまとめられない例を示す。

### 生成する不等式の件数

[ExtrudeCost.lean](ExtrudeCost.lean) は上の三方式で求解前に列挙する不等式を数える。
利用数を u、局所制約数を L、境界の不等式数を P、補助変数数を K、外側へ複製した局所制約数を C とする。
右辺一回を含めて Direct は `(u + 1) × (L + P)` 件、共有する二方式は
`(u + 1) × (L + K) + P + C` 件となる。smaller_iff により、共有で減る必要十分条件は
`(u + 1) × K + C < u × P` である。同じ局所変数と極性の組が境界に二度現れなければ
extrude で件数は減らない（no_reuse）。boundaryOnly は補助変数数と不等式数の両方で
extrude 以下になる（boundary_size）。

[Audit.lean](Audit.lean) の ExtrudeTests で利用七回の例を検査する。各欄は「補助変数数 / 不等式数」。

| 入力 | Direct | extrude | boundaryOnly |
| --- | ---: | ---: | ---: |
| 一つの局所変数から異なる外側の上界 16 個へ | 0 / 128 | 1 / 24 | 1 / 24 |
| 8 辺の鎖の終点が正で出現 | 0 / 72 | 9 / 145 | 1 / 73 |
| 同じ終点が負で出現 | 0 / 72 | 1 / 73 | 1 / 73 |
| 2 辺の循環の一方が正で出現 | 0 / 24 | 2 / 35 | 1 / 25 |

この比較は固定した局所グラフを一括変換する実験である。参照実装の逐次的な辺の更新、
レベルの発見、任意の入れ子の let、未分解の構築子を含む上下界は対象外である。
到達探索、キャッシュ操作、型の大きさ、求解中の伝播、実行時間やメモリは計測していない。

## 検証

リポジトリのルートで `sh lean/Fresh/check.sh` を実行すると、Lean 4.35.0 で
Yulang の構造部分型判定・正則再帰型の求解とその依存先、Fresh の各モジュール、
[検証例・公理一覧](Audit.lean) を検査する。
[スクリプト](check.sh) は一時ディレクトリに [Fresh.lean](../Fresh.lean) の依存関係をビルドし、
監査と照合用のモジュールを除く `Fresh/*.lean` に読み込み漏れがあれば失敗する。
監査は読み込んだ Fresh モジュールの全宣言について、外部モジュールもたどって推移的に依存する公理を調べる。
実行する定義、私有の補助定義、Lean が生成した宣言も対象である。
`propext` と `Quot.sound` だけを許し、`Classical.choice` や `sorryAx` などがあれば宣言名と公理名を出して失敗する。
`Weak.Program.infer` と `Weak.end_to_end`、その基盤の経路判定と cast 判定も名前を指定して検査する。
この検査は公理への依存を調べるもので、定理の主張と仕様の対応や実行時の計算量は別に確認する。

`sh lean/Fresh/check.sh --rust` を使うと、続いて [yu-core](../../crates/yu-core/README.md) と
型区間、method と署名の選択、単相化した命令列、実行結果、拒否例を照合する。
[RunMethods.lean](../RunMethods.lean) は残余行の各出現と選択位置を渡し、見える親と
三段の探索結果を比較する。再帰ブロックでは行注釈の検査結果と、受理時の最小解と選択先を比較する。
[RunFields.lean](../RunFields.lean) は field の固定分と行変数を組み合わせ、
構築時に有限の印を引いた行の検査結果と、呼び出し時に求めた最小の行を
[check_fields](../../crates/yu-core/examples/check_fields.rs) と照合する。
Rust 側では印と変数をそれぞれ集合にまとめる。有限の引き算の対象は固定分だけである。
同じ入口で、入力と出力をそれぞれ整数または真偽値に固定した callback の列も検査する。
Lean の区間求解の成否と Rust の成否を比較し、成功した列では `FieldScalar.Body.eval` と
単相化した命令を Rust の VM で実行した結果を各入口について比較する。
[RunLocal.lean](../RunLocal.lean) は初期値の種類、三回までの更新列、読み出しの上界を
組み合わせ、240 件のソースと期待結果を [run_local](../../crates/yu-core/examples/run_local.rs)
に渡す。Rust は [prelude](../../lib/std/prelude.yu) を読み、各ソースについて
型制約の成否、生成した `Mono.Image` と実行結果を照合する。`--rust` では VM、
`--jit` では Cranelift を使う。この照合は構文からの変換や Rust 実装の同値性の証明を含まない。
選択によって辺が増える場合は進行回数、各箇所の判定と最終行を注釈の合否にかかわらず照合する。
[RunHandlers.lean](../RunHandlers.lean) は閉式と配列版の機械で外に届く値・要求を照合する。
各要求に 0、1、7 をそれぞれ返して得た結果の木を、必要なステップ数と命令とともに
[check_handlers](../../crates/yu-core/examples/check_handlers.rs) に渡す。
[RunInterval.lean](../RunInterval.lean) は共変・不変のフィールドを含む不等式について、
Lean の `Rigid.solve`、`Rigid.Memo.solve`、`Rigid.Pair.prepare` と
Rust の `Problem::solve`、`Problem::prepare` の成否を比較する。
受理した場合は、関数やフィールドの内側にだけ現れる変数も含めて各変数に割り当てた型を比較する。
[RunMono.lean](../RunMono.lean) は再帰関数群から生成した
必須制約と各関数のスキームを [IntervalExport.lean](IntervalExport.lean) の形式で渡す。
[RecursiveExport.lean](RecursiveExport.lean) は同じ関数群の一般化前の定義を出力する。
Rust はこの定義から SCC、method の選択、区間の一般化、命令列を計算する。
二通りの入力について、試した各署名列の成否と捕捉変数への代入を Lean の `Scc.Exports.solve` と比較する。
生成した命令列と、コンパイル結果が保持する捕捉変数への代入を `Compact.compile` と比較する。
これらはテスト入力での照合であり、Rust 実装の形式検証は行っていない。
一般の let 多相、複数フィールド、再帰型、effect を全て組み合わせた言語全体の推論、
一般の cast、Yulang 全体の型判断との保存・反映は対象外。
