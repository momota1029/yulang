# 生成側の和と要求側の交わりをグラフ上で検査する

Status: Draft · 2026-12-31

[関数本体を記号化する方式](2026-12-31-symbolic-body.md) の続き。
[仕様 §4.7b](../../spec/04-types.md)、
[推論の核 §10.1–10.3](../../spec/10-inference-core.md) と
[統合設計 §2、§6、§8](2026-12-15-unified-inference.md) に沿う。
対象は名前解決後の [RecursiveEffects.Typing](../../lean/Yulang/RecursiveEffects.lean)
を [符号付き構造モデル](../../lean/Yulang/SignedStructural.lean) で検査する Lean の実行可能な核である。
[Symbolic.plan](../../lean/Yulang/DemandDecide.lean) の既定の手続きを切り替えた。
型判断と値制限は維持する。

## 1. 極性を使うと、どの探索を省けるか

`a | b <: c & d` の左右を満たすには、a と b の両方が c と d の両方に適合する必要がある。
中間変数を X とすると、次の二つは同値である。

```text
∃ X, a ≤ X ∧ b ≤ X ∧ X ≤ c ∧ X ≤ d
(a | b) ≤ c ∧ (a | b) ≤ d
```

十分性の証人は X = a | b である。必要性は和の最小性と推移律から従う。
c と d は別々の要求として保持できる。各下限について片方の要求を選ぶ余地はない。
四つの比較が論理的に必要なことと、四つの項を先に列挙することは区別する。

例えば一つの関数に対する `(a → c) & (b → d)` では、矢印の入力で
向きが逆転し、同じ入力 X に a と b が下限として集まる。
より大きな入力で型付けできた本体は、最小の入力に狭めてもその結果で型付けできる。
[collect_iff](../../lean/Yulang/DemandDagInputs.lean) と
[collect_feasible](../../lean/Yulang/DemandDagFixed.lean) はこれを任意個の引数、
捕捉環境、単一の計算を共有する複数の使用に対して示す。各入力には値型の和と
符号付き行の結合を与える。どの使用にも現れない入力は底型と空行でよい。
出力はその環境での最小の計算を使う。本体に型が付く条件は出力が不要でも検査する。
独立に具体化する値の let では、この下限の集約を使用位置ごとに分ける。

[Polar](../../lean/Yulang/DemandDagPolar.lean) は、正の位置でだけ和、負の位置でだけ
交わりを許す十分条件である。矢印の入力で符号を反転する。例えば要求する矢印の
引数は正の位置になる。これは内部の構造型を検査する条件で、注釈の構文を規定しない。
variant の行を区切る記号はこの型の和に含めない。

* [Summary.many_polar](../../lean/Yulang/DemandDagPolarInputs.lean) は、任意の構成済みの
  要約と、負の要求だけからなる連言 p を扱う。正の入力ベクトル w と負の出力要求の
  連言 q が存在し、どの比較予算でも `many cap p = graph.fixed w q` になる。
  `Graph.choose_polar` と `collect_iff` が入力の構成と最小性を与える。
  この経路は入力候補の探索も上下限の比較表も必要としない。実行時の極性検査は追加していない。
* [test_conjunctive と polar_budget](../../lean/Yulang/DemandDagPolarOutput.lean) は
  未確定の入力を残したまま、負の目標に値を射影する。生成側の合流は同じ要求を
  両方へ送り、要求側の交わりは同じ値に両方を課す。参照先に届く値の要求も負であり、
  この射影が作る回路には途中の節点を含めて選言が現れない。既知の型を比較する
  `checkSigned` の内部の演算までは数えない。

§4.7b は作る側の順序をすべての要求に対して定義する。上の定理は構造モデルに
渡された要求の極性を仮定する。全ソースの制約生成、置換、再帰、型の読み戻しが
この条件を保存することや、構造モデルと要求による同一視との全面的な一致は未証明である。
[PresenceGeneratedChildGrammar](../../lean/Yulang/PresenceGeneratedChildGrammar.lean)
には別の生成器で上端の文法を制限する結果がある。そこでの変数の具体化先は任意である。

### 型の向きと計画の選択

負の位置の型の和と、二つの使用計画の選択は別の条件である。
例えば使用計画が `(P ∨ Q) ∧ R` なら、P と R または Q と R で一つの入力を共有する。
[Graph.choose](../../lean/Yulang/DemandDagChoose.lean) は最外の選択だけを別々の証人で調べる。
連言の中に選択が残れば、分配を行わずに回路を既存の [成分分割](2026-12-31-inference-components.md)
へ渡す。型判断のために採用した一般の構造モデルでは、右辺の型の和もテストできる。
[ブール式の符号化](../../lean/Yulang/DemandBoolean.lean) は右辺の和を用いる。
この符号化や以下の右辺の和の例から、§4.7b の要求だけでも同じ下界が成立するとは言えない。

### Rust との対応箇所

比較起点の Rust では [条件分岐](../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/conditions.rs)
から [グラフ](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph.rs) の
`join_branch_values` に両腕が届く。スカラー境界の `supply` は下界の join、
`require` は上界の meet を更新する。矢印では入力辺だけを逆に張る。
[send_upper](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/upper.rs)
は要求を供給元へ伝え、[スキームへの射影](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/project.rs)
では正の位置に `Ty::Output`、負の位置に `Ty::Input` を使う。
この照合はコードの読解に基づく。今回 Rust の処理は変更していない。

## 2. 本体の共有と型付け

前稿は束縛した結果の座標が葉である場合に限って、その座標を後続の式に公開した。
[build](../../lean/Yulang/DemandDagBuild.lean) は複合式にも番号を付け、
入力の番号と内部の番号を区別する。let の使用は評価済みの値を、直接適用は
引数の計算を、再開は処理対象の結果を参照できる。組を指す参照からの
[射影](../../lean/Yulang/DemandDagSelect.lean) は定義を最大一回引き、
選ばなかった成分の型付け条件と効果も残す。

* [pin](../../lean/Yulang/DemandDagPin.lean) は複合座標だけを参照に変える。
  [索引のキー](../../lean/Yulang/DemandDagKey.lean) は直下の参照、組・合流・タグの区別、
  タグ名、行の形と参照を記録する。候補の定義から同じキーが得られることを再検査する。
  比較できない形、例えば非空の具体行、境界、マスクは新しく登録する。
  同じ出力に至る二つの式でも型付け条件は各定義に残す。
* [Arena.Valid](../../lean/Yulang/DemandDagArena.lean) は、任意の入力への割当てを、
  全節点がその定義に等しくなる割当て v に延長できることを含む。
  [build_earlier](../../lean/Yulang/DemandDagOrder.lean) は各節点の内部参照が必ず
  それより古いことを構文に対して示す。入力や具体型はこの順序の制約を受けない。
* [pack_exact](../../lean/Yulang/DemandDagProject.lean) は本体の型付け条件 G を
  入力の検査に変換する。環境が一致し v が定義を満たすなら、任意の結果 c に対し
  `Typing(e,c) ↔ G(inputs v) ∧ port.read(v) ≤ c` である。
  [Summary.single_iff と Summary.check_exact](../../lean/Yulang/DemandDagMethod.lean)
  は確定した受理と棄却の双方を扱う。未対応の形、未解決の使用計画、予算超過などで
  判定が出ないときは従来の経路を残す。構成や判定の全域性を仮定しない。

## 3. 展開回数の上界

内部節点 i について「値の型が t 以下」または「行が r 以下」を一件の要求とする。
同じ i でも上界が変われば別件である。要求が表になく、その定義に戻って検査を
一段開いた回数を数える。成功した実行には棄却の判定を返した実行も含む。

[記号的な射影](../../lean/Yulang/DemandDagDischarge.lean) は、既に課した検査が
成立するという仮定を持つ。連言の右には左の仮定を渡せる。選言の両側は選言に
入る前の表から始め、どちらの追加分も外へ持ち出さない。自分の検査を自分で
正当化できないよう、定義の検査から戻った後で登録する。

[固定した入力での検査](../../lean/Yulang/DemandDagEval.lean) は、各要求について真偽を
記録する。失敗した枝からでも他の枝に事実を渡せる。連言と選言の両方で短絡し、
展開後の回路全体は構築しない。[Graph.measure](../../lean/Yulang/DemandDagFixed.lean)
は G に失敗したら結果の検査を作らない。成功したら G の成立から従う仮定を初期値とする。
ある入力で得た真偽を次の入力には渡さない。

B を、最初の要求を被覆し、定義を開いて現れる要求について閉じた有限列とする。
B は上界の証明のための量であり、実行時に直積を列挙する必要はない。

| 検査 | 条件 | 展開回数の上界 |
| --- | --- | --- |
| [記号的](../../lean/Yulang/DemandDagBudget.lean) | 最初の回路と定義の射影が連言 | B の長さ。重複のない B では最終表に登録した B の要素数に等しい |
| [記号的、最初の回路に選言が k 個](../../lean/Yulang/DemandDagBranches.lean) | 定義の射影は連言 | 初期表にない B の要素数 × min(最初の原子数, 1 + 2k)。係数 1 + 2k は達成可能 |
| [入力を固定](../../lean/Yulang/DemandDagEval.lean) | 定義が古い節点だけを参照。選言の位置は任意 | 初期表にない B の要素数 |

N をラムダ列の内側の本体の構文節点数、M を目標の値型の節点数とする。
[build_start](../../lean/Yulang/DemandDagLinear.lean) により構成に成功したとき、
登録数は N 以下、各定義の値の記号式は 3 節点以下、行の記号式は 6 節点以下である。
既知の型、既知の行はそれぞれ一つの葉として扱う。
[targets_test](../../lean/Yulang/DemandDagTargets.lean) は値の要求が目標の
組・タグ・和・交わりを下って得る部分型式に限られることを示す。
このリストの長さは M 以下で、任意の内部節点との組が閉じた B を与える。

[構成したグラフの定理](../../lean/Yulang/DemandDagProduct.lean) は、次の三つに分かれる。

* `Represents.open_work_le` は入力を固定せず、負の目標への値の射影を N × M 回以下とする。
* `Represents.value_work_le` は入力を固定したとき、任意の目標への値の検査を N × M 回以下とする。
* `Represents.output_work_le` は入力を固定し、[行の式](../../lean/Yulang/DemandDagRows.lean)
  が全て定数・参照・結合からなるとき、一つの結果への値と行の検査を N × (M + 1) 回以下とする。
  境界を逆に通したりマスクしたキーを許可行に戻したりすると、同じ節点にも異なる行が届く。
  この場合は B による上界を使う。

いずれも検査回路の構築・走査、G の準備と検査、構造部分型の比較、行の処理、
表の検索、独立の使用の回数、後段の探索を含む実時間の上界ではない。
[Seen](../../lean/Yulang/DemandDagSeen.lean) は平衡木で節点番号と深さ 3 までの
型のハッシュなどから候補を絞り、最後に型または符号付き行の構造的等しさを調べる。
同じ候補列に異なる要求が多数集まると比較回数は二次になり得る。
値の参照の共有はソースの重複箇所を読む費用も消さない。
入力の未確定な一般の選択、極性を外した条件 G の射影にも指数的な展開が残り得る。

## 4. 反例と照合

比較の起点は `d9f8d8c669`。[RunDag](../../lean/RunDag.lean) は核の式を構成して検査する。

1. 直前の二つの値を分岐で合流させる。二入力の後の合流数を n とする。
   [discharge_chain、tree_lower、same_test](../../lean/Yulang/DemandDagCost.lean) は、
   対応する依存関係を持つ任意の表について、整数の検査が n 回の展開で終わり、
   残る原子は 3 個以下であることを示す。木に置換した同じ検査は少なくとも
   2^⌊(n+1)/2⌋ 個の原子を持つ。18 段の木は 6,765 原子、グラフは 3 原子で、
   グラフは 1,024 段でも 3 原子だった。前稿の要約器は束縛を通せず保留する。
   木の個数は素朴に置換した場合の比較値である。
2. 同じ組を二度書く構文木と、let に束縛した組を二度参照する列を調べた。
   前者は深さ 12、後者は 1,024 まで検査した。登録数は各深さに等しく、
   左だけを再帰的に要求すると値の検査に残る原子は 1 個になった。
3. 初項を x、次項を `if true then (前項,x) else (前項,y)` とする。
   目標は T₀ = int、Tᵢ₊₁ = (Tᵢ, any) & (any, int) とする。
   要求側の交わりを型の和に置き換えた比較も行う。後者は §4.7b の極性を外した
   構造モデルのテストである。次の数は値の展開回数で、空欄の実行は省いた。

| 段数 | 未確定、交わり | 未確定、和 | 入力固定、和、受理 | 入力固定、和、棄却 |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 12 | 45 | 12 | 8 |
| 8 | 24 | 765 | 24 | 16 |
| 10 | 30 | 3,069 | 30 | 20 |
| 256 | 768 | | 768 | 512 |

[個別回帰](../../lean/Yulang/DemandDagExamples.lean) に加え、
[RunInterfaceChecks](../../lean/RunInterfaceChecks.lean) では 48 本体、1〜3 引数、
2 捕捉環境を組み合わせた。前稿は 204 件、今回の方式は 288 件を要約できた。
各 36 目標を四通りで参照器と比較した。参照器は型選択の穴に対して、頂型と
テスト用の有限行または空行を候補に使う。

| 使用の形 | 受理で一致 | 棄却で一致 | 参照器が保留 |
| --- | ---: | ---: | ---: |
| 単一の要求 | 2,231 | 8,107 | 30 |
| 同じ計算を二回使用 | 654 | 9,714 | 0 |
| 独立の具体化 | 885 | 9,483 | 0 |
| 使用計画の選言 | 2,596 | 7,742 | 30 |

参照器が判定した 41,412 件で一致した。保留 60 件は一致数に含めない。
独立の具体化だけが通る組合せは 231 件だった。

## 5. 再現

`lean/` で以下を実行する。

```sh
export LEAN_NUM_THREADS=4
lake build --wfail Yulang.DemandDagExamples Yulang.DemandInterfaceExamples \
  Yulang.DemandReuseCost Yulang.DemandPairScale Yulang.DemandComponentExamples \
  Yulang.DemandBoolean Yulang.DemandSpineSize Yulang.DemandSeparationCost \
  Yulang.DemandSymbolicExamples Yulang.DemandResolveExamples Yulang.DemandScale \
  Yulang.DemandExamples Yulang.DemandClosure Yulang.DemandWidth Yulang.DemandOptimality
for file in RunDag RunInterfaceChecks RunComponents RunInterface RunDemand RunResolve RunSymbolic; do
  timeout 120s lake env lean --trust=0 -DwarningAsError=true --run "$file.lean"
done
{
  sed -n '/^import Yulang.DemandSearch$/,/^import Yulang.DemandDagExamples$/p' Yulang.lean
  echo 'import Lean'
  sed -n '/^open Lean Elab Command in$/,/Axiom allowlist passed for .* from Yulang modules/{
    p
    /Axiom allowlist passed for .* from Yulang modules/q
  }' Audit.lean
  sed -n '/^#print axioms Yulang.Demand.Search.accept_iff_run$/,/^#print axioms Yulang.Demand.Interface.Dag.method$/p' Audit.lean
} | lake env lean --trust=0 -DwarningAsError=true --stdin
```

対象ビルドと七つの実行検査が通った。推論関連 131 モジュールとその依存先の
Yulang 宣言 10,318 件を対象に、非公開宣言も含めて許可する公理を
propext、Classical.choice、Quot.sound に限定した監査を通し、
主要 524 宣言の依存公理を出力した。全体の Lean CI、Rust の実行検査、
Yuami の実時間の測定は実施していない。
