# 生成側と要求側の直積を作らずに比較する

Status: Draft · 2026-12-31

[推論グラフ](2026-12-31-inference-dag.md) の続き。
[仕様 §4.7b](../../spec/04-types.md)、[推論の核 §10.1–10.3](../../spec/10-inference-core.md)、
[統合設計 §2、§6、§8](2026-12-15-unified-inference.md) を参照。
対象は名前解決後の [RecursiveEffects](../../lean/Yulang/RecursiveEffects.lean)
と有限な [SignedStructural](../../lean/Yulang/SignedStructural.lean) モデルである。
Lean の実行可能な [checkSigned](../../lean/Yulang/StructuralDecisions.lean) を切り替えた。
既存の部分型関係との一致には極性を仮定しない。

## 1. 制約を四つに分けずに扱う

生成側の和と要求側の交わりからは、全組み合わせについて成立することが求められる。
そこで、二つの列を持つ仕事を一つ作る。

```text
Cross(X, Y)  ≡  ∀ x ∈ X, ∀ y ∈ Y, x ≤ y
Cross([a | b], [c & d])  ↔  Cross([a, b], [c, d])
```

[front](../../lean/Yulang/StructuralBatchFront.lean) は左の和と右の交わりだけを開く。
左の底と右の頂を捨て、片方の列が空ならその時点で成功する。たとえば
`a | b <: c & d` の比較で、a と b が組を作り c と d が組を要求するとき、
次の二つの仕事を作ればよい。

```text
Cross([(a₁,a₂), (b₁,b₂)], [(c₁,c₂), (d₁,d₂)])
  ↔ Cross([a₁,b₁], [c₁,d₁]) ∧ Cross([a₂,b₂], [c₂,d₂])
```

ここで入力の組数や要求の組数を増やしても、子の仕事は二つのままである。
使ったのは全称量化と連言の交換、および構成子ごとの
[必要十分条件](../../lean/Yulang/StructuralForced.lean) である。
この交換は型の分配法則を新たに仮定しない。
特に「左右のどちらかの組でよい」という選択を要素ごとに独立させる根拠にはならない。

矢印でも同じ交換ができる。生成側を `Aᵢ !Rᵢ → Bᵢ !Sᵢ`、
要求側を `Cⱼ !Uⱼ → Dⱼ !Vⱼ` とする。必要なのは次の四条件である。

```text
Cross(C, A)      ∀ j i, Uⱼ ⊆ Rᵢ
Cross(B, D)      ∀ i j, Sᵢ ⊆ Vⱼ
```

[arrow_cross](../../lean/Yulang/StructuralBatchCross.lean) は値と行の両方で入力を反転する。
[rows_exact](../../lean/Yulang/StructuralBatchRows.lean) は全対象で確認した符号付きの
出現を保持し、残りだけを照合してよいことを示す。重みの異なる出現を同一視しない。

[同じ形に分けられない場合](../../lean/Yulang/StructuralBatchHeads.lean) も重要である。
頂と底の処理後、両列が空でなく、各先頭が基本型、組、タグ、矢印、左の頂、右の底
のいずれかなら、成功には全枝で先頭が揃うことが必要になる。基本型の名前とタグ番号も
揃わなければならない。この条件を満たさないと判明したら棄却できる。
レコードや逆向きの和・交わりの扱いが残る場合、一括比較は保留を返せる。

## 2. どの入力で、何が線形になるか

[solve_exact](../../lean/Yulang/StructuralBatch.lean) は任意の二列について、
答えが返ればその真偽が `Cross` と一致することを示す。
[regular_bound](../../lean/Yulang/StructuralBatchTotal.lean) では、
レコードを含まず、矢印の入力で向きを反転しながら生成側だけに和、要求側だけに
交わりが現れる任意の二型について、次を同時に示した。符号付き行は任意でよい。

* 一括比較が必ず真偽のどちらかを返す。成功例だけに限らない。
* その真偽は元の部分型関係と一致する。
* 外側の型ノードを開く回数は、二つの型木のノード数の和以下になる。

[visits_exact と step_cost](../../lean/Yulang/StructuralBatchCost.lean) が費用の根拠である。
各段で和、交わり、頂、底および先頭の構成子を読み、残った部分木を子へ渡す。
その段で開いたノード数と全ての子の木の大きさを足しても、親の木の大きさを超えない。
二つ目の子が短絡で省かれた場合にも、両方を数えた `fullVisits` で上界を取る。

この数は展開した木に対する構造上の訪問回数である。共有されたポインタの個数、
型の等値比較、リストの構築、行の要素照合、メモリ量や経過時間には別の評価を要する。
特に異なる行を多数比較する場合、出現の所属判定はリストを走査する。

## 3. 棄却時の短絡と一括比較を組み合わせる

[従来の規則探索](../../lean/Yulang/StructuralReference.lean) は、左の和の分解で失敗した後、
右の交わりの分解も試し得た。いずれも必要条件なので片方の失敗で結論は出ている。
[Focus.scan](../../lean/Yulang/StructuralFocus.lean) はこの再試行を省く。
各再帰で反射律を先に使い、矢印の入力型が不適合なら行の比較に入らない。
レコードは先に出たフィールドが勝ち、確認したラベルだけを集合に入れる。
可視フィールドの総サイズには [fields_size](../../lean/Yulang/StructuralFieldSize.lean) を使う。
現在も各フィールドの探索はレコードをたどるので、幅による二次の走査は残る。

[scan_bound](../../lean/Yulang/DemandPolarCost.lean) は、極性が揃えばレコードを含む場合も
一般探索が 0 回で、型の組を調べる回数が左右のノード数の積以下になることを示す。
極性が混じる場合の一般探索にはこの上界を適用しない。
[scan_plain](../../lean/Yulang/StructuralFocusExact.lean) と
[checkSigned_reference](../../lean/Yulang/StructuralDecisions.lean) は極性に関係なく成立する。

既定経路では、和・交わりの分解や組、タグ、矢印の内部比較が起き得るときに、
まず [7 回の比較](../../lean/Yulang/StructuralFocusProbe.lean) を許す。
単純な 2 対 2 の比較がここで終わる。続きが必要なときは
[15、31、63、… と増える予算](../../lean/Yulang/StructuralDispatch.lean) を使う。

1. [先読み](../../lean/Yulang/StructuralBatchBudget.lean) は型木の各ノードで 1 消費する。
   レコードまたは非空行を見つけたら、短絡する通常比較に戻る。両型が予算に収まれば一括比較する。
2. 先読みが予算切れなら、同じ予算で短絡する比較を試す。答えが出たらそこで終わる。
3. 両方とも予算切れのときだけ次の予算に進む。どの入口でも一括比較の保留は通常比較で解く。

最初に型全体の大きさを求める必要はない。停止の証明に使うサイズは実行時の入力に含めない。
予算増加の条件は「型の総サイズも短絡比較の必要回数も現在の予算より大きい」である。
`M = min(左右のノード数の和, 短絡比較の必要回数)` とする。
[charge_le](../../lean/Yulang/StructuralDispatchBound.lean) は、レコードなし・行が空の
極性付き比較について、この経路の費用を `7 + 3 × max(15, 4M)` 以下とする。
各ラウンドで先読みと短絡比較の両方に満額を計上し、一括比較が選ばれたときは
その構造上の訪問回数も加える。比較器全体の実時間の上界ではない。
非空行まで扱う一括比較の定理と、既定の経路が一括比較を選ぶ条件には差がある。

## 4. 関数本体からこの形を導ける範囲

[fragment_attempt と fragment_fixed](../../lean/Yulang/DemandDagComplete.lean) は
グラフ構築や要求の変換に成功することを前提に置かない。以下が入力に対する条件である。

* 名前解決後のラムダ列を集めた本体が [Scoped](../../lean/Yulang/DemandDagFragment.lean)
  に属する。変数、既知の捕捉、リテラル、空レコード、組、明示的な組の射影、タグ、
  分岐、let、ラムダの直接適用、操作要求、境界、ハンドラ、継続の再開を含む。
  一般の適用や任意の値の射影はこの十分条件に含めていない。
* 既知の局所変数は型付け環境と一致する。使用計画は
  [PolarUses](../../lean/Yulang/DemandDagUses.lean) を満たす。
  共有する束縛への要求は負、外側の束縛への要求は参照先が既知である。
  `no`、`done`、`joint` を扱い、使用計画そのものの選択や未決の穴は扱わない。

このとき、本体が変数一つの専用経路を除き、分岐と比較表の予算がどちらも 0 の場合を含め、
どの予算でも同じ真偽が返る。その答えが真であることと、共有する一つの計算で全使用を
型付けできることが同値になる。保留や一部の成功例だけを扱う主張ではない。

さらに、既知の捕捉が正で、使った操作が
[Signatures](../../lean/Yulang/DemandDagDirection.lean) を満たせば、
入力ベクトルは正、出力への要求は負の連言で、使用計画の検査は一度の固定入力の検査に帰着する。
呼び出す側が入力を要求して応答を作るのに対し、ハンドラの節は入力を受け取り、再開時に
応答を要求する。未使用の操作には条件を置かない。同じ操作を両方で使うときは両条件を要する。

[グラフ生成](../../lean/Yulang/DemandDagGenerate.lean)、
[格納した計算の具体化](../../lean/Yulang/DemandDagInstantiation.lean)、
[検査の停止と結果の存在](../../lean/Yulang/DemandDagTotal.lean)、
[参照をたどった先の比較](../../lean/Yulang/DemandDagScan.lean) を個別に示した。
特に、型付けの前提条件、出力の入力スロット、および参照先に埋め込んだ定数について
比較ごとに §3 の上界を得る。複数の比較を含む推論全体の線形性は主張しない。

## 5. 反例と実行検査

[棄却例](../../lean/Yulang/StructuralFocusSkew.lean) では
`S₀ = int, Sₙ₊₁ = Sₙ | bool, T₀ = str, Tₘ₊₁ = Tₘ & bool` とする。
旧比較器を一段展開した短絡評価のモデルは、左右がともに空でないとき
`C(n+1,m+1) = 1 + C(n,m+1) + C(n+1,m)`、端で `C(n,0) = C(0,n) = n+1` となる。
対角で `C(n,n) ≥ 2ⁿ`、短絡する新しい比較はちょうど `2n+1` 回。
深さ 8 では旧手順のモデルが 48,619、新しい単独比較のカウンタが 17 である。
深さ 1,024 で新しい単独比較は 2,049 回だった。旧手順の数値は計測値に含めない。

[受理例](../../lean/Yulang/DemandPolarTight.lean) では
`⊤ → Tagᵢ(int)` の和を `Tagⱼ(bool) → ⊤` の交わりに対して検査する。
各列で二つの異なる矢印は比較不能で、重複や包含で枝を減らせない。
左右の本数を p、q とすると、左に重ねた型で単独比較は `4pq−1` 回の再帰呼出し、
[一括比較](../../lean/Yulang/DemandPolarBatchTight.lean) は `4p+4q−2` 個の構造ノードを開く。
(p,q ≥ 1) のすべてで一括比較が保留なしで受理する。

[RunPolar](../../lean/RunPolar.lean) では、同じ矢印を左右均等な木にも組み替えた。
全行で既定の比較器が一括比較を選び、受理した。列の単位はそれぞれ異なる。
予算合計は 15 からの各ラウンドの許容量を一回ずつ加えた値である。

| 片側の本数 | 一括比較で開くノード数 | 予算合計 |
| ---: | ---: | ---: |
| 4 | 30 | 109 |
| 16 | 126 | 491 |
| 64 | 510 | 2,025 |
| 256 | 2,046 | 8,167 |
| 1,024 | 8,190 | 32,741 |

反対に、同じ部分木を左右で共有しながら 50 段重ねた和を `str & int` に対して検査した。
展開すると 2⁵⁰ 個の葉を持つ。予算合計 109 で早期棄却を選んだ。
長さ 2,048 の行を持つ矢印の入力不一致と、等しい複合型を組の内部で比較する場合も検査した。

決定的に列挙した 271 型の全 73,441 順序対で、既定比較・単独比較・旧比較の答えは
受理 9,576、棄却 63,865 で一致した。極性の揃う 39,601 組では単独比較の一般探索は 0 回。
一括比較単体は受理 1,745、棄却 25,625 で旧比較と一致し、46,071 組を保留した。
これには逆向きの和・交わり、レコード、重複フィールド、非レコードの末尾も含めた。
[使用位置ごとの検査](../../lean/RunInterfaceChecks.lean) は前稿と同じく参照器が
判定した 41,412 件で一致した。参照器が保留した 60 件は一致数に含めない。

## 6. 再現と適用範囲

`lean/` で以下を実行する。比較・構造の回数は決定的な検査で、時間の反復測定を含まない。

```sh
export LEAN_NUM_THREADS=4
lake build --wfail Yulang.DemandPolarBatchTight Yulang.DemandPolarExamples Yulang.StructuralDecisionExamples \
  Yulang.ValueBoundExamples Yulang.ValueInference Yulang.DemandDagExamples \
  Yulang.DemandInterfaceExamples Yulang.DemandReuseCost Yulang.DemandPairScale \
  Yulang.DemandComponentExamples Yulang.DemandBoolean Yulang.DemandSpineSize \
  Yulang.DemandSeparationCost Yulang.DemandSymbolicExamples Yulang.DemandResolveExamples \
  Yulang.DemandScale Yulang.DemandExamples Yulang.DemandClosure \
  Yulang.DemandWidth Yulang.DemandOptimality
for file in RunPolar RunDag RunInterfaceChecks RunComponents RunInterface RunDemand RunResolve RunSymbolic; do
  timeout 120s lake env lean --trust=0 -DwarningAsError=true --run "$file.lean"
done
set -o pipefail
{
  sed -n '/^import Yulang.StructuralReference$/,/^import Yulang.DemandPolarExamples$/p' Yulang.lean
  echo 'import Lean'
  sed -n '/^open Lean Elab Command in$/,/Axiom allowlist passed for .* from Yulang modules/{
    p
    /Axiom allowlist passed for .* from Yulang modules/q
  }' Audit.lean
  sed -n '/^#print axioms Yulang.Demand.Search.accept_iff_run$/,/^#print axioms Yulang.Demand.Interface.Dag.fragment_attempt$/p' Audit.lean
} | lake env lean --trust=0 -DwarningAsError=true --stdin
```

対象ビルド、8 本の実行検査、171 モジュールとその依存先を対象にした公理監査が通った。
Yulang 宣言 12,313 件について非公開宣言を含めて許可する公理を
`propext`、`Classical.choice`、`Quot.sound` に限定し、主要 673 宣言の依存公理を出力した。
全体の Lean CI、Rust の検査、Yuami の実時間計測は実施していない。

Rust の [行制約グラフ](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph.rs)
は未解決のポート間に辺を追加し、関数の入力は逆向き、結果と潜在効果は順向きに伝える。
また [数値の順序](../../crates/yu-core/src/recursive/branch/infer.rs) では
`int ≤ rat ≤ float` という昇格を扱う。ここで扱った有限モデルの基本型どうしは同名の場合に限り
比較できる。未解決の制約の伝播とこの数値順序を含めた対応は未証明である。
