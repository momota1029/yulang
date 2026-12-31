# 複数の入力を記号化し、衝突する要求だけを一緒に解く

Status: Draft · 2026-12-31

[記号的な上下限](2026-12-31-symbolic-bounds.md) の続き。
[仕様 §10.1–10.2](../../spec/10-inference-core.md) と
[統合設計 §2、§6、§8](2026-12-15-unified-inference.md) に沿う。
対象は [RecursiveEffects.Typing](../../lean/Yulang/RecursiveEffects.lean) の
[符号付き構造モデル](../../lean/Yulang/SignedStructural.lean) での検査である。
名前解決後の式に対する型判断、値制限、行の順序は維持する。

## 1. 何を共有するか

[Parreaux, *The Simple Essence of Algebraic Subtyping*, §3.2.2 と図 9](https://infoscience.epfl.ch/server/api/core/bitstreams/afe084e0-0050-4542-99c7-c499d2fe1620/content)
の Simple-sub は変数の上下限を保持する。新しい上限を登録してから既存の下限と照合し、
下限の追加時は逆の処理をする。再帰的な伝播の途中で追加した境界が見えるようにする。
同論文 §3.3 の型の読み出しでは変数を使う位置の極性が効く。

この核では、目標の和を満たすためにどの矢印を選ぶかも変数間で共有される。
例えば二引数の関数に次の要求があるとする。説明では空行を省く。

```text
(int → str → (int, str)) | (str → int → (str, int))
```

関数が λx.λy.(x,y) なら、入力 X, Y の制約は次の形になる。

```text
(int ≤ X ∧ str ≤ Y ∧ X ≤ int ∧ Y ≤ str)
∨
(str ≤ X ∧ int ≤ Y ∧ X ≤ str ∧ Y ≤ int)
```

X の最初の下限と二番目の上限の衝突は式全体の矛盾を意味しない。
また X と Y を別々に選ぶと、最初の X と二番目の Y を組み合わせてしまう。
そこで上下限には外側の連言のどの項から来たかを付け、衝突を二通りに扱う。

* 必須の上下限との衝突なら、その原子を使う選択を消せる。
* 選択同士の衝突なら、選択を含む項を一緒に解く。項を結んでも型変数は同一視しない。

この解法では全ての枝に共通な変数間の到達関係を先に確定し、有限個の具体的な上下限を
一括して照合する。Simple-sub の再帰型、レベルによる一般化、型の読み出しは移植していない。

## 2. 一つのラムダ列を一つの式にする

[Spine.typing_iff と shared_iff](../../lean/Yulang/DemandSpine.lean) は任意の引数個数 k を扱う。
X₀ が最内側、Xₖ₋₁ が最外側である。どの入力にも値型と符号付き効果行の両方を割り当てる。
ラムダ列の本体 e がこの環境で計算型 B を取るなら、次の型を使用側へ渡せる。

```text
pure(Xₖ₋₁ → pure(… → pure(X₀ → B)…))
```

逆に使用側を満たす型付けがあれば、途中で拡大した型をこの形まで狭めても、
結果の共変性と使用要求の単調性によって同じ使用を満たせる。途中のラムダ生成は純粋であり、
入力の効果と B の効果は残る。

[describe_iff](../../lean/Yulang/DemandSpineGoals.lean) は要求の矢印を一段ずつ開く。
引数 a を負の位置から取り出して a ≤ Xᵢ とし、結果を次の段で検査する。
最後の出力の要求 B ≤ t はまだ一つの原子として保持する。和と交差は式の同じ位置に
選択と連言として残す。目標型の節点数を N とすると、この時点の式は高々 N 節点、
高々 ⌊(N+1)/2⌋ 原子である。原子一個の重みを保持する値型の節点数に変えても
重みの合計は N 以下であり、全ての段数で等号に達する型がある。
[describe_weighted、describe_tight、subst_weighted](../../lean/Yulang/DemandSpineSize.lean)
は複数使用の式への置換も扱う。行の内部、本体への置換、実行時間にはこの上界を使えない。

X を全て固定する。[directedMany_least](../../lean/Yulang/DemandSpine.lean) が使える本体では、
型付けが存在すれば最小の結果がある。各出力要求を「e を t で検査できる」に置き換える。
どの出力原子も使わずに式が成立し得る場合は、型付けの存在を取り落とすおそれがあるので
保留する。この判定では入力原子を全て真、出力原子を全て偽にする。それでも偽なら、
成功には本体の型付けが一つ以上必要である。その最小結果が成功した全出力原子に共通の
証人となる。[tests_iff](../../lean/Yulang/DemandSpineGoals.lean) がこの同値を与える。

[Plan.reifyMany_iff](../../lean/Yulang/DemandReify.lean) は本体の各検査から、
変数 i の使用要求 u を Xᵢ ≤ u に変換する。捕捉した外側の変数には既知の単相型を要求する。
使用側から本体までの計画の分岐を一つの予算で開き、未知の捕捉、型選択の穴、予算不足を
判定不能として残す。単一変数への変換と再帰処理を共有する。

[Spine.constraints_iff](../../lean/Yulang/DemandSpineProject.lean) は変換が成功したとき、
得られた式に解があることと、ラムダ列の一つの型が使用側の計画全体を満たすことの
同値を示す。外側の既知情報に適合する全ての環境に対する主張である。
この時点では各入力を別変数とし、入力間の無条件の辺を仮定しない。

## 3. どこまで分けてよいか

固定された前順序 g に対し、F(P) を「g の全ての辺を満たす割当てで正の式 P を満たせる」
とする。二原子 a, b が衝突するのは、一方が L ≤ Xᵢ、他方が Xⱼ ≤ U で、
i から j に到達でき、かつ L ≤ U が成り立たないときである。比較は値型と行の両方を含む。

**分割の必要十分条件。** A, B を原子の二つの集合とする。次の二条件は同値である。

1. A のどの原子も B のどの原子とも衝突しない。
2. 原子をそれぞれ A, B から取る任意の正の式 P, Q に対し、F(P ∧ Q) ↔ F(P) ∧ F(Q)。

[atom_sets_iff と merge_valuations](../../lean/Yulang/DemandIndependent.lean) で示す。
左右の解でそれぞれ真になった原子を集める。同じ側は同一の証人を持ち、
異なる側は条件 1 で両立する。この和集合の全ての上下限を
[Bound.eliminate](../../lean/Yulang/DemandInterval.lean) で満たせる。
真だった原子を保てば正の式の真偽は真のままである。逆向きには、単独なら必ず解ける
二原子を P, Q に選ぶ。衝突していれば同時には解けない。

「任意の式」の量化が重要である。例えば P = (int ≤ X ∨ str ≤ X), Q = (X ≤ int) は
衝突を含むが、最初の選択肢を使えば解ける。特定の二式に対しては、条件 1 がなくても
条件 2 の同値が成り立つことがある。

### 3.1 先に確定したことを使う

[trim_iff](../../lean/Yulang/DemandNeutral.lean) は底型と空行の下限を消す。
さらに全ての下限が空行なら、各変数の値型を保って行を空にしても、選んだ原子と
変数間の辺を保てる。この場合だけ頂型への上限を消す。例えば下限が (底型, [op]) で
上限が (頂型, []) なら両方とも残さなければならない。これは解の存在に対する変換で、
外部に公開する行を空に固定する規則には使えない。

[assume_iff](../../lean/Yulang/DemandAssume.lean) は外側の連言から必須の原子を集める。
選択の内部には入らない。必須原子が互いに矛盾したら棄却する。そうでなければ少なくとも一つの
必須原子と衝突する選択内の原子を偽にし、必須原子を真にして、真偽の定数を整理する。
残った式の原子は必須原子と衝突しないため、§3 の条件を満たす。残りを解いてから
必須部分と解を併合できる。これは一回の処理で、新たに露出した連言を固定点まで反復しない。

[Fixed.discharge](../../lean/Yulang/DemandFixed.lean) はラムダの孤立した各変数について
必須の上下限を索引化し、逆側だけを調べる。必須同士は下限からの向きだけを調べる。
必須原子が一つもなければ、この索引を作らない。

### 3.2 衝突から連結成分を作る

[Components.parts](../../lean/Yulang/DemandComponents.lean) は外側の連言だけを平らにする。
単一の項には分割用の走査を行わない。各項を頂点とし、どれか一組でも原子が衝突した
二頂点を結ぶ。選択の下にある連言は分割しない。

[Conflicts.finest](../../lean/Yulang/DemandConflicts.lean) は、計算した区分が任意の別の区分 f を
細分することと、f が全ての衝突を同じ区分内に置くことの同値を示す。
従って §3 の基準を満たす最も細かい区分になる。
[Grouping.group_iff](../../lean/Yulang/DemandGrouping.lean) と `parts_iff` は
全成分にそれぞれ解があることと元の式に同時解があることの同値を与える。
`parts_cost` は連言に対して加法的な任意の費用、例えば原子数について、分割前の値と
分割後の総和が等しいことを示す。

* [Buckets.collect](../../lean/Yulang/DemandBuckets.lean) は下限を到達先に登録し、
  上限を自身の位置に登録する。到達先 j の二つのリストの長さを Lⱼ, Uⱼ とすると、
  登録数は Σⱼ(Lⱼ + Uⱼ)、同じ成分の比較を省く前の候補数は Σⱼ LⱼUⱼ である。
  重複を含む長さは `lower_length` と `upper_length` が与える。
  変数が一つに集中すると候補数は二次になる。
* [Labels.link](../../lean/Yulang/DemandLabels.lean) は小さい成分の各頂点を大きい側へ移す。
  所属が変わると成分サイズが少なくとも倍になる。頂点数 m に対し
  `changes_le_log` が任意の辺列について各頂点の所属変更を高々 ⌊log₂ m⌋ 回とする。
  全頂点対の表や衝突した辺列は作らない。ベクトル更新時の複製や割当てはこの回数に含めない。
* [Components.solve](../../lean/Yulang/DemandComponentSolve.lean) は到達先の列挙と g の
  一致の証明を引数に要求する。ラムダの入力は各変数自身だけを列挙する。
  一般の固定辺は [Flow.graph](../../lean/Yulang/DemandGraph.lean) で循環も含めて扱える。
  `destinations` は到達表の全行を読むため別に変数数の二乗の走査がある。
  分岐ごとに異なる辺を全枝共通とすることはできない。

## 4. 検査器の入口と保留

[Symbolic.plan](../../lean/Yulang/DemandDecide.lean) は
[Spine.method](../../lean/Yulang/DemandSpineMethod.lean) を使う。
ラムダに結果を要求する位置と、引数型が未定な直接ラムダ適用で同じ処理を使う。
一つの矢印で最外引数が既知なら通常の処理に任せる。一入力の場合は前稿の
下限の試行を先に使い、それで決まらない場合だけ成分を作る。
多入力の場合は先頭のラムダをまとめて §2 の変換を試す。
旧方式 `Symbolic.method` と常に保留する `Method.skip` も比較に使える。

`Limits.forks` は計画の分岐を開く予算で、目標型に書かれた和の数は制限しない。
`maxPairs = none` は成分ごとに任意の有限式の探索を許す。`some m` は各表を m 組に
制限する。成分の根が選択なら各枝を独立に試せる。連言以下では前稿の一つの表に
収まるか検査する。成分が保留になっても、他の成分の矛盾で全体を棄却できる。
選択で保留の枝があっても、他の枝の成功で受理できる。
[limited_iff と decide_iff](../../lean/Yulang/DemandComponentSolve.lean) は
確定した判定に対して同値を与える。残った保留は従来の計画に戻し、型誤りとは扱わない。
`plan_iff`、`automatic_exact`、`resolve_resume` は引き続き同じ型判断、保留の意味、
候補追加による再開の一致を与える。

## 5. 一般入力で残る難しさ

[Boolean.typing_iff](../../lean/Yulang/DemandBoolean.lean) では閉じた式を **λx.x** に固定する。
n 個のブール変数に対する正負のリテラル、真、偽、連言、選択から作る任意の式 Q を扱う。

* リテラル i を一つの矢印にする。入力と結果は n 個の座標と末尾の整数を持つ入れ子の組。
  i では両端に正なら整数、負なら文字列を置く。他の座標では入力を底型、結果を頂型にする。
* 真を頂型、偽を底型、連言を交差、選択を和にする。行は全て空とする。

この目標型で恒等関数が型付けできることと Q の充足可能性は同値である。
真にする割当てがあれば、それを表す組を恒等関数の共通の入力と結果に使える。
逆に恒等関数の矢印の入力 A と出力 B には A ≤ B が必要である。
正のリテラル i の入力が A 以下なら i を真とする。負のリテラルも同時に通ると
その座標で整数が文字列以下となり矛盾する。A 自体が組の構文を持つ必要はない。

`target_size` による目標型の大きさは Q の節点数 + (4n+2) × リテラル出現数。
n ≥ 1 では恒真節を一つ連言すると、どの経路にも出力要求を置ける。
`symbolic_iff` は計画の分岐予算 0 で変換が成功し、得られる式の節点数が
Q の節点数 + 2 × リテラル出現数 + 8 になることを示す。ここには各原子内部の型木を含めない。
`method_iff` は表の制限なしで新しい判定が直接 `some true` を返すことと Q の充足可能性を結ぶ。

従って関数の短さ、引数の少なさ、行の単純さだけでは探索の難しさを予測できない。
この符号化は一般の充足可能性を含むことを示す。全ての解法に対する指数下界や、
言語全体の計算量分類は示していない。

## 6. 費用と実行例

[ComponentScale](../../lean/Yulang/DemandComponentScale.lean) の系列は n ≥ 1 個の独立した
三択を連言する。各選択肢は一つの下限と上限からなり、最後の変数だけ上限のタグを
循環置換する。最後の三択で各下限に合う上限は別の枝にしかない。
二枝を一つの表にまとめるため、三択一件の探索経路は二つになる。
Lean の定理では n を k+1 と表す。

[BatchCost](../../lean/Yulang/DemandBatchCost.lean) と
[ComponentCost](../../lean/Yulang/DemandComponentCost.lean) は
短絡を含む判定の一致と、実際に `Batch.solve` を呼ぶ回数を扱う。
`full_visits` は一括した場合の 2ⁿ 回、`separated` は分割時の棄却と高々 2n 回を示す。
`candidate_pairs` はこの系列の索引で上下限の組が 9n 件になることを示す。
各検査の表の幅、型比較、索引構築は訪問数と別の費用である。

[RunComponents](../../lean/RunComponents.lean) での計数を示す。一括と分割の判定は
同じ記号式を前稿の `Circuit.solve` と今回の `Components.solve` に与えたもの。
n が大きい例で一括探索を実行していない。

| 三択数 n | 一括の表・固定制約の検査回数 | 分割後の検査回数 | 索引の比較候補 |
| ---: | ---: | ---: | ---: |
| 2 | 4 | 3 | 18 |
| 4 | 16 | 5 | 36 |
| 6 | 64 | 7 | 54 |
| 8 | 256 | 9 | 72 |
| 16 | 未実行 | 17 | 144 |
| 64 | 未実行 | 65 | 576 |
| 256 | 未実行 | 257 | 2,304 |
| 1,024 | 未実行 | 1,025 | 9,216 |

別に、全引数を組で返す n 段のラムダを用意し、各要求で一座標だけを制限した。
受理と最終座標での棄却の両方について、計画の分岐予算 0、表の上限 0 で
`Spine.method` が直接判定でき、`Symbolic.resolve` と一致した。n ≤ 4 では
`Method.skip` の判定とも照合した。変換前の要求そのものがこの系列では二次の大きさである。

| 引数数 | 目標型の節点数 | 本体検査後の原子数 | 整理後の原子数 | 成分数 |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 71 | 24 | 12 | 2 |
| 4 | 239 | 96 | 24 | 4 |
| 8 | 863 | 384 | 48 | 8 |
| 16 | 3,263 | 1,536 | 96 | 16 |
| 32 | 12,671 | 6,144 | 192 | 32 |
| 64 | 49,919 | 24,576 | 384 | 64 |

さらに三つの集合を照合した。

* 二入力の組を返す関数について、引数・結果型や行の異なる 8 種の矢印から
  二つの二択を順序・重複込みで作った。4,096 件中、受理 2,350 件、棄却 1,746 件。
  通常の計画、分割前の式、制限なしの新判定、表上限 2 の検査器が一致した。
  表上限 0 で直接決まったのは 74 件で、残りにこの制限が十分とはいえない。
* 三変数で自己辺を除く全 64 種の有向グラフに、行、選択、矛盾を含む 8 種の式の
  順序付き二項連言を与えた。4,096 件中、受理 2,276 件、棄却 1,820 件。
  元の判定と整理・分割後が一致し、表上限 1 の確定分も一致した。
* 三つのブール変数で一つの割当てだけを除く節を八通り作り、その全ての部分集合を
  真理値表と §5 の直接判定で照合した。256 件中、受理 255 件、棄却 1 件。

[個別の回帰検査](../../lean/Yulang/DemandComponentExamples.lean) 75 件には
入力順、複数の使用、捕捉、行の負債、ハンドラ、予算切れ、成分間の保留、必須原子の除去を含む。

## 7. 再現と限界

比較の起点は `4b4748948a`。同じ Lean 4.35.0 の実行内で参照用の計画と解法を呼び出した。
サイズを変えたのは §6 の経路数と式の大きさの確認のためである。実時間の反復測定は行っていない。
`lean/` で次を実行した。

```sh
export LEAN_NUM_THREADS=4
lake build --wfail Yulang.DemandComponentExamples Yulang.DemandBoolean Yulang.DemandSpineSize Yulang.DemandSeparationCost Yulang.DemandSymbolicExamples Yulang.DemandResolveExamples Yulang.DemandScale Yulang.DemandExamples Yulang.DemandClosure Yulang.DemandWidth Yulang.DemandOptimality
for test in RunComponents RunSymbolic RunResolve RunDemand; do
  timeout 120s lake env lean --trust=0 -DwarningAsError=true --run "$test.lean"
done
{
  sed -n '/^import Yulang.DemandSearch$/,/^import Yulang.DemandComponentExamples$/p' Yulang.lean
  echo 'import Lean'
  sed -n '/^open Lean Elab Command in$/,/Axiom allowlist passed for .* from Yulang modules/{
    p
    /Axiom allowlist passed for .* from Yulang modules/q
  }' Audit.lean
  sed -n '/^#print axioms Yulang.Demand.Search.accept_iff_run$/,/^#print axioms Yulang.Demand.ComponentScale.separated$/p' Audit.lean
} | lake env lean --trust=0 -DwarningAsError=true --stdin
```

対象ビルドと四つの実行検査が通った。推論関連 82 モジュールとその依存先にある Yulang 宣言
7,313 件を許可リストで監査し、主要 270 宣言の依存公理を出力した。監査の対象には
非公開の宣言も含む。全リポジトリの Lean ビルドと監査は実行していない。

密な成分内では前稿の表作成や入れ子の探索が依然として必要になり得る。
分割前に逆向きの境界を照合する費用は増える。必須原子と残りの選択には別の索引を使う。
出力要求が多いと同じ本体を繰り返し検査する。計画への復帰時には試行した処理も費用に加わる。
全域での本体検査の共有や一般入力での実時間改善は未検証である。

ここで決めるのは解の存在である。公開する型・行と残余、辞書や診断、具体化後の変換先や
演算の昇格下限を再構成する部分は残る。Rust での実装、ソース全域の対応、再帰宣言、
[標準ライブラリを含む全宣言の測定](2026-12-22-inference-cost.md) はこの結果の範囲外である。
