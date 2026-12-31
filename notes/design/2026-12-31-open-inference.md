# 未解決の型変数を共有し、直積を作らずに解く

Status: Draft · 2026-12-31

[一括比較](2026-12-31-polar-inference.md) の続き。
[仕様 §4.7b](../../spec/04-types.md)、[推論の核 §10.1–10.3](../../spec/10-inference-core.md)、
[統合設計 §2、§6、§8](2026-12-15-unified-inference.md) を参照。
[SignedStructural](../../lean/Yulang/SignedStructural.lean) の有限な構造型と符号付き行を使う。
値を代入する前に制約を分解し、元の変数への代入ごとに成否を保存する。

## 1. 補助変数を一つだけ置く

`x | y <: u & v` から得る条件は、二つの生成元のそれぞれが二つの要求をともに満たすこと。
元の変数に何が代入されるかを決める必要はない。有限列 X と Y に対し

```text
Cross(X, Y)  ≡  ∀ x ∈ X, ∀ y ∈ Y, x ≤ y
             ↔  ∃ h, (∀ x ∈ X, x ≤ h) ∧ (∀ y ∈ Y, h ≤ y)
```

右から左は推移律、左から右は `h = ⋁ X` で従う。この存在量化は一つの比較の内部で閉じる。
別の比較にも現れる `x` の番号は変えない。異なる比較で補助変数を使い回すと、
それぞれの生成元に相手の要求まで課す恐れがある。

[OpenEdge](../../lean/Yulang/OpenEdge.lean) では、端点が変数または値変数を含まない項なら
一つの比較を `lower`、`flow`、`upper`、`check` の列に変換する。
一方が変数一個ならそこに直接つなぐ。同じ変数を要求する別の比較とも上限検査をまとめられる。
両端が閉じた一項ずつなら直接検査する。補助番号は比較ごとに予約し、不要な番号には辺を作らない。
[edges_exact](../../lean/Yulang/OpenBounds.lean) は、複数の比較にまたがる変数、重複、循環を許す。
各代入 `v` について、辺の解を元の変数に制限して `v` を得られることが、元の全比較の成立と同値になる。

### 辺数の下界

互いに異なる生成変数 n 個と要求変数 m 個を取る。符号付き行の次元とキー型は任意。
表現には変数間の無条件の部分型制約だけを使い、補助変数は存在量化する。
正確さは、**全ての元の代入**について拡張の存在が `Cross` と同値になることとする。

| 許す変数 | 必要な辺数 | 達成する構成 |
| --- | ---: | --- |
| 元の変数だけ | nm | 全ての組に直接辺を張る |
| 任意個の補助変数を含む、n, m ≥ 2 | n + m | 補助変数一つを通す |

[Exact.covers](../../lean/Yulang/OpenLower.lean) の証明では、
生成側 i だけを頂、他を底、要求側 j だけを底、他を頂とする。これで違反は (i, j) 一つ。
i を底に戻した代入と j を頂に戻した代入はともに解なので、それぞれ補助変数まで拡張できる。
前者の拡張で i だけを頂に変えると、i から出る辺が破れる。その行き先が他の生成変数なら
後者の解でも破れる。従って行き先は j か補助変数に限られる。j に入る辺についても双対に従う。

補助変数がなければ各 (i, j) が必要になる。補助変数があれば、異なる要求を二つ選び、
各生成元からそれぞれの要求または補助変数に向かう辺を数える。生成元を二つ選んで入辺も数える。
合計は 2n + 2m 以上で、各辺は高々二回しか数えられない。
[計数補題](../../lean/Yulang/OpenCounting.lean) と `star_exact`、`emitted_optimal` が
この下界と構成、実際に出力する本数を結ぶ。複数の比較を一緒に最適化する問題や
集合を直接引数に取る命令の下界はここから出ない。

## 2. 構成子の内側で極性を使う

入力は [TypeConstraintGraph.Problem](../../lean/Yulang/TypeConstraintGraph.lean)。
[front](../../lean/Yulang/OpenFront.lean) は生成側の和と要求側の交わりを開き、
生成側の底と要求側の頂を除く。生成側の交わりや要求側の和は選択肢に分けない。
[step](../../lean/Yulang/OpenStep.lean) は、両側の全ての先頭が組なら成分別に、
同じタグなら中身に、関数なら入出力の型と行に分ける。
関数の入力では型と行の向きをともに逆にする。
タグ名の不一致や変数と構成子の混在はそのまま保持する。
[compile_exact と check_exact](../../lean/Yulang/OpenCompile.lean) は任意の型と行の代入を扱う。
逆向きの和や交わり、レコードの末尾についても入力制限はない。

[pack](../../lean/Yulang/OpenPlan.lean) は一つの不等式を分解するたびに結果を三列にまとめる。
一列は行の比較、一列は辺に変換できる条件、残りは最後に検査する比較である。
構成子の中に値変数が残った場合は完全な比較を残しつつ、
[seal](../../lean/Yulang/OpenSeal.lean) で辺にできる必要条件も作る。

- 端点そのものが変数なら残す。内側にある値変数だけを、生成位置では底、要求位置では頂で近似する。
  関数の入力で反転し、行には代入しない。例えば `(x, int) ≤ y` なら `(⊥, int) ≤ y` が必要である。
- レコードは末尾の形を確認してからフィールドの値を近似する。重複ラベルの先頭優先を保つ。
  形が不明で閉じてもいない場合はレコード全体を底または頂で近似する。
- `Job.seal_sound` は元の比較から必要条件が出ることを示す。
  逆向きには元の比較を併置する。[projection_exact](../../lean/Yulang/OpenReview.lean)
  により、任意の固定行と値の代入ごとに、行の成立・補助変数への拡張の存在・残した比較の成立が
  元の制約系と同値になる。

### 分解の費用

N を全入力の `TyTerm` に現れる型ノードの延べ数とする。行の長さは含まない。
`compile_cost` は分解時の `frontAcc` の呼出数が N 以下、
`projection_size` は出力した辺の本数、残した比較の端点数、行の参照数の合計が 2N 以下と示す。
一つの関数の先頭から二つの行参照を出し、残した先頭からは必要条件と元の比較の二つを出せる。
子の分解には親で使わなかった分だけを渡す。
この計数は入力を木として見ている。共有した部分木を何度も指す DAG の異なるノード数や、
行の評価、型の比較、制約を解く全時間には同じ上界を置いていない。

## 3. 未知の型をどこまで解けるか

[solveOpen](../../lean/Yulang/OpenSolver.lean) は行の代入を固定し、有限な値の構造型を求める。
比較の間で同じ変数を共有する。返り値の意味は `solveOpen_valid` で定めた。

| 返り値 | 保証 |
| --- | --- |
| `solved v` | 元の制約を満たし、任意の解 w について各 i で `vᵢ ≤ wᵢ` |
| `unsat` | 固定した行の下で元の制約に解がない |
| `residual v` | v は全ての解以下だが、v 自身は解にならない |

辺から最小の代入を求め、元の変数に制限して残りを検査する。
生成側に正の位置、要求側に負の位置でのみ変数が残る場合、解を小さくしてもその比較は保たれる。
[Job.narrow](../../lean/Yulang/OpenPolarity.lean) はこの含意を関数の反変性込みで証明する。
この検査で開いたレコードは保守的に対象外とする。最小の候補でそのような単調な比較が破れたら解はない。
別の比較が保留でも、この棄却を見逃さない。残りの全比較がこの条件を通る
`completeFragment` では、解の存在・不在を両方向に判定できる。
たとえば `int ≤ x` と `(x, int) ≤ y` では、必要条件だけから作る y は小さすぎる。
ここで棄却すると、`x = int`、`y = (int, int)` という解を失う。

### 下限の到達と上限の検査

[solveSigned](../../lean/Yulang/ValueBoundSolvers.lean) と
[ValueInference.inferBranch](../../lean/Yulang/ValueInference.lean) を新しい経路に切り替えた。
`solveSigned_eq` は既存の `ValueBounds.solve checkSigned` と返り値が等しいことを示す。
従って、同値な型への置き換えを許さずに比較しても、下限の順序と重複が一致する。

1. [Reverse](../../lean/Yulang/ValueReverse.lean) で入辺を索引化する。
   一つの要求先から逆向きに探索し、訪問済みの変数の入辺は再展開しない。
   下限のない循環は底のままである。言語の弱い変数の既定値を変える規則は導かない。
2. [SeedIndex](../../lean/Yulang/ValueSeeds.lean) で下限を変数ごとに格納し、元の位置を添える。
   探索した変数の列だけを読み出す。非空の列をほぼ半数ずつに分けて併合すると、
   元の位置順で到達する下限だけが得られる。互いに無関係な変数の下限の全走査は不要になる。
3. [Grouped](../../lean/Yulang/ValueGrouped.lean) で同じ変数への上限を一つの交わりにする。
   最小代入で下限と変数間の辺が成立することを使い、直接比較と上限だけを検査する。
   [OpenMemo](../../lean/Yulang/OpenMemo.lean) は残した比較の値変数に遅延評価を一つずつ置く。
   [splitValue](../../lean/Yulang/OpenCheck.lean) は行だけに出る変数について値の探索を始めない。

要求先ごとに、到達する頂点と入辺、木による索引の参照、下限の併合と比較の費用がかかる。
異なる要求先の祖先が大きく重なる場合は同じ辺を何度もたどり得る。
返した代入の任意の読出しを全て記憶する仕組みもない。全要求先についての線形時間は未証明である。

## 4. 閉じた式から型付けの証拠を一つ得る

[Witness.infer](../../lean/Yulang/OpenSource.lean) は既存の
[Inference.Expr と principal](../../lean/Yulang/Inference.lean) を入力に使う。
問い合わせは空の環境で結果を一切指定せず「何らかの型付けが存在するか」とした。
この核の行の項は空・変数・結合だけである。[erase_rows](../../lean/Yulang/OpenErase.lean)
により、全スロットを自由に選べるとき、証拠の即時行と型内部の潜在行を一緒に空にしても
制約を満たす。外から結果や環境を固定した場合、あるいは効果操作を含む言語でこの変換を使う根拠はない。

[Search.visit](../../lean/Yulang/OpenSearch.lean) は各節を
[normalise](../../lean/Yulang/ConstraintNormalForm.lean) と同じ順で継続に渡す。
候補が保留なら次に進み、証拠を得たら打ち切る。全候補のリストを構築しない。
規則から生成する論理式そのものの大きさや、全ての候補を試す場合の指数的増加は残る。

制約の最小解が保留の場合は [propose](../../lean/Yulang/OpenWitness.lean) で
構成子を含む生成元の値を読み、受け取る各変数の候補に加える。
生成元が先に現れる順序を活かし、一回の走査で直前までの変更を後の比較に渡す。
複数の要求先に対しては同じ和を共有する。候補を全制約で再検査し、失敗すれば保留を維持する。
この補完に最小性や収束は要求しない。

- `found` は返した型と空の行で元の宣言的判断 `Typing` が成立することを保証する。
- `rejected` はどの結果型と行を選んでも `Typing` が成立しないことを保証する。
- `existence_iff` は必須フィールドだけを扱い全候補が `completeFragment` を満たすときの同値性。
  省略可能なフィールドを扱う `recordDefault` はこの入口で保留する。
  `Complete` は定理の前提であり、実行時に全候補を列挙して確認しない。

この入口の証拠は型付けの一例である。一般化された主型を求める
[SourcePrincipalInference](../../lean/Yulang/SourcePrincipalInference.lean) や
正則な再帰型を扱う既存の入口はそのまま残した。

## 5. 照合

[RunOpen](../../lean/RunOpen.lean) は二変数の 24 項から作った順序対と複数の制約を組み合わせた
720 系を扱う。各系につき 24 代入を試し、元の式を代入後に参照比較器で判定した。
入出力行の異なる関数、負の重み、重複フィールド、開いた末尾、逆向きの和と交わりも含む。

- 17,280 件で比較結果が一致し、3,070 件が成立した。返した全ての解も参照比較器で直接検査した。
- 構成子の内側から必要条件を足す前は 401 系が保留だった。追加後は最小解 225 系、解なし 366 系、
  保留 129 系。以前の確定結果は全て保たれた。保留中に成立する代入が 382 件あった。
  検体の中に解が見つからないことは棄却の根拠にしていない。

[RunOpenScale](../../lean/RunOpenScale.lean) の左右各 n 変数の比較では次の件数を得た。
最後の列は n ≤ 64 だけ既存の `splitInequality` を実行して照合し、それ以上は式から計算した。

| n | 分解時の型ノード訪問 | 生成した変数間の辺 | 元の順序対 n² |
| ---: | ---: | ---: | ---: |
| 2 | 6 | 4 | 4 |
| 8 | 30 | 16 | 64 |
| 64 | 254 | 128 | 4,096 |
| 256 | 1,022 | 512 | 65,536 |
| 1,024 | 4,094 | 2,048 | 1,048,576 |

各幅で最初の生成元に下限を付け、最後の要求先を通る例と矛盾する例も検査した。
長さ 1,024 の依存列の末尾への 1,024 個の要求が同じ一変数に集まること、
独立な 1,024 変数、循環、引数の反変性、行の矛盾、保留後の棄却も検査した。

[RunOpenSource](../../lean/RunOpenSource.lean) では恒等関数、適用、分岐、射影、入れ子の組とタグ、
同じ `let` を整数と文字列で使う例など 9 式で型を得た。3 式を棄却し、任意フィールドを保留した。
選択の短絡は、最初の候補が成功する 2⁵⁰ 通りの論理式と、保留の後で成功する論理式で検査した。

## 6. 再現と限界

`lean/` で以下を実行する。

```sh
export LEAN_NUM_THREADS=4
lake build --wfail Yulang.OpenSource Yulang.OpenLower Yulang.ValueInferenceExamples \
  Yulang.ValueBoundExamples Yulang.ValueBoundEliminationExamples Yulang.StructuralDecisionExamples \
  Yulang.TypeConstraintGraphExamples Yulang.TypeConstraintInferenceExamples Yulang.DemandPolarExamples \
  Yulang.StructuralFocusSkew Yulang.DemandPolarTight Yulang.DemandInterface Yulang.DemandDagMethod
for file in RunOpen RunOpenScale RunOpenSource RunValueInference RunPolar RunInterfaceChecks; do
  timeout 120s lake env lean --trust=0 -DwarningAsError=true --run "$file.lean" || exit 1
done
set -o pipefail
{
  sed -n '/^import Yulang.ValueBounds$/,/^import Yulang.ValueBoundExamples$/p' Yulang.lean
  sed -n '/^import Yulang.OpenFront$/,/^import Yulang.OpenSource$/p' Yulang.lean
  echo 'import Yulang.ValueInferenceExamples'
  echo 'import Yulang.TypeConstraintInferenceExamples'
  echo 'import Lean'
  sed -n '/^open Lean Elab Command in$/,/Axiom allowlist passed for .* from Yulang modules/{
    p
    /Axiom allowlist passed for .* from Yulang modules/q
  }' Audit.lean
  sed -n '/^#print axioms Yulang.ValueBounds.SeedIndex.select_build$/,/^#print axioms Yulang.ValueBounds.least_models_iff$/p' Audit.lean
} | lake env lean --trust=0 -DwarningAsError=true --stdin
```

対象ビルドと実行検査 6 本が通った。対象の公理監査は依存先と非公開宣言を含む
Yulang 宣言 8,767 件で `propext`、`Classical.choice`、`Quot.sound` だけを許し、
99 宣言について依存する公理を出力した。既存の `RunPolar` は 73,441 組、
`RunInterfaceChecks` は参照器が判定した 41,412 件で一致した。後者の参照器の保留 60 件は除外した。

検証したのは有限モデルの Lean 実装である。Rust の
[行と値のグラフ](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph.rs)
や [数値の昇格](../../crates/yu-core/src/recursive/branch/infer.rs) は変更していない。
有限モデルでは異なる基本型間の昇格を扱わない。
全体の Lean CI、Rust のテスト、Yuami の実時間計測は行っていない。
