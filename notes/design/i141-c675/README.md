# I-141 C675 固定計画：解決済み小核の推論（健全性のみ）

入力は参照先を保持する糖衣除去済みの再帰式、閉じた型構文で記された有限の外部値／computation 環境、有限の operation 署名表。de Bruijn の変数スロット、field/variant の label、operation 表の添字とその宣言済み effect key は名前解決の結果。効果境界と handler の permission は書かれた効果注釈／局所実行の境界情報 (spec 5.4–5.5) で、選出結果や型制約ではない。候補、solver の解、K2、辞書、生成済み制約、fuel、可解性は入力にない。外側の環境は閉じた注釈、内側の非再帰 let は値制限を保つ（両 branch を既存生成器に委ねる）。参照解決、elaborator、source から保護を選ぶ処理、実行時安全性は対象外。

AST は補助 constructor を足さず、Core.Expr / CommonEffectRecursiveSource.Expr から I-141 の constructor だけを分離する。中核の計算型は既存 Common の値型と符号付き述語行。独立な型付けは CommonEffectRecursiveSource.Typing を単に解決済み構文・環境に適用したもので、生成器・前処理・solver を参照しない。body を穴として渡す一段規則ではなく、すべての本体が同じ AST で再帰する。

- spec 10.2, 10.5.1, 4.7–4.8: var, literal, lambda, computation application, let, branch, pair/fst/snd, empty record/record/field, variant。引数を先に CBV 実行する規則は使わず、関数に渡す computation の行と結果行を分ける。branch は union、record は幅・先頭 field。
- spec 5.1, 10.5.2: request は payload の行に宣言済み head と追加行を加える。operation-local 値変数の量化と kind は既存のまま。
- spec 5.2–5.5, 10.5.2, 10.11: protect/release は即時の行だけ、catch は一つの完全 arm の解決済み operation。継続は action の元の行に戻り、両 arm の effect は residual の後に加わる。zero-local の forall は空割当てへの置換で除く。guard や非網羅パターンの handler はこの固定範囲外。

実際の推論器は recursive generate → 0-local universal の構文変換と既存 prepare → finite clause normalize → signed row/value の既存 packed solver。出力 slot から値型と行を同じ具体化で返す。処理できない残余は AST 上の失敗とは区別し、元の有限 formula を deferred として保持（型付けに成功とは数えない）。返却済み scheme は実 solver の自由パラメータ族で、外側に隠れた固有のモデル条件を課さない。現在の標準形で採用できるものだけを返す契約なので、全残余の正規形・一般的最小解・主型の方針は固定しない。RowFlowSchemes / CommonRowHeadSolver は右辺 variable/pure の普通行の exact な既存部品であり、保護・解除・残余まではそれで代用しない。共通の row carrier は Common.Row。平坦な必須部分は元 slot のまま CommonRowHeadSolver（RowFlowSchemes）へ渡し、空なら clause を先に落とす。通過後は平坦部分を削らず全 clause を既存 signed union compilation / packed solver に渡す。変換や選言がある原子は先行検査では保留するだけ。先行除外の必要条件補題は将来の完全性に用いる。健全性の推論経路は通過した full solver の値による。

固定する健全性: 任意の scope 数、上の入力、infer が返した任意の scheme、その scheme の任意の自由な値パラメータと行パラメータについて、返却を同じ組で具体化した値型・行は、宣言の意味解釈と入力環境において元の AST の独立な Typing を持つ。deferred / refused / malformed は結果 scheme を返さない。集合行の有限 support や環境の推論成功、solver の内部モデルは前提にしない。健全性の証明はこの固定後の周から進める。完全性と主型性は別の Prop で、残余や solver 方針が必要なら先に確認する。

根拠: integration 03a3ae5322bf2b41606a483bc93175f76b8ad680; spec 10.1–2, 10.5.1–2, 10.6, 10.11, 10.24, 10.26; spec 4.7–4.8, 5.1–5.5, 6.5; notes/design/2026-11-06-integrated-inference-plan.md, notes/design/2026-11-07-common-inference-refinement.md, spec/00-sources.md。I-140 と監査の名前解決指摘は保留。

## 仮定と出力の境界

- 外部環境の要素は閉じた型構文で宣言される単相 binding。式自身の値制限 let の poly branch は残る。外部の任意の既製 scheme を受け取る入口ではない。operation-local の値型は表の finite signature の変数で、行位置へ勝手に持ち込めないよう既存の kind チェックを経る。
- `Resolved.coreView` は既存 `Core.Expr` への構文上の表示。既存の共有 AST の handler 部に permission field が無く、別の契約へ持つため、この表示だけでは handler permission を忘れる。固定判断・推論は permission を保存する `embed` 経由。両表示の意味保存をここで主張しない。
- `eraseZeroUniversals` は局所値型変数が0個の場合の構文変換に限定。非零個の universal は既存前処理へ渡す。解けない universal 等の残余は deferred で保持し、拒否ないし解済み型に変えない。全ての入力について closed normal form が得られるとは言わない。
- 残余が取り除けた場合だけ、`infer` の実際の有限リストからパラメータ化された値型・行を取り出せる。健全性を空虚な成功枝にしないため、実際の正負 AST を同じエントリで実行した。flat 棄却は普通の下側の head と変数、上側が変数または空の部分だけ。保護・解除・residual や上側の join はこれで決めず、元の全制約は後段に残す。

## 次の周で行う証明の分解（この周は未証明）

1. `eraseZeroUniversals` がすべての割当てで意味を保つ。0-local の場合は `Fin 0` からの一意な割当てを使い、既存 `Formula.holds_rename` に接続。
2. 閉宣言と明示された有限環境から `declaredSignatures`・`declaredContext` と生成器の環境が同じであることを示す。成功分岐を解き、返された scheme の具体化から `CommonEffectPackedClauses.all_parameters_models` / `compile_reflects` / `pack_exact` で clause のモデルへ戻す。
3. `normalise_exact` と、必要な経路にだけ `prepare_exact` を使い、元の生成結果を得る。`generate_recursive_effect_exact` に渡して、結果 slot に対する `Declarative` を導く。flat 先行棄却が必要条件を保存する補題は、完全性または拒否の正しさのときの別の義務。

I-141 の完全性・主型性の定義は固定していない。solver の保留時期・残余標準形・不変区間・一般化時点を新しく選ぶ必要が出たら、既存出典に未決の実例を添えて固定の前に確認する。この周は既定の値制限と既存有限求解だけを使い、未処理の選択は residual に留めるため質問を増やさない。

## 再現した対照（通常動作を示す小さい実行で、一般の健全性の証明ではない）

| AST | 結果 |
|---|---|
| 恒等関数、同関数を effect 付き `coin()` に適用 | それぞれ返却あり |
| 上の application を純粋 computation のみ受け取る関数へ渡す | 拒否 |
| 関数位置だけを整数リテラルに置換 | 拒否 |
| shallow handler 内の通常終了は値を返し、処理 arm は真偽値を返す | 返却あり。純粋な受け手にも通る |
| handler を外して同じ `coin()` を純粋な受け手へ渡す | 拒否 |
| handler の arm が同じ operation を再送出 | 純粋な受け手で拒否 |
| `coin()` の unit payload を整数に改変 | 拒否 |
| handler から見えないように protect した operation | 純粋な受け手で拒否。同じ境界で release してから捕まえる版は返却あり |
| pair の射影、record の field、異なる二型で使用する let 恒等関数 | すべて返却あり |

Lean 4.35.0。統合の Lean tree `2f04d99a36301dc5135cb54c0d37ccefd314a414` の推移依存211ファイルと設定を元 blob に照合。それらから focused Lake `lake build --wfail +Yulang.I141ResolvedCore675:olean` が213 jobs、exit 0。新規専用 `lake env lean -j 1 --trust=0 -DwarningAsError=true Audit/I141C675.lean` exit 0、16件の実行結果と追加の固定対照を確認。4件の `#print axioms` は `propext`、`Classical.choice`、`Quot.sound` の部分集合のみ。全パッケージ、集約 Audit、Rust、elaborator、独立再構築は未実行。公理表示は固定した宣言と定義の依存を監査したもので、`Prop` の証明済みを意味しない。
