# dots C692 / I-144 — 一般化した束縛、転送ラムダと残余の検査

- 開始: 2026-12-08T01:30:32.695Z。報告時刻: 2026-12-08T02:20:33.192Z（50.01 分）。
- 読み取り: `integration/m1-final` の固定 `81f3d9ce9f8682460bb8637e7a3661f1582c8533`、I-144 inbox blob `6be6251502c000e7ecf943215f1e2f01e314024b`、常設指示 `0f40b5deed9f1b398384c57bfd667ec4ca21bdbb`。途中で再読して変更なし。
- 公開先は `work/dots-main` のみ。固定 C692: `7c51cc2a41bceeaf91d3913634a846ead839ebb9`。中間検証: `420b46cf79d6edeadf891ca6acfb6f21179672e1`。追加成果: `2de6bb7756fe3c7131a3619ea61bd4dfac72a155`。集約追記: `b67319c691fd1cffe0187f98cd4979e731b2d301`。補足の内部試作: `69c1d1611b78f3bfb00da4828a729f67a1f80be5`、その集約追記: `3d9d4ac19ea5fe2f319b14b8efa7c4b78e8e7ccb`。
- C675/C677/C678、C690/C691、C692 固定入口・命題・証明と反証は変更しない。独立な `F` と `Typing` を変更せず、入力に推論済み候補や解を加えない。

## 達成したこと

1. **固定入口の多相 let。** `C692.lexical_call_least`は、任意の宣言表・型中心・保存された捕捉・任意の適格な局所呼び出しで、引数に最小計算があるとき、その最小計算を選んで元の body の型付けを再現できることを示す。これは RHS のクロージャー自体の最小型を仮定しない。`creation_at_least` の bottom は RHS 形成検査だけに使う。`PolyControls` の実入口は同じ捕捉を保存し、同じ `id` を Int と Bool で別々に具体化した。従来の逃げる関数値の対照は固定入口の (a), (b) を反証する。(c) の拒否健全性は保持。
2. **関数を値として返却。** 別入口 `Escape.candidate` で一般化された変数の出現ごとに計算パラメータを保持し、一つの記号的 indexed scheme を実際に返却する。捕捉（効果行を含む）は共有する。ペア・variant・branch・record・field・lambda・computed let を合成する。有限検査は指定された具体化を確認する。指定した引数が不適合であっても別の引数を排除しない。任意の arrow 検査は決定していない。
3. **残余の枝刈りと実再開。** `Prune.code_exact` は任意の scope、名前解決済み AST、対応する環境、型変数割当てと出力について、ラムダ RHS に対する重複した computed branch を落としてもモデル集合が変わらないと示す。`ClauseCount.branches_exact` は展開前に正規化枝の数を与え、`LambdaChain.normalisation_sizes` は任意の長さ k、宣言・環境・出力で、選んだ鎖が 2^k 枝から 1 枝になることを示す。実際の入れ子は 4 枝から 1 枝に減り、その 1 枝は 49 locals / 73 atoms。Bool を選んで実再開した `NestedClosed.actual_principal` は、その世界の全ての値型・行を実返却された一つの代替で覆う。上限や正規化不能は残余を保つだけで、型エラーにしない。小さい request 対照は unit payload で一つの代替、int への AST 改変で選んだ世界が空。
4. **転送ラムダの記号的な主型。** `PolyEta.all_typings` は任意の scope、宣言、保存／呼出側環境で、有効な参照先が一般化されたラムダの場合に限り、`g = \x -> f x` と保存された `f` の全ての計算型付けが一致することを示す。`AliasDepth.compile_depth` は一般化済みの首位束縛から任意長の鎖を扱い、alias 一段では具体化パラメータを増やさない。`AliasControls.actual_all_centers_principal` と `effectful_twice_principal` では、実入口 `AliasEntry.candidate` が以前の残余を受けて一つの scheme を返し、任意の意味論的型中心と出力について、独立な型付けとの同値を証明した。2 つの転送束縛を持つ AST では、別々の局所選択が捕捉を共有した二つのクロージャーを返す。有限検査では Bool 中心の選択は成立、Int 中心の同じ選択は不適合。同じ Bool 世界でも Int の捕捉選択だけは不適合になり、他の具体化が残る。未選択は保留。これは Bool 世界の ground 代替とは別の成果。
5. **残る差と次の部品。** `AliasBoundary.real_remaining_gap` の `g = \x -> (f x, x)` は `F` にあり、任意の型中心で独立に型付け可能だが、実入口は新しい型を返さず厳密な残余を保つ。全 F の (a), (b) はこの別入口でも閉じていない。`AliasRejection.actual_rejection_sound` は `F` 仮定なしに拒否の健全性を証明する。`NestedWitnessLexical.witness_result` は非転送の body でも、先に得た合成的 body packet と引数最小型の意味論的前提の下で、任意の宣言・保存／呼出側環境の局所呼び出しと、同じ捕捉を使う body witness の同値を示す。`lexical_two_witnesses` では最小引数すら仮定せず、引数と body の二つの witness を保持する。`formation_witnesses` は RHS 形成時に必要な witness を底で得る条件を与える。この非転送 body 自体は実コンパイラが計算し、任意の型中心・捕捉・引数に対する具体化がペアになるところまで検証した。ただし、異なる複数の保存クロージャーを一般に合成する実入口ではない。

6. **異なる捕捉を扱う内部試作。** +40 の公開後、同じ body witness を新しい slot にすり替える方法ではなく、各 slot が異なる保存クロージャーを持つ構造的な生成器を別名で検証した。`SavedPreview.value_exact` と `call_exact` は、任意の型中心・動的捕捉・結果に対し、選んだ slot の関数値／呼び出しの独立な型付けと生成された具体化を同値にする。コンパイル対象は変数・リテラル・ラムダ・ラムダ let・ペア・適用、整合する閉じた断片の再利用。`actualHetero_principal` により、以前の `g = \x -> (f x, x)` の実入力を、試作の入口は全型中心に対し一つの indexed scheme で覆う。これとは別に AST の RHS を `\x -> variant 17 (f x)` に替えると、`Remaining.admitted_gap` が全型中心での型付け可能性と実保留を確認する。これは F 全体を閉じず、固定済みの入口を置き換えない。[試作の範囲と検証](../design/c692-heterogeneous-preview.md)。

## 検証、照合、限界

- Lean 4.35.0、`-j 1 --trust=0 -DwarningAsError=true`。追加 Lean 47 モジュール（通常の公開46、試作1）、監査ソース5件。独立に再検証した公理質問 221 件、実行ガード 15 件。前周末との差分は、報告を含め70パス。公理は `propext`、`Classical.choice`、`Quot.sound` のみ。禁止の証明省略・追加公理はなし。
- 検証出力: [固定ソース一覧](../design/i144-c692-source-manifest.txt)（最初のソースと Audit の 50 blob の mode/SHA、試作は [別の2 blob](../design/c692-hetero-preview-manifest.txt)）、[最終監査の原文](../design/i144-c692-closure-audit.txt)、[設計と各層](../design/c692-alias-and-closure.md)。中間・最終の固定監査を公開された Git オブジェクトから再取得。集約は `lean/Yulang.lean`、`lean/Audit.lean`、`lean/README.md` の追記だけ照合し、新規 46 モジュールの一括 import を別途確認。再検証ログの最終行:
  ```text
  C692 PUBLISHED REPLAY PASS; 2de6bb7756fe3c7131a3619ea61bd4dfac72a155 -> b67319c691fd1cffe0187f98cd4979e731b2d301; 46 focused modules, 207 axiom queries, 13 executable guards.
  C692 SUPPLEMENT PUBLISHED REPLAY PASS; 69c1d1611b78f3bfb00da4828a729f67a1f80be5 -> 3d9d4ac19ea5fe2f319b14b8efa7c4b78e8e7ccb; 1 focused module, 14 axiom queries, 2 executable guards.
  ```
- 最初の無枝刈りの探索プローブは時間切れで停止した。これは UNSAT の根拠には使わない。正規化済みの検査は別に証明した。30 分の心拍は時刻通りだったが記録先の誤りを見つけ、正規パスに訂正し元の補助ファイルを復元した。
- 全 Lake build や `verify-lean.sh`、CI、Rust の実装、全構文の型検査は実行・主張していない。AST のパーサーと名前解決は信頼境界のまま。任意 Common 型を閉じた構文にした ground 再開を決定可能とはしていない。
- 質問ノートなし。次は (1) 同じ内部試作の構造規則として open variant・record などを加え、(2) 任意長の異種束縛と追加規則の合成を検証し、(3) 合成した witness の有限検査に対象外を明示する。使用量枠は不明。
