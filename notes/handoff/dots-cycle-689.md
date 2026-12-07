# Yulang C689: family 引数を指定する前の推論返却（I-143）

## 得られた結果

- **実行される新しい Lean 入口。** `OuterAudit.actual_prevaluation` と `PlanPrincipalAudit.actual_symbolic_pair` は、元の名前解決済み AST と宣言参照から、型引数の割当てを受け取らずに記号的 scheme を返す。値の引数・結果と潜在 effect 行は同じ family 側の中心を参照する。単一の `send` から、独立の参照位置を持つ二つ以上の閉包の pair と、継続を呼ばない腕・リテラルで呼ぶ腕を含む木に広げた。旧 C677 の入口を変更したのではなく、作業枝に別の実行入口を追加した。
- **完全性と主型性の範囲。** `SymbolicTyping.complete` は、検査対象の同じ source を全 family 割当てで独立に型付けできる場合に、元の AST から返った一つの scheme で任意の結果を具体化と subsumption により覆う。`PlanPrincipality.exact_ready` は任意の検査対象木について、返却が成立することと、元の構文・参照の条件および全割当てが残余条件を満たすことの同値。`symbolic_principal` はその返却、任意の割当て・キー解釈・結果について、独立な生の型付けと返却された最小型からの subsumption が同値。符号付き行の数値射影には `codesFaithfully` を明記した。別名の family が一部の割当てで偶然一致するだけなら、広い scheme として返さない。
- **保留の正確さと再開。** `FamilyNormal.models` は、任意の検査対象木と割当てについて、残余条件を「宣言の同一性、連結成分内の型同値、成分ごとの下限の合併」と置き換えてもモデルを変えない。`AnchoredFamily.feasibility` と `AnchoredInterval.exact_interval` は捕捉された型を動かさず、外から与えた上限との共存も判定する。最小の実現例には合併型が必要なことがあり、その一例をすべての不変 family の具体化にすり替えると別の適法な行を失う。実結果を返す union 再開は `UnionPlanResume.returns_principal`。真に検査を通った保留と、満たす有限 primitive-union 割当てが前提である。

## 既存推論で見つかった反例と対照

- **最小の実 AST 反例。** `unit → (bool ∪ int)` の宣言で、継続に Boolean リテラルを渡す一つの腕。`MinimalUnionCounterexample.typed` と `raw_witness` は宣言の整形式と型が付く実例、生成式のモデルを検証。凍結実行が `rejected` を返すことは Lean の実行ガードで確認し、同じ AST を `unit → bool` に具体化した対照では代替が1件返る。正規化1節、行の前処理で1候補、packed solverで0候補。下側の矢印の反変な引数が `bool ∪ int` で、既存の子文法条件を外れる。閉じた拒否の等式をカーネルで直接計算したとは主張しない。
- **凍結版は触らず復旧。** `UnsupportedGrammar.residual_exact` は、このような旧拒否を作業枝で正確な保留として受け直す。`GuardedUnionBridge.residual_iff_returned_models` は、保留した元の式と、新しい検査後の結果のモデル集合が一致することを証明。旧 solver の成功済み代替は変えず、新しい戻り型を旧 solver の `Alternative` と見せかけない。一般の上側合併を `D ≤ A` または `D ≤ B` に分ける案は反例がある。
- **他の対照。** `StripModels.generated_equiv` は純粋な Boolean ガードで同じ action を分岐に複製した元 AST と旧生成式のモデル集合の同値を証明した。`PureBranchAdapter` は認識したもののみ元の再開入口へ渡し、effect を伴うガードは消さない。`CapturedBatch.all_uses` は任意回の元 let 使用が同じ捕捉行を保ち、新鮮な行を別々に使えることを独立な型付けで検証した。複数使用に対する旧 solver の追加試行はタイムアウトしたので、一般 readback を主張しない。構造型の ground 側は基本型・基本型のペア・基本型間の純粋矢印を区別し、宣言71に限る36種類すべてについて旧 infer の主型への接続をカーネルで検証した（二宣言をまとめた構造型全件の試行は未完了）。

## 検証・反映

Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc) を使用。`-j 1 --trust=0 -DwarningAsError=true` で 37 段階、48 モジュール、37 監査が通過。公開された Git blob から新しいオブジェクトだけを別作業領域で作り直し、各監査出力と集約監査がバイト単位で一致した。明示的な公理照会は異なる名前 291 件で許容標準公理のみ、実行ガードは 36 本。凍結ソースに変更なし。

- [焦点を絞った検証と全監査出力の案内](../design/i143-c689-focused-verification.txt) / [集約監査の出力](../design/i143-c689-Focused-strict.txt)
- [Git blob 照合表](../design/i143-c689-git-blob-manifest.txt) / [次の正確な義務](../design/i143-c689-next-obligation.md) / [旧推論器の合併型境界](../design/i143-c689-union-legacy-boundary.md)

最新の integration 固定は `55e4be90f503d85dcbeb4ba6507d0b8c9c73b2f1`、前周の起点は `80c87ff6a92d26fc8c68af48fbc9b368f49b8061`、検証済み作業枝は `f6d16b0c50c67e03810c601c3dfafd077c3099f8`。書き込みは `work/dots-main` の追加ファイルと集約の追記、心拍・周報だけ。全 Lake ビルド、全 `tools/verify-lean.sh`、Rust、Hosted CI は未実行。任意の解決済み AST、任意の環境に対する I-143 全体の完全性・主型性は未完了。

開始 2026-12-07T22:34:20.016Z UTC、周報の作成 2026-12-07T23:24:21.365Z UTC。
