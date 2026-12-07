# C678 — I-143: 実際の保留からの再開を固定・検証

## 対象と凍結

初回の live `integration/m1-final` は `55e4be90f503d85dcbeb4ba6507d0b8c9c73b2f1`、Lean tree は `2f04d99a36301dc5135cb54c0d37ccefd314a414`。standing / inbox を読み、終了前にも blob を照合した。仕様は [§10.26.5](../../spec/10-inference-core.md#L921-L979)。I-142 の C677 健全性の報告後の、I-143 完全性の固定周（1 周目）。C675–C677 の固定入力・独立判断・実推論・定理は不変。parser/elaborator は境界の外で、参照先を持つ既存 `Input` が出発点。公開先は `work/dots-main` のみ。

- [最初の候補の固定と設計](../design/i143-c678-resume-freeze.md) — `de67909c025270e977f45d012314597735a23b4f`。実 `infer input` が返した `.deferred f` **だけ**を再開する。元から成功・拒否・不正宣言ならそのまま。正規化できなければ同じモデル集合を表す残余として返し、未検査義務を代替に混ぜない。候補・勝者・割当て・生成済み制約は呼出側の入力でない。
- `CompletenessContractI143C678 run`: 任意の scope 数、任意の `Input`、その `Admissible`、任意の宣言的に型付けできる結果について、**実返却に含まれる**一代替と、そこに許された行・値パラメータの一具体化を取り、具体化の値型と即時 effect 行がともにその宣言結果以下であること。保留の有無、求解成功、有限メニュー、具体化の制限を前提に置かない。`ResolvedRecursiveCoreCompletenessI143C678` は最初の `resume` をこの契約に代入する固定命題で、**反証済み**。契約の量化を狭めていない。主型性はこの命題に含めず、別の固定周に進む。
- `actualDeferred_exact`、`resumedDeferred_exact`、`resume_sound`: それぞれ元の保留と再開後の保留の全モデル、実返却したすべての代替の任意の具体化の健全性。宣言的判断は固定 C677 を再利用し、solver を呼ばない。

## 第一反例、別名の試行、残る反例

1. `echo` は元の実入口で代替なしの保留。自己比較の除去の後に既存極性消去で閉じ、最初の `resume` も実代替を1件返す。非関数リテラルに差し替えた AST は実際に拒否される。
2. 操作 arm を `(x,k)` にすると最初の候補は保留のまま。独立判断でこのソースのモデル集合を正確に計算した：最小結果は、値が `bool ∨ pair(⊤, ⊥ → bool ! [echo])`、**即時行は空**。継続を呼ばず返すので、`echo` は継続の潜在行に残る。この結果の反例と空の実返却を組み合わせた `frozen_candidate_refuted` はカーネル内で閉じた。
3. 別名の `ScopedTrial.resume` は固定候補を変更しない。下側の型制約を使うときは同じ値スロットへの循環参照がなく残りがその値について下向きなことをコードで検査し、元の行をそのまま保持する。次に、唯一の剛体局所型が `pair(a, a → b)` に現れ、定数部・継続の行・上限が外側の捕捉だと確認できた比較だけを取り出す。実際の `(x,k)` 残余では三つの値下限が縮約され、`pair(⊤, ⊥ → b) ≤ out` が残る。内側の行・値 witness を別の枝と共有させず、生きた選言の外へ移さない。この二つの pass は全割当てで厳密、残余と実返却についてカーネル証明済み。スロット置換の回数は当該純値 telescope の長さで決まり、呼出側指定の fuel や完全性の前提ではない。取りこぼさないという一般の fuel 定理は主張しない。
4. 別名試行では `(x,k)` の実残余が1節に正規化され、既存 solver が実代替を1件返した。内側の `⊤/⊥` は旧 `GoodAtoms` の構文では許されない。その条件を仮定せず、実際の剛体 worklist が初期状態で空なら既存 worklist と packed solver が独立モデルを回収することを証明した。今回その **実際の** 判定は `cbv` でカーネル検証し、`scoped_mixed_all` でこの一 AST の**任意の宣言結果**を実代替の具体化から計算の同値まで回収した。`echo_all` も同じ強さで成立する。
5. 逆順 `(k,x)` はこの試行でも実際に代替なしの保留。宣言的に型付けできることと空の実返却をカーネルで検証し、`Mirror.trial_refuted` はこの試行での一般完全性も反証する。順序を無視して型を同一視したわけではない。

## 仕様上のほかの対照

| 対照 | 確認 |
|---|---|
| `strip` / `strip2` | 両方実代替あり。純粋な bool 条件で同じ action を繰り返す AST の生成モデル集合は一致。補題は共通の action 行を任意にする。 |
| `both` | 元の実入口が2代替。実際の直接正規化の2節と構文検査を `cbv` で確認し、`actual_both_all` でこの AST の全宣言結果を回収。任意の共通の捕捉行 `f` について、二つの `g` の局所行を `flip`、`other` と別々に取った場合の結果を一つの実代替の具体化から回収する（具体化は捕捉行ごとに選べる）。単一の共通の主型や任意の let 相関の解消は結論にしない。 |
| `one` | 実際に返った代替から即時行が空の具体化を得て、同じものが `flip` を加えた即時行に弱化できる。新しい代替を足さない。 |
| `send` | 現行 C677 の effect キーは自然数で、量化された family の中心を行に保ったまま入力する構文がない。ground の例の列挙で代用しない。別の既存 generic `OperationKey` / `Directed` 上で、特殊化が選択的除去と可換であることと、零重みの元の出現すべてについて処理対象の membership を反映することが同値だと証明した。別々の中心が一つに特殊化して可換性が壊れる例も証明済み。記号的 `send` の実装や主型性ではない。 |


### 終盤の別名試作（固定候補の変更ではない）

[新しい試作](../../lean/Audit/I143C678MirrorNext.lean)に木 matcher を検査付きで接続した。この第三の試作が使う pass のモデル同値・残余・実返却の健全性を証明し、逆順の実残余も1節・1代替になることを検査した。さらに、実判定を `cbv` で確定し、`mirror_all` は**逆順の一 AST の任意の宣言結果**を実代替から同値まで回収する。第一・第二の候補とその反例はそのまま。試作は監査モジュールに隔離し、全 AST の完全性や主型性の新しい固定命題にはしない。[追加監査](../design/i143-c678-mirror-next-audit.txt)

## 次の実際の義務

凍結を保ち、鏡像の形を処理する新しい入口を別名で用意する。今回の `PairTreeExtrema` は、葉が剛体 payload・捕捉済み継続・固定値からなる任意の深さの順序付き pair 木で、型の上限判定には同じ全称型の両極 `⊤` / `⊥` の二試験で十分と示した。異なる規則で選んだ individual extrema を勝手に別 arm として扱わない。継続行が剛体値に依存すると二試験がともに通る反例もある。`PairTreeMatcher` は捕捉依存を構文で確認し、実 `(x,k)` と `(k,x)` の post-splice 残余について各1件の混合比較をカーネルで検出した。まだ既存試行に接続していない。この構文の実回収は上の隔離した試作で通った。次は試作をレビューし、複数の剛体型、捕捉と相関する選言、剛体 worklist が空でない場合に進む。記号的 family の追加では、既存 `OperationKey` と捕捉された中心／新鮮な中心の代入を区別し、捕捉の先走りをテストする。Rust、全言語、任意の環境・AST での完全性、主型性を証明したとはしない。

## 検証

公式 Lean 4.35.0（`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`）。fixed integration の focused 依存211 blob を照合。今回の focused targets の `lake --no-ansi build --wfail` は **228 jobs** 成功。各監査は `lake env lean -j 1 --trust=0 -DwarningAsError=true`、該当する実判定はカーネルの `cbv`、実行対照は `#guard`。**43 実行ガード、92 公理照会**。許容した公理は `propext`・`Classical.choice`・`Quot.sound` のみ。GitHub の固定 commit から各新規 Lean ソースを取り直し、その blob を照合して別の object directory で全新規モジュールを個々に strict 再ビルド、独立監査の出力も一致。巨大な `Yulang.lean` / `Audit.lean` の集約全体は再ビルド範囲外。追加で focused 監査をまとめてオブジェクトへ保存する試行は、容量不足で保存できなかったため合格に含めない。個別の証明・検査・照合はすべて通過した。再現用コマンドと blob pin は [検証 manifest](../design/i143-c678-verification.md)。

[初回監査](../design/i143-c678-strict-audit.txt) · [正確な mixed-pair の型](../design/i143-c678-mixed-shape-audit.txt) · [scoped 試行](../design/i143-c678-scoped-trial-audit.txt) · [回収](../design/i143-c678-recovery-audit.txt) · [実 mixed-pair カーネル](../design/i143-c678-kernel-actual-audit.txt) · [鏡像](../design/i143-c678-mirror-kernel-audit.txt) · [echo](../design/i143-c678-echo-coverage-audit.txt) · [both](../design/i143-c678-both-coverage-audit.txt) · [pair 木](../design/i143-c678-pair-tree-audit.txt) · [family](../design/i143-c678-family-transport-audit.txt) · [matcher](../design/i143-c678-pair-matcher-audit.txt) · [one](../design/i143-c678-one-coverage-audit.txt)
