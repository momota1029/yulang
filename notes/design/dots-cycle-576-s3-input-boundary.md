# C576 → S3: S2 の閉鎖後に残る宣言・元イベントの境界

これは引継ぎメモであり、S3 の凍結命題・証明・実装ではない。C570 の最終命題、C573/S1、C575/S2 は書き換えない。

## 次の周の初手

1. inbox を再読し、`SurfaceS2Goal575` の実際の証明 `Lower576.frozen_surface_S2_goal` を確認する。次の命題の入力は同じ元ファイル・実 call と S1/S2 の**実行結果**。caller に任意の CheckedTable、既に選出された impl、capture、モデル、署名済み継続を渡してもらわない。
2. C570 の `RegistryRow` / `WholeRegistry` が要求するものを、S1 の `registryRead` と対応表にする。原 statement ID と impl registry ordinal は別。`head` には `HeadOf` の enum 名または実 list 型引数、`requirements` には元 literal where の `span.startByte` を残す。全 visible impl を並べ、同じ head の rivals を捨てない。assoc / outputBinders / child output はこの断片では空。
3. 設計上の CheckedTable と実 Lean の型を混同しない。既存の選択肢は `GeneralSourceMetadataBundle291.SourceBundle` の `registry`・宣言語彙と、実 `Declaration` に対する `GD1FixedGoal557.NamedFiniteShellFragment` / `verifyPositive558` の個別約束。後者の正の wire は**宣言に対する検査**であり、root/where の正の選出ではない。正の証明書無しを即座に宣言拒否の証拠にしない。
4. C561 の元イベントは `OriginalFiniteSourceStage561`。既存 `originalStageTable562` / `originalStageLedger562` は**正しく元イベントが作られた後**に使える。空 output の断片でも `authors`・元 where の位置・`authoredReads` を無条件に空にして被覆を逃れない。特に `whereLocations` の `AuthoredBodyFrame393` と `G06Location498` に必要な実証拠を先に照合し、位置の一致だけで authored としない。もし S4 の候補判定がなければ組み立てられない部品が見つかれば、別出力として境界を記録し、既にある元イベントであるかのように仮定しない。
5. I-112 の非退化チェックは凍結周に必須。seed で全前提を同時に満たす wire 入力と一つの literal where を見せる。Keep や再帰 where/同名 method rival では registry の行が同じように保たれることを候補選出と独立に確認する。

## S2 との切り分け

- `ExactPrefix` の `rootRole = none` は、**書かれた署名が単独でない**ということ。S3 は全 registry を供給できる部分と、`SourceContext` が一つの root role を要求する需要の具体化を分ける。元の `Binds` は matching method の行の存在を要求するので、実 scoped call で `none` なのは候補署名が 2 件以上のときに限る（独立な Lean 小試験、公開44件とは別）。root role none を成功済みの需要と数えない。逆に、元の registry 行をその結果で削らない。
- S2 の再帰 record RHS と戻り値は別のまま。実 C570 `SourceInterval` の下界と実 item alias だけ。再帰の観測 head は独立の spec §10.21 から後で導き、反対の辺・等式・ambient 中継を新設しない。
- S2 の checked 入口は同じ tape の健全性・完全性まで。CheckedTable や S4 の三値 mark、実 where の成功、K2、最終 NoFalseRejection を一つも認証しない。

参照: C570 `notes/design/dots-cycle-570-surface-a1-fixed-goal.md` の S3 行、`GeneralDeclarativeI65I74GD1FixedGoal557.lean`、`GeneralDeclarativeI65I74GD1Positive558.lean`、`GeneralDeclarativeI65I74OriginalSourceLedgerGoal561.lean`、`GeneralDeclarativeI65I74OriginalSourceLedgerProducer562.lean`。次の周で現行 inbox と integration の pin が変わっていれば、そちらを優先する。
