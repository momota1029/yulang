# I-111 S2 第一周：実 S1 tape からの構文型付けと raw 行

[固定 C570](dots-cycle-570-surface-a1-fixed-goal.md) の第二段を、同じ元 File・元 call・既に証明した [S1 エミッタ](dots-cycle-574-s1-emitter.md) に結ぶ。この周は `SurfaceS2Goal575` の固定と実入力への適用までで、一般の S2 生成器は実装しない。

- **入力と量化**: `∃ lower : Tape → Option TypedPrefix`。任意の same C570 located File、q、c に対して、仮定は元の `SyntaxScope f` と `CallAt f q c` のみ。`Emit574.emit f q` の実 S1 tape と独立 exactness、およびその同じ tape に `lower` を適用した出力と独立 `ExactPrefix` を要求する。CheckedTable、役割の先選出、typed author、成功モデル、G04/G07、signed lane を caller に置かない。
- **元 occurrence**: q、RHS 全体の span、末端の unit token の元 bytes と span、list receiver と値項の別 slot、戻りの str タグ、列挙タグまたは先行する再帰 binder の実読みを分ける。全 role 候補 `methodRoles` を元順から読む。 `rootRole = some (i,name)` は独立 `RootRole` と同値。曖昧でも tape と型付けの元情報を拒否する必要はなく、未決定の役割は `none`。
- **再帰・制約**: 各実再帰文について元 parameter 名・元の int 注釈 slice を読み、RHS slot と return slot を別に持つ。C570 `SourceEquation`、`SourceInterval` の両方向の集合被覆を要求する。RHS ≤ return は一方向。呼出し項の alias は return 側の別軸であって、逆向きの RHS 辺を作らない。候補表や任意の ambient 対称辺を入れない。
- **境界**: これは [spec §10.8.2 と §10.21](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/10-inference-core.md) の前に必要な written typing 導入・raw 生成の段。正則再帰 head の計算、モデルの有無、where で再帰 head を読んだ場合の K2 判定、Yulang の最終 checker の健全性はここに入れない。C570 `BodyExact` の引用 raw と、[spec §3.1](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/03-expressions.md) の補間で実際に必要な束縛・Display は別。[C574 境界対照](dots-cycle-574-s2-handoff-guard.md) の `"%{z}"` に型付け済み stamp を付けない。

I-112 に従い、実 seed、再帰 Keep、選出が保留の再帰 ShowPack、同名 method の実呼出しについて、同じ元の前提を Lean で確認した上で固定命題を適用する。S1 source の成果は変えない。
