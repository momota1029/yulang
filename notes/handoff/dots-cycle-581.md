# C581 | list と実 enum の出所を固定。旧 compiler の共変 fallback とは分離

I-111 / I-112 の S3c（固定の周）。C577 の静的 metadata、C579 の固定命題（blob fe95a5a8cacfc79635be496738591d68691ba5ee）および C580 の証明をそのまま残し、SurfaceSourceTypedSnapshotGoal581 を固定した。**この命題自体はこの周に証明していない。** 既存の fragment のうち、一要素 list・元の literal where・無 payload の元 enum 値が交わる枝に限定する。

## 固定した入口と実適用

- 独立な WrittenTypeClass は、予約 list key と標準の型引数一個、または任意の実 statement ordinal にある enum 名・tag と型引数空列を分類する。固定命題では任意の File・key・分類について一つの有限 classifier がこの判断に iff で合う。さらに、SyntaxScope・元 CallAt・C579 Original receipt・書かれた enum の綴りを同時に満たすすべての入力で、元 S1/S2/S3 の同じ実行上で、型付きの二本の元 Eq row（親 raw 0、値 raw 1）と同じ物理点を返す。候補選出、CheckedTable、適合モデル、旧 compiler flags は入口の前提にしない。
- 実 seed の全前提を同時に示し、固定命題を仮定として丸ごと適用した。結論は非空の元 where 列と実 enum owner 0、point 43、および同じ分類器の list/seed 二型。元 impl が二つある対照を同じ固定命題に二度通し、実行の決定性から一つの同じ結果で親 ordinal 2・4 の両方を得た。元 method role が二つの別の実例でも rootRole = none のまま元の型付きリンクが得られる。
- 固定命題を仮定しない別監査では、seed の実テープに enum の元出所と Eq row 0/1、where の実点 43 が揃う。実 loop では同じ where receipt と list 型が残るのに、元 recursive item を enum として読むことはできない。これは再帰 head を言語が拒否するという意味ではない。

## 独立に確認した性質

1. **出所と型構造。** 任意の同じ元 key に分類は一つ。名前・tag だけの書き換え、非 enum の元 statement、recursive binder が enum を名乗ることは不可。分類の arity のグラフは C577 の originalConstructorShapes と iff で一致。ExactMetadata の declared/snapshot 行に同じ key・型引数があるが、どちらも未分類のまま。
2. **元候補の head。** 任意の exact S3 実 registry の元 impl ordinal に、その named enum owner または標準 list と元 binder を持つ head が残る。元 where では同じ親の registry ordinal、clause span、元 binder key および静的 list 型引数を確認。候補を選んでから型の出所を付ける方式ではない。
3. **元 bytes。** 実 enum read は、同じ名前と tag が書かれた実宣言の tape row と、実 call の item span の UTF-8 bytes の両方に戻る。元 named impl の実 S3 行も、元 S1 の rigidHead link と exact enum 行に戻る。文字数を byte 数に代用しない。これは型や候補の認証の補助であり、選出や K2 の決定ではない。
4. **旧 unary fallback の限界。** 現行 §6.3・§6.5 の標準 list は不変。C456 の unary fallback は、既存 legacyApply がないときは graph と runtime の両方に共変 [cov] を要求する。片方に正しく不変の引数が入った場合にコンパイルしないことを証明。list を共変と偽装せず、旧 invariant 経路の一律有効化もしていない。

## 残り

次周は同じ固定 C581 命題の証明に進める。(1) reserved list key と source ordinal を分け、元 enum statement を読む単一 classifier と iff、(2) 同じ exact tape で C579 の元 where coverage と S2 の written enum 由来を突き合わせる、(3) raw 0/1 と item point の一致を合成、の三段。旧 invariantNominal variant への正当な射影はこの後。一般 C561 StageCorrespondence/ledger、再帰の §10.21、候補選出、K2、最終 NoFalseRejection は未完。signed lane、unused、端点グラフの既定方針は変更していない。

- [固定境界](../design/dots-cycle-581-source-typed-snapshot-boundary.md)
- [元 head/旧 list の不足](../design/dots-cycle-581-source-shapes-and-legacy-list-gap.md)
- [宣言と式の byte の照合](../design/dots-cycle-581-exact-byte-ownership.md)

## 仕様・旧実機との照合

現行統合枝で §4.5（元 enum）、§4.6（標準 nominal list）、§6.3（literal where と実候補）、§6.4（method/role 候補）、§6.5（不変 list と cast）、§10.21（再帰の別段）を照合。C572 の同一 pin の Rust parser 再生（4/4、元括弧表記、recovery 0）を参照。新しい Rust 実行はしていない。Yulang2 は work/dots-audit の x-oracle.md（55574b6052ef1534fd0fc36d6d3617ebede59a0e、X1・X8/9・X12）を照合。旧 nominal list の宣言の受理や旧 named enum の run は参考資料で、標準 list runtime の同一性や K2 の一致とは見なさない。

## 検証と公開

- 09:30 UTC 枠。実開始 09:34:16.903115 UTC、封緘時 2026-12-02T10:24:27.714Z（50.18 分）。統合 dafc59e8f459012345123c374858ff30c7712323、常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-113 inbox e0da31f94adb0cde3de7a2c04d7695322f89a893。終了直前も ACTIVE。C580 は正常終了。cloud 起動後に旧 workspace のスナップショットしかなかったため、公開済み精密 tree から復元した。
- 公式 Lean 4.35.0（eb6cafb7290e8bd5f2937522d8d804f58f02bafc）。焦点の依存 4,743 件は exact Git blobs を照合。4,692 件の既存成果を再利用、51件は再構築して成功。C581 新規9モジュールと専用4 Audit は厳密検証、公開 Git blobs を取得し直した別根の再生も exit 0。lean -j 1 --trust=0 -DwarningAsError=true。全25問は標準公理のみ。sorry/新規公理/native_decide なし。全体 Lake build と verify-lean.sh は実行していない。使用量は不明。
- Audit SHA-256: 固定命題と実適用 (15) 0d4a9846715c7287d1fa5447a3b84c58eaa0778fe7f5c76c4b9bee433c3e284d / seed/loop (3) 071e9d6b2969c8f1644c7f677e48a3b63f496010ce28fdaeaf24817558b6512e / 元 registry (3) 8481279570fa0197ef33fb40c61a486977d7e638e1a41c84f201bdd145079220 / 実 bytes (4) 0b6824ff12ddff006141e814d3cee3acdc641985c0647d2407817ddd2402b02a。
- 中間 commit: ec3ea31e6bc7044ac562a72a0c30f13aee476d3d、eeefc848187948be2a130915c39aea7f654f263f、6a6c1c8abe5d6f81ddf411af4ab190232bb6e9f5。差分 20 paths。work/dots-main のみ。既存 Lean は集約 import 9行追記。統合・spec・Rust 変更なし。質問ノートなし。

公開ファイル:

- lean/Yulang/GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotGoal581.lean 7a53abfdcf190e3c6fe773fb3616090c8c5e37a8
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotChecks581.lean f928d68a9fa564e877e3644b7f0d937b59115eee
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotShapes581.lean 4cb6c4f85305e7aeea3067596e3cbf9c7ecb7988
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotPositive581.lean 26ce0609f9e94b8631b3d969d327ede9b20cc4f6
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotRivals581.lean eada6ae5ee30a2297b85574865d86301c4e64d1a
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotOldList581.lean f833f0c3b7ff340d435754131ed91b76495d75c1
- lean/Audit/Cycle581I111TypeSnapshotBoundary.lean 7e5e45b1ba672389e3eeab12a57cf03de87e5fb3
- notes/design/dots-cycle-581-source-typed-snapshot-boundary.md 7e9bfdc060590f38a0e5b2f75c4ad43ebfb9276b
- lean/Yulang.lean f5a6482638ced97fd2653de3ba4df3744694847f
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotTrace581.lean 23981979803b5f1129172ce2aec86e8c83fa988d
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotRegistry581.lean db914fe56669559737fd7418bae635d6c04d3905
- lean/Audit/Cycle581I111ActualSourceTypeTrace.lean 22b6ee5dea4401b0b9cdd4fc8f56b37e21b86c4a
- lean/Audit/Cycle581I111OriginalTypedRegistry.lean 8f39e12bd29974f0e22f16e4b4d009db142e64fd
- notes/design/dots-cycle-581-source-shapes-and-legacy-list-gap.md 413d47fbff5ace7ffedec0fda2f630f3d99aebbd
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotSpelling581.lean baf211f3657501d117a99564dee356d17e5d5919
- lean/Audit/Cycle581I111TypedSourceSpelling.lean 5f2618723837308ef450bf0993a712e0be74dcc2
- notes/design/dots-cycle-581-exact-byte-ownership.md a8a53cb8578a58e211cf184bf0d8be6b224af488
