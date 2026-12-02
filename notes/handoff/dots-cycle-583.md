# C583 | 直接再帰の正則主要型を元のソースから証明

## C582 の固定命題をそのまま閉じた

- **健全性と主要性を分けた。** `frozen_surface_recursive_principal_goal_holds` は不変の `SurfaceRecursivePrincipalGoal582`（blob c33f30f6de3759e52434b6d9e468f45126132737）を証明する。許容範囲の任意の File・Call・実 S1 Tape・実 S2 prefix と、元再帰 operand・実 RecTyping 行・raw ordinal 1 の record・元三辺を持つ入力について、1 個の実行可能な lowering が同じ ret/RHS/item と label を回復する。元の物理 slot への写像は単射で、辺リストと順序は一致。RHS → return の逆辺を足していない。
- **実際に計算してから比較する。** 元 operand が指す statement owner の RecTyping を選び、同一 owner の正しい行は同一であると示した。任意の物理番号と任意の field label に対し、実 `NestedValueSolver.solve` の cache と実 `RegularSchemeInference.infer` の scheme を取得。coalescing の有限 union/intersection を正確に読み、bottom instance が独立な一項再帰 record `T={field:T}` と全観測深さで相互部分型になる。元制約の全てを満たすことは既存の `infer_sound` から別に示し、任意の元の適合モデルの item に対する最小性は独立な最小 loop 補題と合成する。
- **型付け済み入力を外から要求しない。** `every_in_scope_recursive_operand_yields_the_entire_written_payload` は任意の in-scope の本物の direct call から、S2 の実装が生成する ordinal 1 と元の三辺の**順序込み**の `WrittenPayload` を得る。`inferWrittenRecursiveScheme` はその Tape から既存 solver を実際に呼ぶ。enum item は入らない。外部から渡した Tape に対する任意の checked 入口は既存の原本照合を先に行い、元の link があるのに全消去したものは受けない。
- **全 scheme と K2 用の断片での最小 instance は別。** 任意の自由パラメータから元制約のモデルができ、全ての対象 state 型・target layer に対して scheme の item instance と独立な元の制約の instance は同値。任意の §10.21 問題に最小 instance があるとは主張しない。この正の一項 record 断片に限る。
- **実例に適用。** 同じ完成定理を `[loop 0].show_pack ()` と `[loop 0].keep ()` の全入力前提に適用。双方が元 slot (36,37,43) と `next` の正則解を得る。`{tail: loop n}` 版では元バイトと record を両方更新し、実求解結果から別の field label を読む。実行監査では seed は再帰入口の外、ShowPack には lexical where が 1、Keep は 0、tail 版には 1 と確認した。

## 次の固定命題と検証済みの部品

- **観測商の要点。** 実求解の outer layer から field/子を読む。任意の label で物理 item → return、物理 return → return。item そのものに同じ物理番号へ戻る経路は無い。全深さで同じ観測を持つ return は循環上にあり、既存の quotient-aware `regularAt` は item を正しく真とする。後継番号を保っても item の label が変わると偽。重複項の子または label を一つだけ変えた形は decoder が読まない。読める二つの形は任意の子割当てで singleton record と相互部分型。これは I-114 の K2 に使う**値グラフ上の部品**であって、role call の拒否・選出ではない。
- **固定したが未証明。** `SurfaceSolvedWhereGoal583` は C582 と同じ任意の元入力で、同一 Tape から各原本 literal where を読み、すべての lexical probe を元の順序で漏れなく回収することを要求する。各 probe は元 where receipt、実 item、実 field、別の物理 return、同じ有限観測と循環を結ぶ。ShowPack の実一件・Keep の実ゼロ件・同じ child path をもつ実二親の各入力は固定命題の**全前提を満たし、同じ命題を仮定として実際に適用**した。二親版は全入力前提を Lean で証明。別途実行監査では solver が (40,41,47) を得て、元二親の ordinal と字句 span を区別した（この具体値は実行観測）。旧 authored frame との橋は**既にある pending** の位置と binder に限る。古い文脈の対応は全 raw model で recursive head を強制しない。
- **次の最短手順。** (1) 実 `inferWrittenRecursiveScheme` と既存 C580 の実 lexical read を同じ Tape で合成し、pointSlot が元 S2 item と一致することを示す。(2) scheme の観測部品で各 probe の必要十分を示し、凍結した命題を閉じる。その後、実到達 role 需要と優先順位へ接続する。今回は候補選出、言語可視 K2、NFR、署名付き lane、一般分散の端点は閉じていない。Keep が選ばれたとは言わない。

## Yulang2 との照合

`work/dots-audit` 55574b6052ef1534fd0fc36d6d3617ebede59a0e の `x-oracle.md`（0d75bdb801151589d5aeef453fd6b7dfa414baec）X8/X9 を照合。旧実機の exit 0 は `any -> {next: never}` と body で使われない旧 where の例で、正則 head に到達した K2 判定の観測ではない。新しい実機実行はせず、今の spec §10.21 と §6 の 2026-11-28 観測商および I-114 を根拠とした。新しい意味の選択はしていない。

## 独立再検証

- Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`。焦点依存の基礎ソース 4,742 blobs を前回公開の Git tree と照合。今回の 14 production・5 audit を含む manifest SHA-256 `d8d5de66080bf2a7f188f9d9ad144bdf4f3e5ac89b11a798a50a87cb27afb10f`。同一引数 `lean -j 1 --trust=0 -DwarningAsError=true` で新規ファイル全て exit 0。Audit から別 Audit は import しない。38 定理の公理監査は `propext`、`Classical.choice`、`Quot.sound` の範囲のみ。
- 公開前に別ルートで基礎の 67 モジュールを前回の可視 Git tree のソースから完走し、その他は同一依存キャッシュを使用した。一回目に一つの依存ビルドが SIGKILL になったため、完了済みのものを保ち処理を直列で再開し、最終 exit 0。これを全体 Lake build と数えない。全体の `lake build` / `tools/verify-lean.sh` は指示どおり未実施。
- 両中間公開の Lean は GitHub から取得し直し、blob ID と本文を照合して別ルートで再コンパイル。専用監査出力はローカル初回とバイト単位で一致。集約ファイルは import 追記のみで、全体ビルドの PASS は主張しない。

- 11:30 UTC 枠。記録開始 2026-12-02T11:25:52.501Z。封緘時 2026-12-02T12:16:02.534Z（50.17 分）。前回 C582 正常終了。正本 a42bcfac02c175e584ae0e18a448b766361a4755、常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-114 inbox 047f8bc41fc5cf813c5ddaa91494555e3b44cef9、終了時 ACTIVE。使用量枠は不明。
- 監査出力 SHA-256:
  - Cycle583I114ExecutableSource: 3a4eda8b3835a5020c941fcbf296e19da6c9eb6e4fe691bcc2d021b433c05a80
  - Cycle583I114SolvedWhereProjection: 5e232d14ddbc69be3db056c01920f40ac685e0023272c81ffb8a41edbfef68d7
  - Cycle583I114SolvedWhereRivals: e1ba35843e2a4bfd5bd2827d6d75e99017e3d3cf14552d3b48753971b27fab0c
  - Cycle583I114SourceInference: 5920799d74a1b283403947744fa75ec0963f359983c10117507987d65d1007ea
  - Cycle583I114SurfaceRecursivePrincipal: 5b3d877b24a7f8f795586fe6ad54f7b56d5422f30ce5fcbe01be11d44a028a44
- 中間 commit: d5fd7872a3c76cf6f3c8fa1b5883ba4ec203edb9、320c93a346a5df7a8b625ad9b0018d91a2a204af。work/dots-main のみ 24 差分。既存 Lean は集約 import の追加だけ。integration・spec・Rust・lakefile は変更せず、質問ノートなし。

- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursiveCache583.lean 137767f32d6d8f6d7759748df888fcee7c31a973
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursiveCoalesced583.lean 021118bce5b234caacb25329524f7e2a1b8ffd09
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursiveSource583.lean b68cbf4acb259169c80be1a93caa61d16acaaf48
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursiveWholeSource583.lean 14b8669cab9d97270ee561ba931385b015a1651e
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursiveAllInstances583.lean 92faf4bfe792f88ed3482b479f3b574c0b99829e
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursiveInference583.lean c0fd11dc22798435e553d33e27a8f2fe950306a3
- lean/Audit/Cycle583I114SurfaceRecursivePrincipal.lean 359fd1df6ca4cb2323f66319c65135331f6ba5ee
- lean/Audit/Cycle583I114SourceInference.lean 18d9f1b2109fce9742196a65f93d098f4eff3dcf
- lean/Yulang.lean edd09403f3e19eaa927e10ca3e40e9d887b5b287
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursiveSolvedView583.lean e2e3c0e902c84811bb0bcbe3a4db5c47bd0486a1
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursiveFieldSound583.lean 5016cae8f91b302a31ef86445c8ac39a218030b8
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursiveAncestor583.lean a237b389db1183d99e154d4bb972b7428541bbcc
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursiveRenamed583.lean 3f2ed7a87f46dc4f8f4532910718773066fa37c2
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedWhereGoal583.lean 0dc21094b0bb2915ca4f6267d33202e135d08978
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedWhereExamples583.lean 9fb943a34afd05e760997363211b3911030f136c
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedWhereFrame583.lean 3eba78dbe92391f4e57800ba43f5930b58db96b3
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSolvedWhereRivals583.lean aa341da00d78086d4ead9f413323518ab2b6fbe7
- lean/Audit/Cycle583I114SolvedWhereProjection.lean 4e8d059fa9b6318881d30cae4d8be61232777922
- lean/Audit/Cycle583I114ExecutableSource.lean 75124ede38e466223595f5230b72c90a93b5bad3
- lean/Audit/Cycle583I114SolvedWhereRivals.lean 5fcc3ffbf256bdf46be5d7dc111015d7977be98b
- notes/design/dots-cycle-583-regular-principal-and-demand-projection.md 2e2052c127e60c5a27e9076e69eed140d0c2fbff
