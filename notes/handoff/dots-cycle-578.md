# C578 | 元の宣言を実際に lowering し、旧 raw 位置まで保持

I-111 / I-112。固定 `SurfaceS3Goal577`（blob `354f12e034b4cf7e97e16bd343b9f47cb6bbb831`）は変更せず、実行器 `Lower578.lower` と `Lower578.frozen_surface_S3_goal` で **S3a を証明**した。任意の `f,q,c` に元の `SyntaxScope f` と実 `CallAt f q c` があれば、実 S1 tape、同じ tape の実 S2 prefix、その tape だけを受け取る実 S3a stage が得られ、四つの入出力および各 Exact 条件が同時に成立する。呼出し側は、認証済み表、候補の選出、動的 ledger、型の適合モデルを渡さない。

## 証明と実例

1. `Registry578.ordered_rows_total` / `ordered_rows_exact` は元 File の implementation 一覧を落とさず読み、元 source と registry ordinal を別に保つ。名前は元に書かれた role・method、enum、where の子 role へ結ぶ。失敗した行を filter で捨てず、構文スコープの下で全行成功を証明する。
2. `Shell578.exact_stage` は正確な metadata、同じ ordinal からの本物の GD1 検査旗、元の順序の依存型 `CheckedTable`、双方向で重複のない literal where、元の区間を供給する。旗が無いことを候補不一致とはしない。`Raw578.seeds_original` は元の receiver・enum item・recursive RHS の生成規則にその場でタグを付け、payload から後付けで出所を選ばない。
3. 正確な S1/S2 の readback で実 tape の計算を簡約して、五つの元入力に同じ `Lower578.lower` を適用した。seed の元順序・ID・文字列・GD1 を [(3,19,seed,true),(4,20,stone,true),(6,22,pack,true),(8,24,kept,true)] と計算。where は ordinal 2／source 6／byte [269,287)／role source 2／binder 22。raw tag は receiver／enum 0／recursiveRhs 9、区間は (37,36)。同じ head の別 impl を足すと ordinal 0/4、source 3/9、ID 19/25、本文 seed/shadow の両方が残る。
4. 一意に書かれた root role が実 S2 にある場合、`RawHandoff578.old_source_context_after_unique_written_root` で C570 の旧 `SourceContext` を構成し、`authored_equations_exact` で `AuthoredEquationEvent561` を raw の元連番に置く。seed の (raw ordinal,left) は (0,42),(1,43),(2,37) で、同じ scaffold に四つの旧 `CheckedTable` 行も同時に存在。二つの同名 method role では静的 stage は成功しても旧 root は none。選出を捏造しない。

## nominal where の次の境界

`SeedChild578` / `SeedInput578` は先に独立に検証済みの seed 参照 stage 上の局所検証。元 receiver の実 raw index 0 から slot 43 を取り、元 impl の literal where フレームが child [10,0] / ShowAtom / point (43,43,43) / output なしを生成し、元 request として辿れることを示した。元の child 頭は visible 0／authored 0／ID 19。enum の項式を raw 1・author 1 に置き、実 read の first と論理的な式 `Read` を確認した。静的 stage の実行結果にも registry/where/body の同じ射影を確認しているが、これを汎用の動的 where 生成器とは数えない。

- C498 の G06 は開いた **record tail** 用。位置が正しくても `list 'a` の名目引数には適用できず、任意のフレームで unary nominal head がこの reader に通らないことも証明した。
- 旧 `compileQuery` は nominal 解釈を必要とする。静的 C577 の `unclassified` を保存する限り、その metadata を参照する旧 query は **nullary application でも** none。seed では正しい候補位置・raw 式・実 Read があるにもかかわらず、準備表を取り替えてもその位置の `PrecheckedHead` と C561 authored input は得られない。`static_metadata_cannot_compile_a_nullary_old_query` は個別 fixture でなく全 exact C577 metadata に適用する。
- 動的な名目位置の独立な readback と、型付けされた新しい snapshot の正当化を別に行う。旧 C561 authored input の生成、全 `OriginalFiniteSourceStage561`、ledger 対応、S4、K2、最終 NoFalseRejection は未完。spec の判断を追加していない。関連は [実行器と旧位置の接続](../design/dots-cycle-578-s3-executable-to-original-author.md)、[二つの境界](../design/dots-cycle-578-two-nominal-handoff-gates.md)。

## 検証・公開

- 開始 2026-12-02 06:28:50.611730 UTC。直前完了 `0058da983bc81a7b60442b2f5cb7b05ddb50e419`、統合 `dafc59e8f459012345123c374858ff30c7712323`、standing orders `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、inbox `e0da31f94adb0cde3de7a2c04d7695322f89a893`（I-113、全面 STOP なし）。C572 の最新パーサ 4 本 recovery 0 は同じ integration pin の結果を再利用。Yulang2 の新しい挙動は主張しない。現 spec [§4.5](../../spec/04-types.md)・[§6.3–6.4](../../spec/06-roles.md) の構文／意味と、[§10.21](../../spec/10-inference-core.md) の未実施の求解を区別した。
- import 閉包は静的 4,398 件、C561 読み取りを含め 4,719 件（統合と共通 4,697、一致、公開枝のみ 22）。固定ソースから 27 件再構築、残り 4,692 を exact cache から使用。公式 Lean 4.35.0 release `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`。公開後の同一 GitHub blob からも対象 9 モジュールを `lean -j 1 --trust=0 -DwarningAsError=true` で再実行し、専用監査 3 本で計50項目。標準 propext / Classical.choice / Quot.sound のみ。全体の lake build と verify-lean.sh は standing orders により実行せず、監督側の全検証は未確認。
- 監査 SHA-256: executable `2f473d6add5e5acfc7c190f7c3d734e9cadaa6d20f166d2cf8d171fdf223d898`、raw handoff `fa34d040d21f789c0186cf141acf5b95de4bcd1e53350e0638ab1a99faae2b57`、nominal `53ec0a031cade6c49550dce7be9be6fd14342ade69bb1be0bbb8b2086238238c`。
- 公開: 静的 `75e7d77e05aad3e8f169ca038161db808073b2e2`、旧 raw `83739799d05ef21c51f964a540fa484f0812c9e0`、nominal guard `dbc611ff951a948b6253a21c8be753d7c5876e13`。書き込みは work/dots-main のみ。対象ファイルは以下（集約ファイルは import 9 行のみ追記、他は新規）。この報告と心拍二つを別コミットで閉じる。前回との差分は全18パス（Lean 13、設計 2、報告 1、心拍 2）。使用量は不明。

- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3Registry578.lean` `b02a037955fdb5e430267b20e29c327af4c4a5dc`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3Raw578.lean` `9c75c38e88ceb673c1adfdff9e8eba1c6a89acef`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3Shell578.lean` `33814ff235f3c29edc39358f73175b0eecc28c96`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3Lower578.lean` `6926d32cf19d460a3246631e4edf5c09e6f8976c`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3Replay578.lean` `45e397c9efd0a442ef23d86fbeadb4029f31011e`
- `lean/Audit/Cycle578I111S3Executable.lean` `5c3ea34502d2b3c3e4b28ea59f8dfc15568ab354`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3RawHandoff578.lean` `fcaf6ad4fc8f55b9f72f2080af1dd7e171318741`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3HandoffReplay578.lean` `3b3eb78dde85c47a1387ee307519c1c00d991d39`
- `lean/Audit/Cycle578I111S3RawHandoff.lean` `fbfcae485e418e61ea921774f86c41cf2ba0f3d9`
- `notes/design/dots-cycle-578-s3-executable-to-original-author.md` `7b7c791774b64ad99b5e57b00fa6bc4aa6ba420b`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3SeedChild578.lean` `3db769138e32c23163a64ff032c88c7249e0181c`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3SeedInput578.lean` `f5f0e6c5ccfff087b0aee02a133c77270690456e`
- `lean/Audit/Cycle578I111S3NominalHandoff.lean` `d68541783052a02a1f3a5d6accd7f6667cd444fc`
- `notes/design/dots-cycle-578-two-nominal-handoff-gates.md` `d6cab86b7aed8681e91c28e0ac7ea6eba2701002`
- `lean/Yulang.lean` `383e673390fa2433bb07c3f7e515f8ac2fdfc2c3`
