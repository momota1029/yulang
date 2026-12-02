# C579 | 元 `where` の名目引数と、元制約だけでは決まらない子の型

I-111 / I-112。C577 の静的命題は変更せず、その次の小さい境界 `SurfaceNominalWhereGoal579` を **固定**した。任意の `f,q,c` に元の `SyntaxScope f` と実 `CallAt f q c` があれば、実 S1 tape 上の実行器から、元の literal where の証拠と両方向で一致する位置の列が得られる、という命題。固定周なので、普遍の存在・正しさはまだ証明していない。`seed_applies_the_entire_fixed_goal` は元 seed 全文の前提を同時に満たしてこの固定命題を適用し、非空の本物の正 receipt を得る。caller から候補選出・適合モデル・CheckedTable・ledger を受けない。

## 証明できた部分

1. `argument_exact`: 任意の raw 列で、物理連番 0 の左辺と unary nominal の頭が元 receiver slot と constructor に一致し、唯一の実引数が変数であるときに限り、その変数を読む。後続に正しい式があっても探し直さない。 `read` は同じ実 S1 tape から C576/C578 を呼ぶ。`original_functional_at_registry_ordinal` は元文字列・binder・role を固定する。元 where の順序・重複なしは exact static stage から保持し、GD₁ flag はこの元位置の列を変えない。
2. 元の seed、Keep、第三の再帰 show_pack、二つの同名 method role、同じ形の二つの literal where 親を確認した。seed/第三は同じ親で raw 0／receiver 42／item 43／registry 2／source 6／role 21／where byte [269,287)／binder 22／子 `[10,0]` を返す。Keep は成功して空。曖昧な root の静的位置は消さない。実 where rival は二つの親 ordinal 2/4 と別バイト範囲を保持する。同じ子 request を作れる場合でも親を同一視しない。これらは Lean の元テキスト/スコープ・tape と実装の検証であって、Rust パーサの新しい実行を主張しない。
3. `Operand579` は、任意のこの範囲の実 enum 入力について、元 enum owner・物理 raw 1・`.enumItem` タグ・constructor key を照合する。実 seed の where/enum は slot 43 を共有しても、証拠は raw 0 と raw 1 と別。元式は普通の `Read` に渡せる。他の行や constructor をその座に置いても読み直さない。 `OriginProbe502` の名目位置には渡せるが、G06 の record-tail locator の成立や C561 受理とは別。
4. `Recursive579`: 実第三の old raw は 37→36 と 36↔43 を持つが逆の 36→37 を持たず、slot 43 で任意の shallow head が観測できない。seed では nullary nominal が観測できるため、両者に同じ where receipt を渡す判定器だけでは区別できない。同じ raw equation 列と三つの bound を保つ状態では、第三で record `next` が shallow-readable になることと 36→37 を導けることが同値。
5. `Model579`: 第三の実 tape/prefix から得る全 ordinary rows を満たす解として、return/item が `any`、RHS が `{next:any}` の解と、一状態の正則 `T={next:T}` の解を全観察深さで構成。深さ 0 の record 観測で両者は非同値。元の片方向の subtype から型等式を作ることは普通の意味でもできない。これは独立の正則求解の接続の代わりではない。

6. `EnumRivalRegression`: 元 seed の代わりに `stone::pebble` を書いた全ソースも同じ where 位置を返す。一方、実 enum 元 owner 1 と key 17 が正しく変わり、独立に定義した元ソースの辞書では子が seed 実装から stone 実装へ変わる。新しい S4 の選出を実行したわけではない。原始 eq に別 constructor または別 value slot を置いた二つの対照も不受理を確認した。

## 残り

- 次周は固定 `SurfaceNominalWhereGoal579` を変えず、実 lower と `ExactStage`、元 root raw 位置、`matches_role_exact` から、元 where / parent role と全 receipt の両方向を証明する。
- その次は C456 の nullary compiler と正当な typed snapshot の接続、または物理的な read を別口にする厳密な意味・位置の橋。C561 主体の `PrecheckedHead`、被覆、全 `OriginalFiniteSourceStage561` と ledger は未完。空の authoredReads で元 seed の正例を消さない。§10.21 の独立な再帰推論、候補の三値 mark/選出、S4、K2、最終 NoFalseRejection も未完。I-108 の実端点と unused の決定は変更していない。
- 設計は [位置の固定](../design/dots-cycle-579-physical-nominal-where-readback.md)、[再帰・enum 観測の境界](../design/dots-cycle-579-recursive-where-observation-boundary.md)。最新 pin の [§4.5](../../spec/04-types.md)・[§6.3–6.4](../../spec/06-roles.md)・[§10.21](../../spec/10-inference-core.md) に範囲を合わせた。

## 検証と公開

- 対象: 07:30 UTC の枠。初回確認 07:31 UTC、automation に記録された開始 07:32:45.250282 UTC。開始から約 50.12 分。前回完了 fb47635488f021ad4ad89027db97f070d6e84212、統合 dafc59e8f459012345123c374858ff30c7712323、常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、inbox e0da31f94adb0cde3de7a2c04d7695322f89a893（I-113、終端も ACTIVE）。C572 の実パーサ 4 本 recovery 0 は同じ統合 pin の先行確認で、今回は新しい Rust パーサ検証を数えない。
- 公式 Lean 4.35.0（eb6cafb7290e8bd5f2937522d8d804f58f02bafc）で、固定された依存閉包 4,727 件（統合側と共通一致 4,697、作業枝固有 30）。同一の検証済み cache を 4,692 件再利用、35 件を一致するソースから再構築。新規 7 モジュールと独立 Audit 4 本について、公開 blob を取得した別の検索根で `lean -j 1 --trust=0 -DwarningAsError=true` を再実行、全 exit 0。計 59 項目、標準 propext / Classical.choice / Quot.sound のみ。signed lane、独自公理、穴埋めを使っていない。監督側の全体 build / verify-lean.sh は実行していない。
- Audit SHA-256: nominal `627218d6c2ccf342dc9433ca76303dbc71dc4462c8e2089eccc8e54d4873fa7c` (31)、enum `ac976a738f3e1d9909924a70585fd6a26a3a76089c825c8bb5f476ad53fa6341` (15)、models `505e5980e377c4784ef1fd8a8c030648bd811739e63dd57cc9a7c9dd7572f0a2` (8)、rival `35a3fd5db1c3c0b4ffca580f566faa726d617b2ac27ff4895efc99302233fede` (5)。
- 途中公開: `3d11a63808692b382ef14588f8ec9168ce82d649`、`3ad037d48749bf2e29b46a75a0c4024705059c4b`、`65abf064c9d363b933df1756dc42a8545f2d0607`。書き込みは work/dots-main のみ。共通 barrel は末尾の import 7 行のみ、他の Lean は新規。先行の凍結命題、仕様、Rust、他ブランチを変更していない。前回との差分は、次の14パスに、報告1と心拍2を加えた17パス。使用量は不明。

- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3NominalWhereGoal579.lean` `fe95a5a8cacfc79635be496738591d68691ba5ee`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3NominalWhereRead579.lean` `48674f09e8912955c7174a33e9741f076a923505`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3NominalWhereExamples579.lean` `fbdf8aacc1d54e9d166ce16fb5720bf59ede8d6f`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3NominalWhereOrder579.lean` `e440c399a47269e7dc34d33db351091535e5321b`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3NominalWhereRecursive579.lean` `838667d8b568a49b5e53623a2387b08b79ebc082`
- `lean/Audit/Cycle579I111PhysicalNominalWhere.lean` `a6fce20241d3b50a1031a4a218cfeaab05701be2`
- `notes/design/dots-cycle-579-physical-nominal-where-readback.md` `8df7bcb80b6b6683944826e0effeb0254f49b59a`
- `lean/Yulang.lean` `9ca48cacc260332715e6a17ff0a4226fcd105326`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3NominalWhereOperand579.lean` `adf2a476ca7cf276049e3935e16d671eb61b463b`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3NominalWhereModel579.lean` `05829f9e4d7a683642535bbb0999d854b7758c67`
- `lean/Audit/Cycle579I111PhysicalEnumOperand.lean` `7fe5a3ea86e1b0a0ef135c629f334e3481e916c3`
- `lean/Audit/Cycle579I111RecursiveOrdinaryModels.lean` `7171b76aa0191b1718bc1ed249991b5559fbc3df`
- `notes/design/dots-cycle-579-recursive-where-observation-boundary.md` `5ad6b5a5c05a0b4b36351c8af1d0c33be162aad7`
- `lean/Audit/Cycle579I111EnumRivalRegression.lean` `a7fabafb78b5a34b618d21d5db43ade85b356025`
