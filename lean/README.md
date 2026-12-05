Warning: truncated output (original token count: 144545)
Total output lines: 4845

# Yulang3 型推論の形式化

このディレクトリは [`spec/10-inference-core.md`](../spec/10-inference-core.md) の核を Lean で検証する。古い型推論器や proof sprint は復元せず、現行仕様に対応する定義と定理を置く。

Lean は `lean-toolchain` の **4.35.0** に固定する。依存は Lean/Std のみで、Mathlib や外部 solver は使わない。

```sh
cd lean
lake build --wfail
lake env lean --trust=0 Audit.lean
```

## Core (M0)

[`統合計画の M0`](../notes/design/2026-11-06-integrated-inference-plan.md) に対応する。
`Core.Expr` は型・shape 添字を持たない共有構文で、全ローカル参照は de Bruijn 添字である。
operation/key/scope・float 内容・opaque atom の carrier は `Core.Signature` で指定する。
未束縛名は `free`、旧 named let の名前は復元用の hint として保持する。
ordered case の guard/default、単一/複数/部分 handler、nominal 構築 site、内容つき literal、
method 要求、cast site を表現する。旧 computation-argument の `app` と `strictApp` は区別し、
Multi の `.core` は `StrictApplication.compile` を経由する。

`Core.Typing model` はモデルの独立な構成子判断であり、旧型付けの存在で定義した関係ではない。
required-field と presence の carrier・判断は別に保持する（M1 の境界）。
下表の同値は任意の旧式・環境・結果について成立し、推論成功・solver 解・fuel は前提にしない。
定理名の接頭辞は `Yulang.Core` である。

| 接続・定理 | 示したこと | 示さないこと |
| --- | --- | --- |
| `Required.conservative` | 任意の model、捕捉された poly/signature を含む環境、式、computation について旧 `Inference.Typing` ⇔ Core 判断 | required-field への `recordDefault` 規則追加 |
| `Effects.conservative` | 任意の model・row view・署名・環境・式・computation について旧 `RecursiveEffects.Typing` ⇔ Core 判断 | 他断片との混合、operation-local 多相の統合 |
| `Qualified.conservative` | 任意の model・method table・role theory・環境・式・computation について旧判断 ⇔ Core 判断 | method lookup・辞書 elaboration の統合 |
| `Presence.conservative` | 任意の data 型環境・式・意味的結果型について旧判断 ⇔ Core 判断。strict な `recordDefault` を含む | required-field/regular 型との同一視 |
| `Data.conservative` | 任意の名前付き型環境を名前列と型列に分け、旧 `CaseDataTerms.Typing` ⇔ de Bruijn 化した Core 判断。shadowing・未束縛構文も量化の対象 | source の名前解決 pass の証明 |
| `Case.conservative` | 任意の `CaseTree.Expr`・環境・結果型について旧判断 ⇔ Core 判断。arm 順・guard・default・通常/variant coverage を保持 | scoped default への旧 CaseTree の意味変更、effect/cast を含む case 推論 |
| `Scoped.conservative` | 任意の環境・入力型・束縛型列について、具体 data default を持つ旧 scoped pattern 判断 ⇔ Core default で具体化した同じ汎用判断 | この module は pattern AST。全 source の pattern elaboration は含まない |
| `Resolved.operational_core` / `multi_core` | 任意の shape 環境・注釈付き式・結果 computation 型について、旧型付け ⇒ 同じ環境/結果型での Core 消去式の型付け | 両 AST とも同じ元の式への逆向きは不成立。lambda/handler/widen の注釈を消し、Core の subsumption も許す。`annotation_erasure_typed` / `annotated_not_pure`（Multi は `multi_` 接頭辞）で両方の反例を証明 |
| `Construction.conservative` | 任意の parameter 数・compatibility・registry・期待型・construction・plan について旧 `PlanTyping` ⇔ Core site の planner 判断。site 順・元型・parameter 割当てを保持 | 旧 module は式 AST を持たない。site の実式の推論/実行、nominal 値型の推論ではない |
| `Literal.conservative` / `matches_conservative` | 任意の float carrier・literal・kind について kind 分類と Core 判断が一致。任意の float 比較関係の下で matching も双方向に保持 | 旧 module は式型付けを持たない。Kind を言語全体の主型とすることや marker literal との統合ではない |
| `Block.definition_conservative` / `scc_conservative` / `generate_exact` | SCC は式の外。宣言 head と Core body を分離し、任意の旧環境・slot 割当て・宣言列で全 body 検査が同値。実際の同時再帰環境と旧 `generateSCC` の充足にも接続（後者は `EnvRel` 前提）。全注釈の局所値型変数も全称量化 | SCC 発見・求解・closure・一般化の統合、effect/case body の SCC 推論（M3） |
| `required_principal_exact` / `effects_principal_exact` / `qualified_principal_exact` | 既存の `EnvRel`（effect は `SigRel` も）の下で、任意の結果 computation について旧 principal scheme の充足 ⇔ 対応する Core 型付け | 混合 Core 全体の新しい scheme/solver ではない |

共通判断に対する実 `Core.infer`、主型性・拒否完全性・unsupported 不出現は下記の定理で閉じた。
現在は旧 presence 構文に literal・structural data・strictApp・単一 unguarded bind case・leaf を再帰的に統合する。
effects/qualified/一般 case/nominal を含む全断片の相互作用を、この入口で推論する主張ではない。
`cast` は site の構文のみで、統一した挿入/型付け規則は M4 に残す。
literal の静的基底型と presence は同じ Common carrier に接続した。float・nominal の planner 結果は未統合。
`Core.Expr.isValue` は旧 required/effect 判断用の構文検査であり、新構成子の値制限を決めない。

### M1: 型モデルの接続（部分完了）

`CommonFinite` / `CommonSyntax` / `Common` に、solver や型判断に依存しない具体的な
finite/regular presence carrier を追加した。exactEmpty、whole default、mask、関数と両行を
同じ構文に持つ。要求環境は任意の有限型または regular 型を名前で参照し、負位置でも同じ
環境を使う。型の順序と、strict な runtime data の読取りは分離する。
内部表現と代案は [共通モデルの設計](../notes/design/2026-11-07-m1-common-model.md) に記す。
定理の量化・前提と未完の補題、検証結果は [初回の実装結果](../notes/handoff/2026-11-07-m1-common-results.md) と
[復旧後の実装結果](../notes/handoff/2026-11-07-m1-common-recovery-results.md) と
[有限飽和・公開入口の実装結果](../notes/handoff/2026-11-07-m1-common-saturation-results.md) と
[全自由 scheme・共有 witness・標準形の統合結果](../notes/handoff/2026-11-07-m1-symbolic-results.md) と
[共通 Core 構文と関数 interface の拡張結果](../notes/handoff/2026-11-07-core-common-coverage-results.md) にまとめる。

2026-11-07 の [A1 完了結果](../notes/handoff/2026-11-07-m1-a1-results.md) で、
`CommonLegacySharedWitnesses.legacy_generated_shared_witnesses` と全旧 supported source の
`legacy_instances_reflected` を証明した。constructor 部分言語の前提はなく、指定された旧結果行を保持する。

復旧記録 §7 の現在の残りは次の通りである。下の歴史的な部品定理の表で「示さないこと」と
記す項目は、その定理単独の範囲であり、後続の統合定理で閉じたものを含む。

| 復旧記録の契約 | 現在の証明 | 残り |
| --- | --- | --- |
| 7.1 symbolic rigid 分解 | source/Core の全実生成 clause、独立 rows/values、同じ共有 ID で exact | この契約は完了 |
| 7.2 有限飽和・全 parameter soundness | optional 境界を含む実 worklist の停止・全 rigid 分解と、返却 scheme の任意行・型 parameter による全 Models | この契約は完了。分岐数・総実行時間の多項式上限は主張しない |
| 7.3 全 instance exactness | 全実生成 clause の任意独立 rows/values を、行の等号と全 compiled node の要求同値で回収 | この契約は完了。任意の手書き atom 列には別途明示した構文条件が必要 |
| 7.4 公開入口・決定46 | 残余のない拡張 `Core.infer` の主型性・拒否 iff / unsupported 不出現、旧 presence 入口の保存、旧 instance ⇒ 新 solved instance。全旧 supported source と任意旧結果で共有旧 witness を構成し、新 instance から同じ行・要求同値な旧 instance を回収 | A1 の契約は完了。任意の新 exact/default target への反映はこの契約の対象外 |
| 7.5 全 public interface 標準形 | 既存有限 constructor/scalar 文法に加え、任意の共通 curried depth・任意 arity・引数の正負共有を持つ variable-domain/scalar-result family の完全 code。実公開 instance と partial EOF も接続 | 一般 domain/constructor 結果、異なる depth、一般行式・弱さ・regular graph・nominal/role 義務をまとめた完全 encoding と全 inference/export/display 接続 |

| 共通 carrier の定理 | 示したこと | 示さないこと |
| --- | --- | --- |
| `Common.common_subtype_exact` / `common_arrow_iff` / `common_pair_iff` / `common_variant_iff` | 任意の共通 regular 型について、順序は全深さ・全 rank・任意の具体型環境・union-free 要求の受理の反転包含。任意の arrow 引数/結果（mask/default/regular block・自由 parameter の代入を含む）を4成分へ完全分解する。具体行の前順序・反対称性も証明 | 全 presence constructor の完全 inspector、全 source の solved infer |
| `CommonFiniteEmbedding.contextual_embedding_exact_at` / `contextual_embedding_exact` | 任意の行関係、旧有限型 S,T、任意 rank で、新環境の型を制限せず旧 contextual 比較との iff。新しい exact/default/mask 型を要求変数に割り当てても成立 | この有限定理単体での regular embedding や source 保守性 |
| `Common.contextual_embedding_exact` / `contextual_equivalence_exact` | 任意の旧 regular 型 S,T を新共通 carrier へ埋め込むと、全深さ・全 rank・全環境の新順序／同値が旧 contextual 順序／同値と一致する。旧 graph の有限観測を文字通り保存する | 新 presence solver の instance に対する旧入口の保存・反映 |
| `CommonSyntax.block_observe_exact` | 任意の有限 block・外部型・全深さで、共有参照を閉じた graph が元の観測と等しい。tail/default source/mask は同深さ、payload は一段下。default の初期 payload も一段下にそろえる | 任意の同深さ tail 循環をこの block 文法へ解消する compiler |
| `Common.exactEmpty_data_exact` / `width_data_exact` / `default_data_image` / `default_inhabited_iff` | 同じ common 構文上の独立 data 読取りで、exact empty と width を意味的に区別し、任意 source/fallback/result に対して whole default が既存 insertDefault の正確な strict image。present でも fallback を消さない | data 包含を producer 順序にすること、要求同値の data 集合への因数分解、関数 runtime の安全性 |
| `CommonFinite.mask_parameter` / `mask_composition` / `mask_required` | 任意の具体有限型・全 rank/環境/要求で独立 mask 解釈と一致し、外側 mask の合成は label の和。隠れた required head は width へ移り、payload の mask と外側 mask は区別される | 二つの既存 solver family の全入力接続 |
| `Common.common_mask_parameter` / `common_mask_composition` / `common_mask_required` | 同じ mask 法則を任意の共通 regular 型と任意の finite/regular 要求環境へ拡張する | record/default の未知 tail を含む全 compiler |
| `Common.exactEmpty_below_width` / `width_not_below_exactEmpty` | exact empty は width 以下であり、逆は成立しない。構文の不一致だけでなく要求意味でも識別する | runtime 集合包含と producer 順序の一致 |
| `Common.default_guarantees_field` / `default_exactEmpty` / `default_present_record` / `common_default_mono` | 任意の label・source・fallback で source が width 以下なら default は required label top 以下。source が exactEmpty の場合は record 構築へ、同名 head を持つ source は自身へ要求同値。全 source/fallback の比較で単調。payload/mask/regular graph を制限しない | 任意 target 比較の有限完全 inspector、present で strict fallback を実行しなくてよいという runtime 法則 |
| `Common.common_record_iff` / `common_singleton_requirement_iff` / `common_shadowed_head_equivalent` | 任意の同名 record 比較は payload 比較と同じ深さの残りの field／非自明 optional 要求へ完全分解する。required target の場合、tail へ同名 field の要求を戻さない。同名の内側 head は要求同値で消せる | tail を whole `Subtype` で比較すること、strict な field 式の評価省略 |
| `Common.common_mask_mono` / `common_mask_type_congr` / `common_equivalent_iff_masked` | 任意の共通型で mask は単調かつ合同。通常の要求同値と、全外側 mask 後の要求同値が一致し、自由 parameter に追加の mask 安定性条件を課さない | この法則だけによる全 source compiler |
| `CommonTailElimination.common_solved_instances_exact` | 任意の有限 positive 同深さ graph（ref/union/inter/mask、任意 Common 型の atom）と任意の独立割当てで、方程式成立 ⇔ ある制約なし Common 型 parameter から計算した解と各 slot が要求同値。成功・fuel・closed を前提にしない | 任意の subtype 不等式や whole-default source 方程式の完全 compiler |
| `CommonRecordTailElimination.compile_models_exact` / `solve_models` / `solved_instances_exact` | 上の graph に実際の record 構築を追加し、任意 payload と同深さ tail 循環を実 polynomial へ完全変換する。任意 parameter は解を与え、任意の独立解も回収する | payload 自体の未知 constructor 方程式、default source の未知参照、全 source principal theorem |
| `CommonPresenceTailElimination.solve_models` / `solve_retract` / `solved_instances_exact` | 任意の有限 graph の実 record/default/mask 方程式を解く。未知参照は同深さ tail と whole-default source に置け、循環も自由。payload/fallback は固定された任意 Common 型。Models ⇔ ある制約なし Common parameter の解と各 slot が要求同値で、どの parameter 割当てもモデルを与える。深さ・rank・外側 mask・観測をすべて量化し、内部反復数は有限座標から導出 | 同じ未知 graph の guarded payload/fallback/arrow 子への参照、任意の型不等式や全 source compiler |
| `CommonPresenceTailLayers.solveLayers_quote` / `solveLayers_map` / `solveLayers_evalAt` | 任意 payload index 型・有限 symbolic graph・Layer parameter・payload 割当て・深さで、実四 mode 反復と引用／rename／有限評価が文字通り可換。guarded 子と同深さ ref は別の参照種として共有 ID を保つ | この構文変換だけによる不等式の完全 inspector |
| `CommonPresenceTailRegular.solveBlock_models` / `solveBlock_retract` / `guarded_solved_instances_exact` | 任意の有限 graph・独立 Common 型割当てで、元の方程式 Models ⇔ ある制約なし parameter から計算した regular block の全 slot が要求同値。同じ未知 slot を guarded payload／fallback／負の arrow 子と同深さ record/default/mask tail の両方へ代入する。任意外部 state も許し、どの parameter もモデルを与える。成功・fuel・Closed を前提にしない | 任意 subtype 不等式からこの graph への完全 compiler、全 source の生成制約の求解 |
| `CommonRowTailInference.joint_instances_exact` / `solve_models` / `solve_retract` | 宣言した有限構文の任意入力・任意の独立行／値割当てで、Models ⇔ ある制約なし行・値 parameter の具体化が元の行と等しく、値が要求同値。別途、どの parameter 割当てもモデルを与える。行の右辺は構文上 var/empty、左辺は任意 join。record/default source の同深さ循環と、同じ slot の guarded payload/fallback/負の arrow 子を含む。symbolic layer 内の両 arrow 行は同じ row ID を共有し、無制約行も自由のまま | 任意の型不等式からこの構文への compiler、inspector が追加する全行辺の source support、全 source の生成入力がこの構文へ完全変換されること |
| `CommonPresenceInspection.common_inspect_exact` / `default_inspect_at_exact` | 任意の共通型・環境・深さ・rank・一つの観測について、実有限 DNF inspector が proper child 観測／負引数比較／行比較／role membership のみへ保存・反映する。default source を再帰展開し元の whole-default 比較を atom に残さない | 任意 target の全観測を一つの有限な subtype branch へ落とす `default_inspect_exact`、atom の全求解 |
| `CommonDefaultRequired.default_required_iff` / `inspect_required_exact` / `default_record_iff` | 任意 label/source/fallback/payload と任意 tail で、required／同名 record target に対する default 比較を、深さを一段ずらす optional-payload 条件と（有限な presence 判定または fallback≤payload）と残りの RecordTailLe へ完全分解する。required 版は実2 branch。source shape・成功前提は不要 | 任意 target への完全 inspector、未知 source slot の optional/presence 条件を制約なし family へ解消する compiler |
| `CommonDefaultBoundary.presence_does_not_erase_default` | 任意 label で、source が width 以下かつ required label top 以下でも、whole default を source へ要求同値で置換できない具体反例。optional payload の制約も残す必要がある | 正常な構文上の present head に対する `default_present_record` の否定 |
| `PresenceNormalForm.presence_normalise_exact` / `principal_clauses_exact` / `Clause.pack_exact` | 任意 model・実 presence Formula・自由割当てで、Holds ⇔ 計算した有限 clause の一つと局所 computation 割当ての存在。値と行を同じ slot として保持し、捕捉環境の EnvRel の下で全 source の独立 Typing と一致 | 原子制約の解消、局所割当てに条件を残さない全自由 parameter family |
| `PresenceNormalForm.closed_core_exact` / `closed_source_exact` | 任意 model・閉じた Core/source 式・任意結果について、型判断 ⇔ finite packed clause と全原子制約を満たす割当て。support checker・推論成功・fuel 前提は不要 | solved infer の principal/rejected/unsupported theorem。右辺の原子制約は未求解 |
| `PresenceSourceConstraintSupport.generated_row_shapes` / `generated_explicit_rows_supported` / `generated_explicit_rows_models_exact` | record/default を含む全 source の実生成式の全 clause で、明示 row atom を実 RowFlowSchemes solver が扱える。任意行代数・任意独立行解に対し、自由 parameter scheme から相互包含で回収する | 新しい全 target 型 inspector が後から追加する行辺まで含む simultaneous support |
| `CommonPresenceInspectionRows.inspect_preserves_rows` / `inspected_rows_supported` | 任意の行述語を満たす outer arrow 行と観測側の行から、inspector が生成する行 atom の両端も同じ述語を満たす。元の行が var/empty なら実 RowFlowSchemes.supported が true。mask/record/default の再帰も含む | 全 target の型比較を有限 branch へ変換する未実装手続きの行保存 |
| `CommonLegacyTyping.formula_preserved` / `presence_typing_preserved` / `legacy_core_instances_preserved` | 具体旧モデルの任意 Formula と割当ての充足を、実 witness と同じ行を保って Common へ移す。任意の閉じた旧 Typing は独立 Common presence Typing に保存される。旧 infer 版は任意の旧 supported 式・任意旧結果・その旧 instance を前提に Core.Typing を得る。Compatible は具体的に証明し呼出側へ要求しない | 新 Core.infer の instance、反映、同じ行での旧 instance 回収 |
| `CommonSyntax.Layer.evalAt_congr` / `evalAt_masked_probe_iff` | 任意の行前順序・payload index 型・深さ・Layer・二つの payload 割当てについて、各 payload が全 rank の有限要求同値なら Layer の評価も同値。負の arrow、default の深さ0、任意外側 mask を含む。上記 block retraction の深さ帰納で使用 | 片方向の payload 単調性、全 target inspector |

復旧後、outer default の完全分解と、実生成 clause から行・構成子方程式の消去を追加した。
上表の「示さないこと」は各定理単独の範囲であり、任意 target の outer inspector は次の追加定理で閉じた。
全 source の残る subtype edge は、後述の `CommonBoundRefSolved` と `Core.infer` で制約なしの自由 family へ接続した。

| 復旧後の定理 | 示したこと | 示さないこと |
| --- | --- | --- |
| `CommonPayloadProjection.optional_type_exact` / `field_type_exact` / `optional_payload_exact` | 任意 source、外側 mask、label、深さ、rank、有限要求環境で、正の深さの field/optional を一段下の実子型の有限格子式へ完全に射影する。参照する regular/負の arrow 子を制限しない。optional の深さ付き義務を通常の子 subtype へ消去 | 未知 source slot の射影を共有 symbolic solver に取り込む定理 |
| `CommonRecordEnvelope.envelope_below_iff` / `CommonRecordTailProfiles.tail_profiles_exact` / `CommonRecordTailFinite.tail_finite_exact` | 任意 Common target の head 制約を実 Bool で判定し、任意 source/target/hidden の同深さ tail 比較を初期 Bool と正の子比較へ変換する。outer の有限 label 表と fresh label 一つで全 label を尽くす | 子比較の再帰的飽和と全入力の求解 |
| `CommonDefaultInspection.default_inspect_exact` | 任意 label/source/fallback/target で、whole default の subtype ⇔ 実有限 inspector が返す branch の子比較がすべて成立。最終 atom は `Common.Ty × Common.Ty` の比較だけで、元の whole-default、OptionalPayload、RecordTailLe、Formula を残さない。任意 regular/mask/mixed head を含む | 固定した推論 scheme の自由 parameter 全体に対する symbolic 分解、全 source solver の停止性・完全性 |
| `CommonRecordInspection.record_inspect_exact` / `required_inspect_exact` | 任意 label/payload/rest/target で、通常 record または required の subtype ⇔ 有限 inspector の子比較がすべて成立。head の要求を取り除いた残りの tail を調べ、任意の mask/default/regular 子を許す | 未知 source slot の shape 分岐と子比較の全求解 |
| `CommonBoundCoalescing.rigid_comparisons_exact` / `expand_satisfies` / `expand_retraction` / `all_instances_exact` | 任意の有限 lower/flow/upper/check 問題と固定した境界型で、変数辺を有限な境界型間比較へ消去する。残る固定比較が成立すれば全 Common 型 parameter が解を与え、任意の独立解を全 slot で要求同値に回収する。循環を許す | 未知 constructor 子に境界型が依存するときの比較の求解、全 source の自由 family |
| `CommonPresenceVariableBounds.eliminate_variable_edges_exact` / `compiled_joint_elimination_exact` / `residuals_rigid` | 任意の実 source pool/edge と行割当てで、変数辺を同じ ID の共有方程式へ置き換えて regular solver で閉じる。行右辺が var/empty の実 atom 列では明示行制約も消去。元モデル ⇔ 行が等しく全値が要求同値な具体化が存在し、残る有限な rigid-rigid 比較が成立。比較の両端が元 pool の非変数 node であることも証明 | 境界型は未知 graph node を読むため、残る比較は parameter に依存する。その symbolic 分解・飽和と制約なし source family |
| `CommonPresenceConstraintGraph.compile_atoms_exact` / `realizes_evaluate` | 任意の実 packed presence atom 列・独立 computation 割当てで、元制約 ⇔ 実共有 graph のモデルと元 slot の等号 readback。任意の意味的 realizer から全 subterm の評価を要求同値で回収。record/default/負の arrow 子と元行 ID を保存 | 比較 edge の消去、全自由 solved family |
| `CommonPresenceClauseFamily.family_instantiates` / `family_retracts` / `eliminate_definitions_exact` | 行右辺が構文上 var/empty の任意 atom 列で、任意自由 parameter が定義方程式・明示行制約を満たす。任意元モデルを、同じ行と要求同値な全値で回収。source の全生成 clause はこの行文法を満たす | 残る subtype edge の任意 parameter での充足 |
| `CommonPresenceSourceFamily.residual_source_principal` / `residual_core_principal` | 任意閉式・任意結果について、独立 Typing ⇔ 実 normalize/pack/graph/行・方程式 solver が返す有限 scheme と row/value parameter があり、明示された residual edge を満たし、その出力が結果以下。support・成功・fuel の公開前提はない | residual を除いた公開 `Core.infer`、拒否 iff、対象断片の unsupported 不出現 |
| `CommonPresenceCoalescedSource.residual_source_principal` / `residual_core_principal` | 上の任意閉式・任意結果の iff を実変数辺消去まで接続。row/type/recursive の3 parameter family を実同時 solver に代入し、残る条件は元 pool の非変数 node 間比較だけ。clause 回収は結果値の要求同値と結果行の等号を保ち、GoodAtoms は生成不変量から内部で供給 | rigid 比較の symbolic saturation と、残余を除いた公開 `Core.infer`・拒否完全性・unsupported 不出現 |

続いて、復旧記録 §7.1 の **代入前に固定する symbolic rigid 分解**を source/Core の両方で閉じた。
§7.2 の有限飽和と全 parameter soundness、§7.3 の全解回収も、実生成 clause について閉じた。
§7.4 のうち、旧 presence モデル（現在の `Core.PresenceOnly.infer`）と、その構文拡張を扱う実 `Core.infer`、
残余のない principal theorem、拒否 iff、unsupported 不出現まで接続した。旧 supported source 全体への決定46の反映は
`CommonLegacySharedWitnesses` で閉じた。§7.5 の完全な public interface 標準形は残る。以下の局所定理と、その後の統合定理を区別する。

| Symbolic compiler の定理 | 示したこと | 示さないこと |
| --- | --- | --- |
| `CommonGeneratedRigidInspection.saturate_common_rigid_exact` / `saturate_common_core_rigid_exact` | 任意の実生成 packed clause、独立 rows/values に対し、元 constructor 方程式の下で rigid 比較列が成立する iff 推論時に計算した有限 branch の一つの child/row/profile/presence 制約が成立。生成・束縛・上下限伝播から構文条件を内部で証明し、元共有 ID を保持。compiler は型代入・solver 成功・fuel を受け取らない | この first pass 単独では全 parameter 求解を含まない。拡張した全飽和と求解は下記 `CommonBoundRefSolved` で完了 |
| `CommonGeneratedRigidDescent.residual_omits_original` / `residual_child_decreases` / `residual_profile_decreases` | 任意有限 pool/edge の実 rigid 残余について、元比較を同じ child 比較に包み直さない。返却 branch の全 child 比較は元共有参照を使い、由来の比較より構文 weight 和が厳密に減る。profile target も proper child | 同深さ tail 循環や変数上下限伝播を含む全体の減少性 |
| `PresenceGeneratedChildGrammar.generated_child_grammar` / `CommonGeneratedChildClosure.generated_reinspection_grammar` | 全 source/Core の生成・scheme 置換・binder packing を通し、子位置の再帰的文法を証明。負の arrow 引数を逆向きに比較し、子辺を追加して再 coalesce しても文法が保存される。変数へ代入する Common 型は任意 | 新しい optional 境界を加えた文法の閉性 |
| `CommonOrdinaryEdgeClosure.ordinary_edge_closure_closed` / `ordinary_edge_closure_bound` / `generated_closure_exact` | 元 pool の N² 個の比較候補を構成し、変数上下限伝播と child 辺追加を、非停止 round ごとの厳密な辺数増加で有限固定点まで計算。全生成 clause の元方程式の下で元辺と閉包辺の充足が同値。公開 fuel/closed 前提なし | row/profile/presence の解消、閉包から任意 recursive parameter の全比較成立を導くこと |
| `CommonSymbolicRecordProfiles.compile_exact` / `CommonSymbolicSourceProfiles.compileNode_exact` | 任意の独立 row/node/child 割当てで、固定した symbolic 式の七項目の意味が元構文と一致。実 pool と全 regular realizer へ接続し、未知 field/optional/presence、初期層、外側 mask を別々に保持 | projection を元 node と無関係な自由 parameter にすること |
| `CommonGeneratedProfileSupport.saturate_support` / `universe_length_le` | 任意 pool/edge と任意の first-pass 返却 branch の全型参照は、代入前に構成する高々 8N(N+1) 個の表に入る。label、mask、guarded child の元 ID を保存 | この表は first pass の支持。optional query を含む全 worklist は下記の有限 BoundRef inventory で閉じた |
| `CommonSymbolicProfileCoherence.compileNode_reconstruction` / `independent_projection_not_sound` | 任意の独立 table が有限支持上で一つの元 values と一致するなら七項目の意味を回収。coherence を落とすと scalar が required を満たす偽解になる反例も証明 | coherence 自体を全自由 parameter で構成する solver |
| `CommonGeneratedRigidRows.generated_rows_supported` / `CommonSymbolicRowConstraints.row_definitions_all_parameters` / `row_definitions_instances_exact` | 全実生成 branch の arrow 行を既存行 solver へ接続。元行と追加行、任意の共有 constructor 方程式を同時に解き、すべての行・型 parameter がこの部分のモデルを与える。任意の独立解を行の等号・全 node の要求同値で回収 | branch の child/profile/presence 条件も全 parameter で成立すること |
| `CommonSymbolicTailView.symbolic_tail_exact` | 任意 H/S/T と任意 slot 割当てで、同深さ tail 比較 iff 二つの異なる record head を持つ有限 `TyTerm` view の通常比較。入力にない未知 label も保存し、rename/subst と可換 | view の再展開を進行と数えた tail 循環の解消 |
| `CommonTopTest.top_iff` / `CommonOptionalBound.optional_payload_branches_exact` / `narrow_instances_exact` | 任意 Common 型の top 同値を有限 outer 構文で判定。任意 label/source/payload の optional 義務を、top/width と exactEmpty-required union への通常比較の二枝へ完全変換。単独 optional 義務には制約なし parameter family と全解回収を構成 | その境界を未知共有 graph 全体へ伝播する完全 solver、元 unmasked 型の独立 masked 値からの回収 |
| `CommonDefaultBounds.default_required_branches_exact` | 任意 label/source/fallback/payload…128545 tokens truncated…SemanticUniqueness proves source dictionary uniqueness modulo
sibling order under explicit local selected-key/child uniqueness. The actual
checked-registry EmissionPlans discharge same-key child determinism at a fixed
capture/allocation frame. GeneralDictionaryPlanLookup is an executable exact
lookup of those independent plans and is invariant under registry/where order.
Plan is not Survivor: matching, feasibility, frame construction, freshness and
declaration-to-equation semantics remain unproved general-source obligations.

GeneralDictionaryPlannedEvidence couples actual executable declaration-plan
lookup to stored all-model equation evidence. Same-key child determinism is
derived from checked IDs and the fixed frame; the declaration-to-term relation
remains explicit and unimplemented, and is not substituted with role satisfaction.

## Cycle124: dictionary equation recording and RHS provenance

GeneralDictionaryEquationRecording implements exact source-preserving ordinary
recording, automatic Recorded membership, joint feasibility and conservative
model preservation when already entailed. GeneralDictionaryAssociatedProvenance
retains explicit Pattern bodies separately from positional Roles.Term defaults,
with exact lookup, declared coverage and complete output-source preservation.
Neither module supplies full role Evidence, candidate applicability or the
missing nominal/center-free interval term interpretation. General B4 remains
12 unfilled bridges out of12.

GeneralDictionaryBatchRecording and GeneralDictionaryTransactions now compute
one finite ordinary transaction for every annotated dictionary node, construct
Recorded automatically, and prove exact joint feasibility and one uniform
source witness in every final model. Frames vary by complete root occurrence;
separate calls need not share captures just because their implementation key
is equal. The family remains supplied and has no proved revisit coherence.
GeneralDictionaryPlannedOutputs couples canonical children and every explicit/
default root RHS to the same actual checked visible declaration.

- Cycle125: `GeneralDictionaryOutputBinderTerms` computes actual explicit output-only RHS variables, proves lookup/independent-denotation equivalence, and connects every recorded root output to its checked producer child source. Default/input/compound bodies remain deferred; all12 general B4 bridges remain unfilled.

- Cycle125 follow-through: `GeneralDictionaryBinderLocations` finds source IDs in the actual injective state map and computes every local output term. `build` accepts only head/endpoints/targets, defers the whole package if any output fails, and proves actual RHS provenance after recording. Concrete checked-source and shifted-slot examples retain repeated targets and exhibit a satisfying model.

## Cycle126: computed checked output plans

`GeneralDictionaryComputedOutputPlans` joins key/role-checked visibility, canonical child emission and actual output-binder localization through one declaration lookup. Its head-only remaining predicate cannot supply output meaning. Unsupported output interpretation defers the whole package; source frames, head elaboration and candidate selection remain explicit.

`GeneralDictionaryComputedTransactions` builds Transactions.Valid from per-node lookup success and complete child roots. Its source witness is uniform across all models of one batch; output provenance is tied to the same visible declaration as the child plan. `GeneralDictionaryComputedOutputExamples` checks actual visibility, key/role mismatch, repeated target preservation and nonidentity source maps. This does not supply the missing terminal output interpretation or complete role semantics.

`GeneralDictionaryBinderOnlyBoundary.built_root_outputs_empty` proves that the binder-only interpreter cannot complete a finite output-bearing tree: every output requires a real canonical producer child with an output, so finite induction forces all roots output-free. This is an implementation boundary, not language rejection. The earlier conditional transaction statement is not an end-to-end output-bearing completion result.

The additive `GeneralDictionaryVariableTerms` accepts explicit input-variable RHSs only at literally identical captured endpoint IDs; it selects no interval midpoint. `GeneralDictionaryVariableCompatibility` proves old successful packages unchanged. `GeneralDictionaryVariablePlans` and `GeneralDictionaryVariableTransactions` use that concrete interpretation under the same checked key/role/child plan. `GeneralDictionaryVariableMaterialization` proves build iff independent input-field equality and actual RHS denotation at every located output. `GeneralDictionaryVariableOrder` proves exact package equality under visible/where reordering at fixed state/frame/inputs. `GeneralDictionaryVariableExamples` retains unequal-interval/default/compound deferral and nonidentity source regressions.

`GeneralDictionaryTerminalFixture` supplies a checked terminal input-alias declaration and a two-level computed tree with repeated root outputs. Its ordinary transaction has a concrete common model, and all models equate each root target with the producer and singleton input source. Full dictionary evidence still explicitly assumes both declaration-head interpretations; the supplied root head is not derived from its nominal declaration head.

`GeneralDictionaryVariablePreparation` takes a finite recipe with no output vectors, computes every package, and checks complete child occurrences. Success plus a head-only recursive certificate produces a uniform all-model source witness. It does not discover candidate keys, solve heads, allocate identities, or saturate a state. `GeneralDictionaryPreparationExamples` runs the real two-node tree and rejects partial materialization with missing/extra/wrong-identity children, missing keys or unequal terminal input captures. `GeneralDictionaryVariableRealization` proves computed RHS meaning for every compatible interval/output capture realization; deriving that realization from matching is still separate.

`GeneralDictionaryVariableHeads` computes the head vector from actual positional variable patterns and exact captured source IDs, starting from HeadlessInputs. Its exactness and every-realization meaning hold only for this explicit supported relation; nominal/compound heads defer. `GeneralDictionaryHeadExamples` proves terminal variable-head success and nominal/unequal/absent-source deferral. It is not wired into a headless whole-tree recipe yet. No source materializer here selects candidates or bypasses the approved requirement to wait for every unnamed argument's lower head.

### Cycle127: complete recipes with actual variable heads

`GeneralDictionaryHeadlessPlans` computes both positional heads and associated
RHS terms from the same checked visible declaration. `GeneralDictionaryHeadlessPreparation`
uses a recipe with endpoint/target positions, chosen keys and children, but no
head or output terms and no external recursive head proof. Successful preparation
constructs a fixed source dictionary witness valid in every model of the one
recorded batch. `GeneralDictionaryHeadlessExactness` proves an iff with an
independent recursive materialization judgment. `GeneralDictionaryHeadlessOrder`
preserves the whole prepared result, dictionary and recorded state under allowed
visible/where reorderings at fixed source inputs, including failures.

`GeneralDictionaryHeadlessFixture` and `GeneralDictionaryHeadlessExamples` give
a checked binary variable-headed producer and unary terminal leaf, nonidentity
source localization and repeated output targets. A concrete joint model prevents
vacuity. Missing/extra/wrong-identity child recipes and unsupported captured
heads defer. No candidate resolution, capture discovery, known-head guard,
nominal/compound/default semantics, saturation or general B4 completion is claimed.

`GeneralDictionaryHeadlessRealization` constructs compatible binder values from
supported checked heads for every source assignment. `GeneralDictionaryHeadlessSourceEvidence`
then supplies an independent actual variable-declaration Instance, without local
term packages or arbitrary meaning predicates. The fixed dictionary is valid in
all joint models; the binder values may vary with each assignment.
`GeneralDictionaryHeadlessSemanticOrder` transports arbitrary source Evidence
under visible/where reordering, including evidence not produced by this compiler.
`GeneralDictionaryHeadlessSourceExamples` demonstrates the exact limit: compatible
unequal endpoint identities can satisfy Instance while the partial compiler defers.
`GeneralDictionaryHeadlessCandidateBoundary` records that the freshly integrated
partial candidate range still requires empty root outputs, so it does not yet
certify the already materialized output-bearing dictionary fixture.

`GeneralDictionaryHeadlessLocations` computes all demand endpoint and output-target
slots, with exact source-membership coverage and completeness from Linked.
`GeneralDictionarySourceRecipe` therefore needs only occurrences, selected keys
and finite child shape; source positions and all term vectors are computed.
Its all-model source-evidence theorem leaves frames/captures/allocation and
chosen keys explicit. Missing source identities defer instead of allocating.

Cycle128 adds exact reconstruction of complete source obligation trees from raw
selected-key dictionaries. The checked registry computes every descendant
occurrence; missing and extra children defer. Localization and preparation
preserve the complete source tree, connecting the original raw payload to one
fixed actual-source witness in every model of the recorded batch. Fixed-input
registry reordering preserves the full optional result. Captures, allocation,
root and selected-key payload remain inputs; readiness and general B4 are open.

Cycle128's dictionary equations and independent declaration Instance also use
arbitrary full nominal assignments. A real nominal73 fixture supplies one joint
model. The dictionary-only full-state transaction retains descriptors, source
ownership and all old model obligations, while recording every head/RHS equation.
The compiler's pattern range is still variables; nominal values in captured
sources do not constitute general nominal head/RHS materialization.

The nominal-candidate dictionary adapter computes Frames from the actual checked
registry and existing inspection reports. Given per-node Survivor evidence at
one fixed Context, it reconstructs the unique complete source witness of a raw
payload. It does not construct that recursive evidence or propagate child states.

Cycle129 item5 adds computed nominal frame/reconstruction/preparation order invariance at fixed Context and an exact syntactic slot-transport certificate for full nominal Models. The target snapshot and distinct type/row maps remain supplied; no allocator, general Step, full materialization or general B4 completion is claimed.

Cycle129 second checkpoint composes exact slot reindexing through whole finite raw preparation and dictionary recording. The complete source dictionary and full nominal model set are retained; target snapshots and global frames are supplied, success only is monotone. Strict growth, mixed type/row nominal descriptors, repeated outputs/batches and nominal-source registry order have separate regressions.

Cycle129 final: five further modules join exact raw preparation through a strict
mixed nominal extension, conditionally preserve Fresh with CoordinatesBound,
and exhibit a nonvacuous normalized-view/readiness boundary. An actual newly
represented reserved ID88 changes raw preparation from none to a complete tree
with repeated output obligations and full nominal evidence, while remaining
RootPending. Eighteen modules and the final public theorem count are inventoried
in `notes/handoff/dots-cycle-129-theorems.md`. General B4 V3 remains 12/12 unfilled;
no source allocator, candidate Survivor or driver-order equivalence is claimed.

## Cycle130: recursive candidate dictionary adapters

`GeneralDictionaryRecursiveReadback` derives source frames from the recursive
inspection report, including repeated capture merges, and reconstructs the exact
full source tree from raw payloads. Candidate derivability remains an input.
`GeneralDictionaryRecursivePreparation` retains that tree through the existing
partial supported-variable compiler and proves its declaration evidence in all
models of the explicitly recorded transaction state. This is not validity in
all models of the original state and does not fill V3 evidenceNode.

`GeneralDictionaryRecursiveEvidence` defines a model-indexed source-instance
certificate with actual declaration, full child emission, recursive branch
equations and readiness guards, independent of candidate selection or execution.
It is inspection-mediated and retains partial translation coverage. The generic
`GeneralDictionaryRecursiveObstruction.no_evidenceNode_of_output_sound` shows
that the current V3 all-state node field is false for any evidence respecting
the fixture's explicit associated output. Completing Step alone does not fix
that field's missing final-state scope. General B4 remains unproved, 12/12 fields
unfilled. `GeneralDictionaryRecursiveEvidenceReadback` reconstructs one exact
source tree independent of which supplied model validates that same payload.

The final source-instance certificate retains constructor Metadata coherence.
`GeneralDictionaryRecursiveEvidenceFacts` exposes exact branch constraints and
proves observed values fit repeated nonpoint captures and their variable children.
`GeneralDictionaryRecursiveObstructionEvidence` gives the concrete source
Evidence counterexample and an exact output-equation criterion.
`GeneralDictionaryRecursiveRecordingExamples` records that declared equality as
two ordinary subtype atoms: the refined full models are nonempty, strictly
contained in the original models, and exactly the models of the fixed leaf's
source Evidence. This does not implement Step or change selection semantics.
`GeneralDictionaryRecursiveOrder` and `GeneralDictionaryRecursiveSemanticOrder`
prove fixed-context computed-frame, reconstruction, preparation, branch and
independent semantic Evidence invariance under checked visible/where reordering.
The same source witness and the same full assignment are retained.

- Cycle220 target checkpoint: V8 sharing-conflict diagnostic and generic bridge skeleton. This is not an unconditional EvidenceNode proof.

- Cycle220 concrete checkpoint: actual repeated-variable head equations, conflict rejection, same operational Step, twelve operational laws, and the full Statement conditional only on the unchanged EvidenceNode. GroundCopy218 is rejected; prior default/join evidence and selection are retained. EvidenceNode remains OPEN.

- Cycle220 follow-up: SafeKnown gates sharing rejection; pending and ambiguity are exactly preserved from V7. Reachable non-repeated head captures preserve selection. Separated aggregate support (in particular singleton captures) proves a genuine common-head amalgamation fragment, not general EvidenceNode.

- Cycle220 tight raw support: private propagation depends on old semantic sources and the current declaration capture endpoints, not unused reserved registry keys. This is a single-transition support lemma, not historical freshness.

- Cycle595 / S1: original related-output source ownership, exact UTF-8/raw CST ranges, complete ordered tape and literal RHS decoding for the canonical option-2 source. No inference runner or general parser-equivalence claim. [Scope and verification](../notes/handoff/dots-cycle-595.md).

- Cycle596 / S1: decode the entire canonical option-2 file directly from original UTF-8, without a preconstructed File or CST receipt. Strict roundtrip and ownership, exact whole-source partitions, comparison against production parser fixtures, and a separate explicit no-interpolation body gate. The lexical candidate does not replace the final spelling and binding checks. No general Rust parser equivalence, no S2 slot supply, and no change to the fixed inference target. [Scope and verification](../notes/handoff/dots-cycle-596.md).

- Cycle597 / S1: independent original UTF-8 statement framing, a direct byte certificate, and every raw associated child (including the entire literal where path) rebased inside its actual owner. ScopedS1SourceTransfer closes this canonical syntax stage, with a full application to genuine Rust evidence. Wider production-parser equivalence is a separate residual; no inference Packet, S2 supply, selection, or K2 change. [Report](../notes/handoff/dots-cycle-597.md).

- Cycle598 / S2: freeze the original-byte ordinary prefix and reserve source-associated result sites separately from ordinary variables. Neither selection nor writing is performed by this stage. [Design](../notes/design/dots-cycle-598-s2-ordinary-prefix.md).

- Cycle598 supplement: ordered interval transport, the same logical prefix for two original files with the same ordinary source shape, and a separate physical receipt/certificate check. The scoped S2 target is frozen; final typed declarations, selected writes, and their post-state are not proved here.

- Cycle599 / S2: prove the unchanged scoped raw pre-write lowering proposition and the original-byte checker iff for the whole independent written record. Exact certificate errors do not classify candidate selection, K2 or post-write outcomes. [Design](../notes/design/dots-cycle-599-s2-composition.md).

C615 appends a focused I-116 preparation/gate path with one authored scan providing S2 ordinals and the ordered implementation list. See [focused replay](../notes/handoff/verification/c615/README.md). No old gate is changed.

C616 shares the actual ordered recursive declaration list between the ranked S2 prefix and S4 source scheme. Named inputs keep the first original enum position. See [focused reproduction](../notes/handoff/verification/c616/README.md).

C617 checks ordered batches from one original file preparation against the exact individual-call entry. The optional evaluator preserves repeated positions even when computing per distinct index. See [focused reproduction](../notes/handoff/verification/c617/README.md).

C618 adds an ordered claim validator with one original-call reference on first use (including recorded failure), exact physical and legacy verdicts per claim, and no caller-supplied cache or certification packet. See [focused reproduction](../notes/handoff/verification/c618/README.md).

### I-118: two same-phase literal where sites (C620)

`I118.scoped_canonical_original_two_where_checker_holds` proves the frozen byte-only goal `ScopedCanonicalTwoWhereI118` for the ordinary canonical ground-list fragment. All three tapes retain false marks in original implementation order, the two clause ranges are distinct UTF-8 slices, the first write preserves the prior S2 address, and the fitted post-state interprets the actual raw equations. The original-byte example exercises both siblings and a losing seat; negative controls keep overlap and late named-output mismatch within grammar. The C610/I-116 one-child boundary is unchanged. See [C620](../notes/handoff/dots-cycle-620.md). This is not a Rust-parser or general Yulang proof.

### I-119: one completed authored output and its later ordinary demand (C622)

`ScopedCanonicalSingleReleaseI119` is the new frozen statement; its universal directions remain open. The independently justified 883-byte ground example actually releases a written result to a later separate binder-receiver call. The focused checks cover the exact byte input, the nine requested wire mutations, the finite ordinary after-read, nonempty return in the one-edge ground graph, and the two-child output-environment bridge. Prior I-118, C610 and I-116 are unchanged. See [C622](../notes/handoff/dots-cycle-622.md). No full Rust parser or general principal-solver claim.

### I-119: counterexample to the frozen positive direction, and independent byte/ground seams (C623)

`C623Body.frozen_positive_has_counterexample` refutes the unchanged `ScopedCanonicalSingleReleaseI119`: the frozen authored terminal-child premises do not check the method body, whereas the checker requires a literal string. One edit from `"左"` to `rose::one` leaves the scoped original premises valid and the exact decoder succeeds, yet every report is rejected; even a separately checked exact-source wire is rejected. This is not a claim that the edited body has type `str` in full Yulang.

`canonical_original_byte_ingress_holds623` proves the outstanding lexical roundtrip. The executable rosters match the ordered authored relations for all four demands. Given a successful canonical check, separate results recover the exact UTF-8 source slices, phase-one issuer and grant, newly solved nominal endpoint and independent downstream selection. This does not establish the full reverse implication. See [C623](../notes/handoff/dots-cycle-623.md) and the [scope question](../notes/questions/2026-12-04-dots-C623-terminal-child-body.md). No frozen statement or checker changed.

### I-121: 一件の実 release を受ける単一再帰（C627）

`ScopedCanonicalRecursiveReleaseI121` は原本 UTF-8 と呼出し位置から、元の二子・一件の release と、その値を実引数にする直接再帰の後続需要を照合する。`scoped_canonical_recursive_release_holds627` は `label` の K2 拒否と `keep` の選出を含む両方向。`accepted_original_does_not_choose_between_k2_readings` はこの断片の fresh な正則主要グラフで二通りの読みが一致することを示し、一般の K2 の意味は選ばない。I-120 以下の固定命題と一般の型推論・実行時停止は変更しない。[C627 の報告](../notes/handoff/dots-cycle-627.md) と `Audit/I121C627.lean` を参照。

### I-122: 一意な関連型投影と単純な default（C628）

`ScopedCanonicalProjectionDefaultsI122` は原本 UTF-8 と実呼出し位置から、一件の `list 'a::item` を出力専用変数と名前つき等式に展開し、同名の明示を default より優先する地上の切断。`scoped_canonical_projection_defaults_holds628` はその両方向で、投影元の holder と範囲、予約と実書込み、release 後の普通の読み直しまで照合する。I-121 の再帰・K2 の命題や意味は変更せず、この切断での統合を主張しない。[C628](../notes/handoff/dots-cycle-628.md) と `Audit/I122Complete628.lean` を参照。

### I-123: 投影と default を含む一件の release・単一再帰（C629）

`ScopedCanonicalProjectionRecursiveReleaseI123` の両方向は `scoped_canonical_projection_recursive_release_holds629`。一つの原本と実出現から、書かれた default／明示 member、出力専用の名前つき等式、実 release と fresh な再帰需要を同時に照合する。`label` の達した循環上の where は投影を予約するが、K2 は選出より先で、拒否された子の出力は書かない。`keep` 側では ground な生産者の投影を実際に書き、後続は再帰 item を調べず捕捉する。二つの K2 の読みの一致はこの fresh な主要グラフに限定。一般の K2／構文／型推論の決定ではない。[C629 の報告](../notes/handoff/dots-cycle-629.md) と `Audit/I123Complete629.lean`、`Audit/I123Negative629.lean` を参照。

### C631: I-124 stage 1 の補正と stage 2 の境界

- C629 の候補到達や既成の証拠を入力とする部分を、元のUTF-8宣言から候補・K2・予約を再構成する固定命題に置き換えず、別の強い定理として証明した。二つの宣言順、循環のない曖昧性、同名メンバー・本体の不正例を、記載の限定範囲で点検した。
- stage 1: `I124Fixtures631`、専用 `Audit/I124C631.lean`。60件標準公理、48件の実行検査、別チェックアウト相当の公開バイト読み戻し。既存の C629 定理はそのまま。
- stage 2: ordinary 2位置の型制約と実位置照合には別の証明あり。凍結した元の byte-checker 命題は成功扱いしない。入れ子レコードの読み取り差と独立の修正試案は `notes/design/i124-c631/stage-two/`。本体・仕様・統合枝には未反映。

### I-124 第2段：承認後の別名固定と両方向の証明（C633）

別名固定 `ScopedTwoOrdinaryStructuralInputsRepairedI124` の原本・実出現からの順方向と、受理された全配線から原本・独立証拠を回復する逆方向を `scoped_two_ordinary_structural_inputs_repaired_holds633` が証明する。対象は固定の二位置、一件の release、一件の投影だけ。旧命題の反例は残したまま。全体ビルドは未実施。[証明範囲](../notes/design/i124-c633/proof.md)・`Audit/I124RepairC633Proof.lean`。

### C650: 読み込んだ宣言の静的 method 診断（I-133 / I-135）

`ScopedLoadedMethodStaticI133650` は、直属モジュールの限定された原本断片で、読み込んだ unary/binary の `impl` を可視性や使用の有無と別に照合し、不足・余分な method に元のファイルとバイト窓を付ける。診断が空のときは C649 の同じ結果と実配線を返す。未読込ファイルの内容は構文解析・検査しない。旧定理を変更しない。[guard 表と範囲](../notes/design/i133-c650/guard-inventory.md)

### C651: I-136 の診断位置

別名の `ScopedDiagnosticOccurrenceI136651` は、診断を実際に書かれた元バイト列の呼び出し位置と照合する。旧診断があっても呼び出し文がなければ入らず、呼び出しの候補や配線の成立は新しい条件ではない。正常結果は C650 と同一。`CleanSourceWritten651` の第1項は許された非公開子 impl を含む静的な全読込ビュー、第2項だけが射影した可視ビューを読む。子 role・可視性語のない子 impl の処理は引き続き範囲外。[対応表と再生](../notes/design/i136-c651/README.md)

### C652: I-134 の固定前、通常引数の共変な戻り行

実 operation と純粋本文を元バイトから区別し、宣言した row kind と実引数・impl head の別端点へ結ぶ。第2位置の片方向包含と二つの元同一性を分け、局所の行制約から求解した scheme との全解一致、および複数 head の共有行を証明。既存選出との接続は shape-only と出典の読み戻しの試作。I-134 全体は未固定。[範囲と次の証明](../notes/design/i134-c652/README.md)・`Audit/I134C652.lean`。

### C653: I-134 固定前の原本選出と混合配線の部分定理

元ファイルの束縛と読み込んだ全行 head を両方向で確認。where を持たない限定断片で、元ファイルだけから候補なし・保持・曖昧・K2 を決める判定を独立な書面関係に合わせた。別の保持経路では、元の通常位置と共変行を照合し、合成した第2の値位置を除いた配線で全モデルの一致を証明した。元バイトだけから同じ限定選出と定数文字列の実装・混合配線を出す別経路も追加し、両方向を証明した。旧 producer の型検証・一般の辞書、I-134 全体の固定は未完。[対応表と再実行](../notes/design/i134-c653/README.md)・`Audit/I134C653.lean`。

C653 補足では、古い producer の正規化を元の前置宣言から再現し、合成した行 atom なしで release・read・fresh graph と限定選出を接続した。元の再帰番号を回収した型グラフの番号に置き換えても選出は不変。where の入力側 K2 は独立に検証したが、where 辞書や一般静的診断との統合はまだ行っていない。

### C654: 共変行付き元ファイルでの静的診断、where 選出と限定辞書

非公開の行 head も、選出とは別の元 UTF-8 静的目録で検査する。型付き where 選出は K2 を先行させ、関連出力を候補の絞り込みには使わない。選出後、閉じた単項 where と文字列または単一の名目出力の辞書を元位置付きで回収し、静的診断を含む限定結果に両方向を証明。一般の生成された where 出力・辞書、他の探索段、I-134 全体の固定は対象外。[guard 表と再実行](../notes/design/i134-c654/README.md)・`Audit/I134C654.lean`。

C654 補足では、保持した producer の左右について、型名と文字列本文の4つの元バイト窓を必ず一意に回復する。静的診断にはその前提を課さない。生成した行制約は元のファイル付き端点と方向に対応し、共変の逆向きの辺は作らない。

通常の第1位置は、比較と二つの同一性の両端を元ファイルの位置付きで別に照合する。第2位置の行制約・モデルとは混同しない。閉じた `where` は、保持後に実際の型名と要求名が一致するときだけ辞書化できることを確認（未解決の一般 `where` の定理ではない）。

### C655: 上段メソッドと実行の共変行の原本照合

同じ元ファイルで上段の field／companion を読み、合成した普通の引数を使わず実 row 引数・effect を回収する。衝突は元の二つの名前を返して consumer 配線を出さず、通常 role の分岐は C654 をそのまま使う。元 producer の release と projection も別に照合する。一般の上段 fallback や I-134 全体の固定は対象外。[範囲・再検証](../notes/design/i134-c655/README.md)

上段で保持した producer の明示・既定の型と本文を元バイトへ戻す。二つの単項 where の限定例では、生成名に書かれた入力の根拠がないうちは需要を開かず、確定した子が返した名目型でだけ開く。関連出力の不一致は候補を落とさず、辞書の成立とは分ける。任意の投影・需要グラフの飽和は未主張。

生成名が同じ綴りでも、元の発行位置・次の使用位置・自己依存の位置は別々に照合する。確定済みの型を保持した発行証拠が先にない限り、元ファイルに結びつく需要開始の証跡にはならない。[guard 対応表](../notes/design/i134-c655/guard-inventory.md)。

上段側に残る元 producer の投影は、出力の順番と元ファイル内の右辺を個別に照合する。衝突時も出典は回復できるが、消費側の配線は作らない。

上段で使われる元の再帰宣言と生成呼出しのバイト窓も別々に再読出しする。二行目を再帰消費として扱わない。

生成辞書がある場合は、同じ原典バイト窓を使う先行発行・解禁の証跡がある。証跡だけでは辞書の存在を主張しない。

C656 の段階別証明は、元のエントリ・上段・実行・生成元を一つの原本と出現に結び付ける。元の呼出しに追加の入力は要求しない。

- I-134 C657: `I134OrdinaryNegative657` separates non-selection and dictionary absence from retention of the earlier release; hidden rows and reversed lists of two non-strict visible captures remain in the existing ordinary scope.

- I-134 C657: `I134UpperGap657` audits the existing bounded upper-envelope router when no written field matches. It characterizes an implementation boundary, not a new language rejection or fallback rule.

I-134 C658 (pre-freeze): the producer-evidence module reconstructs an
earlier recursion and release, a projection RHS, and both children’s
type/body from authored source windows. It neither changes role dispatch
nor supplies language-wide recursive-consumer or compiler semantics.
