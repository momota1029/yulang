# dots cycle 530: G16 の元の where 出力を親・兄弟の実書込みに結ぶ

## 今回の結論

C443 の G16、spec §6.3、I-104 の「遅延」に沿って、元の G10 候補と G15 診断木を変えず、すでに完了した **元の where 子** が、同じ宣言の元 binder を介して既存の親出力・別の既存 sibling 出力に渡る場合を検証した。親の既存 B6 RHS は、当該 kind で元の slot を本当に読む。兄弟の別 occurrence／出力 ordinal は、等しいキーや値ではなく、元の節に書かれた名前と予約から同じ target に向く。G18 全体・一般解法・release の許可は使っていない。

**参照順と実書込み順を区別した。** 親と兄弟が同じ producer を参照しても、その行を後状態に二重追加しない。もとの診断木の DFS（親の実行／出力・次いで宣言順の実子）から元の型付き行だけを一回取り、別の support 森は混ぜない。旧状態は保持したままその実行を追加した後にだけ、両方の実出力が同じ固定 target で型同値になる。親全体の値を子と同一視せず、親自身の元の式の評価を使う。

## 定理と回帰

- `checked_handoff_wire_has_the_exact_route_and_the_both_original_typed_rows530`：任意の元ワイヤと提出ワイヤについて、元の発生位置・binder・二つの元 typed row の**全て**が同じ場合と受理が同値。
- `original_binder_from_actual_selected_where_summary530`、`authored_parent_plan_really_reads_the_declared_slot530`、`original_named_sibling_from_actual_selected_where_summary530`：元の binder と実 selected 診断の独立証拠から、実 producer と同位置の完了が得られる。親の実 B6 plan が当該 kind でその slot を読む。兄弟は別の元の節・出力 ordinal の実完了に限る。
- `fixed_G16_goal_for_exact_original_associated_handoffs530`：固定 `SourceSupply522` の前提の下で、任意の同じ選出済み source とその独立に成立する有限個の実 route について、元の選出・診断木・比較器と、元の実 typed write 列だけを追加した正確な後状態を得る。後状態の Fit は元の Fit と加えた各行の成立の同値であり、任意のそのモデルで各 route の両行が成立する。
- `G16_reads_only_the_old_elected_G15_source_and_its_exact_routes530`、raw／signed の二補題：元の G10/G15 を経ない出力を作らない。実 raw root K2 と独立に確認した signed open return は、それぞれ route 読みより先に従来どおり枝を止める。
- 既存 C433 の狭い実例を新モジュールの中で再構成し（旧 Audit の import・変更なし）、同じ旧 target 4 に向く実 where 二子、元親の型付き出力、共通の実後状態モデルを照合した。親 [72]・producer [72,0]・sibling [72,1] の三行の元順を保持し、二経路に登場する producer は一行のまま。同じ typed payload のまま移した occurrence／宣言 ordinal／出力 ordinal、自己参照位置、順序の入れ替え／欠落、元にはない匿名入力をそれぞれ拒否。

## 範囲と次

- これは元の有限証拠を持つ G16 の範囲。任意の入力からの全 compiler／solver、独立 source supply の全域導出、書込み後のモデルの無条件存在、全 G18 発行／release、診断の表示位置は主張しない。
- 次の未処理行 G17 は、未完了出力からしか来ない頭の根拠を、独立の authored／完了解決済みの根拠から区別する。円環の下流と非循環の未完チェーンを別々に試し、raw K2 は先行し、等式そのものは捨てない。旧 C434 の `exact_episode_has_no_finite_completion434`、`checked_pending_is_not_selected434`、`independent_source_reopens_literal_head_without_releasing434` を入口にする。
- 全体 Lake／verify-lean／Yulang2 実機は実行していない。既存 Lean 本体や spec、指示・公開先の変更なし。セッション途中の独立作業木の import 不足は前の組を再生してから順序を直した。


## 検証と公開

- 実開始 2026-11-30T05:30:00.001Z、封印を準備した時刻 2026-11-30T06:20:21.768Z。固定 integration/m1-final ae2aa3d64d3acc662ac07ba802a46395e0327e5c、開始時の作業枝 b5c2086702a997e4eb0d8cdba849a9689b852733。standing 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、封印時 I-106 inbox 2a9987042f07809d3b73e4388cfa4b2bd36c24b4。
- 心拍: 10: 3a96c5955149427de654b40c783f61bfc6acc37d / 20: fdf592e71ca53b01053cb4cc6e456d1d29d60211 / 30: 5bd6355c64f7c414f7ce70361fb63f91d90a45cf / 40: e06bbe0b71dffdebd21d38f692f0aab6baa85829 / 50: f8e84436aad685af56ee8ff35f1171d9b0835e11。
- 37 件の保護 blob（旧供給・固定目標／G11–G16、Audit、README、Lake 定義、指示ファイル、spec）の一致を照合した。封印直前 f8e84436aad685af56ee8ff35f1171d9b0835e11 の差分は 17 パス。既存ファイルの変更は umbrella の import 追記と心拍のみ。新規 Lean 本体 8、新監査 5。各ファイルは公開後に元の内容を読み戻した。
- Lean 4.35.0：公開 tree とローカルの検証済みソースの Git blob を突き合わせた。lean --trust=0 -DwarningAsError=true の全対象監査・集約は終了 0。別作業木での独立再実行は 5/5 組が終了 0（それ以外は同一バイト列でのローカル検証と公開後の照合）。専用監査の lake build --wfail 終了 0（6 jobs）。新モジュールの公理照会 36 件は標準公理の範囲内。全体 Lake・tools/verify-lean.sh・旧 Yulang2 実機は未実行。
- 旧 C432/C433 original associated-output / sibling の監査を元 Git blob のまま再実行（4 ファイル、36 公理照会、すべて終了 0）: Cycle432I74StructuralWhereActualChild 3e3a68076005a95ff22d4507aac9684d57b32093 / Cycle432I74StructuralWhereAssociatedEntry 92e74fa79189d47f7c02773bb349f48d4abb1cc7 / Cycle433I74StructuralWhereSiblingReceipts 6e4c92224185c6dfd36d66200a9c164e6660afdb / Cycle433I74StructuralWhereReadbackAddresses e3223a00b9122010b10b003407b7ba05a3a6cd84。

### 中間公開

- wire: ca12d0b7cab411150d23394d0ebf6f86608d3ff6
- original-producer-and-receivers: d2f08e5248d2e2bf781c362b0df629aff029f388
- ordered-retention-and-model: 78453b7d1ff56c876a010a3b48fbef3f451dcd97
- actual-report-and-successor: 72c67aee88ff72cc23f0f96ad5abcb4d9eba62ce
- actual-C433-regression: b75fc35a30491d085d84ae73249a035b2172ec7f

### 追加したパス

- lean/Yulang/GeneralDeclarativeI65I74G16Wire530.lean
- lean/Audit/GeneralDeclarativeI65I74G16Wire530Axioms.lean
- notes/design/dots-cycle-530-g16-original-associated-handoff.md
- lean/Yulang/GeneralDeclarativeI65I74G16Origin530.lean
- lean/Yulang/GeneralDeclarativeI65I74G16Receivers530.lean
- lean/Audit/GeneralDeclarativeI65I74G16OriginalProducerAndUse530Axioms.lean
- lean/Yulang/GeneralDeclarativeI65I74G16Route530.lean
- lean/Yulang/GeneralDeclarativeI65I74G16Retention530.lean
- lean/Audit/GeneralDeclarativeI65I74G16Retention530Axioms.lean
- lean/Yulang/GeneralDeclarativeI65I74G16Journal530.lean
- lean/Audit/GeneralDeclarativeI65I74G16Journal530Axioms.lean
- notes/design/dots-cycle-530-g16-original-retention-refinement.md
- lean/Yulang/GeneralDeclarativeI65I74G16FixtureSource530.lean
- lean/Yulang/GeneralDeclarativeI65I74G16Regression530.lean
- lean/Audit/GeneralDeclarativeI65I74G16Regression530Axioms.lean
