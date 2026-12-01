# Yulang dots cycle 526 — G12: 元の位置引数から関連型の既定値を読む

## 結論

C443 の G12 を固定した `G12Goal` の範囲で証明した。既存の `SourceSupply522` のもと、任意の `FullProblem` と識別済みの元の型付きフレームに対し、供給元と型付きB6構文から算出した生成器・検査器が、元の出力順での正確な書き込み列と同値。出力式とスコープは呼び出し側に証明書として渡さなくても、元の型付きメタデータから復元した。書き込みを追加した後のモデルは、元の条件と報告されたすべての実際の書き込み等式を同時に満たすモデルにちょうど一致する。

- 同名の明示式だけが既定値に優先する。別名の明示式を追加しても当該名の探索は不変。同名の明示式の変数が未束縛なら、既定値に戻らず正確な列の生成自体が失敗する。明示式だけの列は同じフレーム上で G11 と一致する。
- 既定値の位置変数は元の要求の `arguments[n]?` の center を点 `[center,center,center]` として読む。欠番をノード0や別引数で補わない一方、実際に center が0の位置は正確に読める。値型／行型は実際に使う位置で必要な射影だけに依存する。閉じた既定式はモデル座標を読まない。
- 各出力の occurrence、宣言と出力の ordinal、名前・target・型付き本体は元のもの。同じ名前が複数 ordinal に出ても省略しない。4引数の実例では位置1の行型と位置3の値型を同じ既定式で読み、別々の3出力（2出力で同名）を順番どおり保持した。別名の明示式と既定値が同じ target に書き、型のタグが異なる具体例では両方を物理列に残し、両等式を満たすモデルが存在しないことを証明した。拒絶 verdict を新設したのではない。
- 既存の選出を先に使い、元の当選フレームと実際の where 子を読む。根の出力は列の正確な先頭部であり、子で代替できない。実例では根の全行を満たしても子の既定値の行だけで落ちる。通常の signed 選出の生の3番地と子を保ち、実際の正の内部循環は出力の前に停止することを確認した。

## 範囲

対象は既存のB6文法と固定の scoped interface。G13 の反復 exact center、named-only signed の独立プロトコル、完全な一般推論・選出の充足性、旧処理系実行、CIについては合格を主張しない。旧 C420 default replay は元の挙動に一致。旧監査 X6/X7 の構造 head の表現限界を根拠に、Yulang2 実行時との互換を主張しない。仕様・既存Leanモジュール・Lake設定は不変で、公開は work/dots-main のみ。

## 検証と公開

- 実開始 2026-11-30T01:33:46.493Z、封印を準備した時刻 2026-11-30T02:25:09.781Z。固定 integration/m1-final ae2aa3d64d3acc662ac07ba802a46395e0327e5c、開始時の作業枝 bd40a2cb5a19a7e90d6e1f50088fb7586771af26。standing 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、封印時 I-106 inbox 2a9987042f07809d3b73e4388cfa4b2bd36c24b4。
- 心拍: 10: 0e644fddcb18f470bcbd22ce1b264ddd2bd21a6c / 20: c8a49dcfa200e6ca006422dc8680b08d53d568ea / 30: a4086de387164b9f05578a13930aa5fd077a67a6 / 40: 8e92760704def56880992252808694fde7e53b3e / 50: 699713fb9e8cfb97a2abf9c35b1ab9ae1d8cfc06。
- 21 件の保護 blob（旧供給・固定目標／G11–G12、Audit、README、Lake 定義、指示ファイル、spec）の一致を照合した。封印直前 699713fb9e8cfb97a2abf9c35b1ab9ae1d8cfc06 の差分は 46 パス。既存ファイルの変更は umbrella の import 追記と心拍のみ。新規 Lean 本体 32、新監査 11。各ファイルは公開後に元の内容を読み戻した。
- Lean 4.35.0：canonical tree と同じ Git blob を別作業木で lean --trust=0 -DwarningAsError=true で再確認し、全組と集約は終了 0。専用監査の lake build --wfail 終了 0（12 jobs）。新モジュールの公理照会 76 件は標準公理の範囲内。全体 Lake・tools/verify-lean.sh・旧 Yulang2 実機は未実行。
- 旧 explicit pick / default / mixed typed output の監査を元 Git blob のまま再実行（6 ファイル、87 公理照会、すべて終了 0）: Cycle419I74ExplicitPickCore a2a203a9f1203cf78041b953bfe11356d31ab5bb / Cycle419I74ExplicitPickSpec dc3d8341fb99f231c99c936030644554ba6f0110 / Cycle420I74RoleDefaultCore 72143a5fc6e0062df5080e74943690e1658a9171 / Cycle420I74RoleDefaultSpec efcbf897204b956b57f03a108b75f256d17beeab / Cycle442I74MixedFixedCompanion 42f19a20cc1fff5351f2aabf529059ba68735600 / Cycle442I74MixedFixedTypedRead bd937732c81c5a3958d54da56e38a37f2816e3db。

### 中間公開

- goal: 7769a8602983498496b648233072243420063e7c
- fixed-proof: 8ab137b7fef3f2e48637bc63b54f714bc612f4d7
- positional-fixtures: d3be88ce977de7a510aafab83529726c2fb20294
- default-where: 325ef88765914ab9d438f530b32a2785aab9a926
- signed-default: c16712a17c9e4fde0dda5d2b85c6a71902428dba
- mixed-kinds: 4001372eef7829181fbb95ef4bf651c6555a0674
- ordinal-precedence: ef81f755cb2c0e2998a7b7cccd1b23620cd7ed22
- root-child-boundary: 6ae89f9489b45ffbd79bab293a2fc41f06ac7338
- projected-footprint: 5ae5e54ddc3c5f51cef0d4c63ff0bea52113116f
- four-position-role: 9db5babbb7e2e5c9c9d5787cb7b84ea5b957ad2c
- real-zero-center: 57b6be1a00fb62d26c14cdc5e10f646fb9f1a3c5
- same-name-syntax: 11944eda6d06ee6a7f1c18a73ade62e74187b08e

### 追加したパス

- lean/Yulang/GeneralDeclarativeI65I74G12Goal526.lean
- notes/design/dots-cycle-526-g12-authored-default-positions.md
- lean/Yulang/GeneralDeclarativeI65I74G12SourceAtlas526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12DefaultAddresses526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12FixedProof526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12ScopedCompletion526.lean
- lean/Audit/Cycle526OriginalDefaultProof.lean
- lean/Yulang/GeneralDeclarativeI65I74G12TwoPositionFixture526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12IndependentModel526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12DefaultMeaning526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12C420Compatibility526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12CompoundDefaultFixture526.lean
- lean/Audit/Cycle526PositionalDefaultActual.lean
- lean/Yulang/GeneralDeclarativeI65I74G12ChildCatalogue526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12ExactElectedFrame526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12EmitOriginalWhere526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12WherePostfit526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12SignedPriority526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12WhereChildFixture526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12ActualWhereModels526.lean
- lean/Audit/Cycle526AuthoredWhereDefaults.lean
- lean/Yulang/GeneralDeclarativeI65I74G12SignedPlainSetup526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12ActualSignedDefault526.lean
- lean/Audit/C526G12SignedDefault.lean
- lean/Yulang/GeneralDeclarativeI65I74G12RefDefaultFixture526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12RefDefaultModels526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12DifferentNamesSameTarget526.lean
- lean/Audit/C526G12MixedKinds.lean
- lean/Yulang/GeneralDeclarativeI65I74G12PreservesG11526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12TapeOrdinals526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12NoDefaultFallback526.lean
- lean/Audit/C526G12OrdinalPrecedence.lean
- lean/Yulang/GeneralDeclarativeI65I74G12RootChildBoundary526.lean
- lean/Audit/C526G12RootChildBoundary.lean
- lean/Yulang/GeneralDeclarativeI65I74G12ProjectionLocality526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12DefaultFootprint526.lean
- lean/Audit/C526G12ProjectedFootprint.lean
- lean/Yulang/GeneralDeclarativeI65I74G12FourPositionalFixture526.lean
- lean/Yulang/GeneralDeclarativeI65I74G12FourPositionMeaning526.lean
- lean/Audit/C526G12FourPositions.lean
- lean/Yulang/GeneralDeclarativeI65I74G12RealZeroCenter526.lean
- lean/Audit/C526G12RealZeroCenter.lean
- lean/Yulang/GeneralDeclarativeI65I74G12SameNameSameSyntax526.lean
- lean/Audit/C526G12SameNameSyntax.lean
