# dots cycle 525: G11 明示関連型の元ソースから書込みまで

対象: `integration/m1-final` / I-106、C443 の G11、spec §6.1・6.3・6.5。前回の完了（`e8763deb0491ec53926074720555959a135d045c`）を先に確認。作業は `work/dots-main` のみ。統合枝の二つの未併合 commit は I-105/I-106 の inbox だけを変更していた。最新版を取得して読んだが、作業枝の plan ファイルは書き換えていない。

道具: GitHub connector（pin／CAS 公開・再読）、Lean 4.35.0、焦点を絞った Lake、git blob 照合。使用量の枠は不明。

## 1. G11 の固定命題と証明

`G11Goal` を先に固定した（blob `3d4d7a05c4d1633f7a6b44ef9c9f20eb5045a2ee`）。`fixed_G11_goal_for_all_original_typed_explicit_outputs525` で定義を変更せず閉じた。

- **健全性・完全性（明示出力の断片）:** 任意の FullProblem と元の型付きフレーム、宣言の識別性の下で、各実要求 ordinal に元の明示 equation と正しい字句的 RHS があるという独立判断と、正しい元順に並ぶ保持行の生成とが同値。レポートは全行の元 occurrence、宣言 ordinal、出力 ordinal、出力名・固定先・明示の本文・型付き RHS を照合する。
- **健全性（値と時相）:** 各行は任意のモデルで元の型付き RHS と同じ値を算出する。出力変数がその値に等しいことは、当該行を append した後の FitsFull に限る。旧適合と新しい行の等式の連言と、新しい FitsFull は同値。
- **補助・完全性（型計画）:** `every_original_typed_B6_annotation_compiles_from_its_own_syntax525` は任意の既存 B6 型計画について構文の大きさから定めた有限燃料で元計画をそのまま再現する。実際の catalogue の absence、arity、layout、primitive/declared/invariant、継承 invariant、row/value を検査する。`source_derived_explicit_writer_is_exact_for_independent_scope_and_lexical_RHS525` では、元の明示式と字句的 capture からの独立判断を、手渡し atlas なしの実行入口に接続した。さらに宣言が実際に scoped なら、各要求に元明示式と対応する型計画が存在するだけで、元フレームが字句 capture を供給することと、生成が成功することを示した。既存の B6 型計画言語についての完全性であって、すべての Yulang 構文をこの断片に入れる主張ではない。
- **健全性（複合できる元フレーム）:** 新しく型注釈を補っても旧 atlas の全注釈と全既存保持行を保存し、全旧モデルを一つも失わない。元の where forest を後続の実フレームから組み、元の preorder の出力だけを適用した後の適合条件を得る。出力を使って head を選び直さない。主型性・全 resolver の到達性は今回の主張ではない。

## 2. 実例と反例

- 一つの実宣言から `76→80`、`77→81`、`77→82`。variant の下の record と declared nominal を手渡し計画なしで作る。同じ明示名 77 を二つの実要求が共有しても、二つの target と ordinal は別。順序反転、末尾脱落、capture・variance・body ID・発生位置・出力名・固定先の改変を個別に拒む。
- 実普通 signed fixture: 元の raw 1, 2, 3 の signed `false,false,false` を実データから計算し、独立な二つの guarded miss と実 winner ID 81、literal where child ID 82 の出力を元の空 atlas から作った。別実例で正の signed の内側復帰があれば出力に進まない。
- 実混合 fixture: 元の plain/declared input と、元 ordinal に合う外からの G10 gate で ID 91 を選び、旧 root atlas が空でも typed record/nominal の三出力を生成。別の実 where 例では root の実 binder 444 が子の target 89 を読む。元フレームから子の `[710,0]` の `88→89` を構成した上で、親三行と子一行を preorder で保持する。親が 89 を読むだけでは子の型は決まらない。親三行すべてを満たす反例モデルも、子の行だけを外すと残る。同じ旧状態で 80 と 89 を bool にしても旧適合するが、出力を全適用した後は不適合。両方に実 nullary nominal 90 を置く一モデルは全出力適合。
- 実 arrow body から「共変 row・不変 value」を導く名前付き型。row と value の元 center を混ぜず、inherited invariant 時だけ row の区間形を保持する。値成分が同じで effect row が違う二つの適合モデルで、実 B6 の値は変わるが任意の ordinary Expr の値は変わらない。
- 実 default 境界: 同名の明示式があればその本文、別名で実際に default が要求されれば全明示の入口は none。出力を黙って飛ばさず、言語の拒否規則にはしない。

## 3. G10 の named-only signed 境界

C524 の mixed lower 22 は任意の旧 Positions で unresolved。旧 checkpoint は符号のどちらでも受理不可能なので、旧 signed コンパイラは candidate path より前の ordered root guard で止まる。さらに実 fitting model で、22 の ordinary assignment は bool でも declared view は (tag 13, name 20, bool payload)。declared view を ordinary 等式へ変換する案はこのモデルを失う。declared view 表が同一でも、実 raw 戻り辺を持つ別の fixture では正の raw K2 が先に検出される。保留や未読を衝突や安全と同一視する fallback は追加しなかった。

## 4. 未完と次候補

- named-only 観測の符号付き前段は未実装。旧 ordinary 等式を捏造せず、宣言された引数だけの観測と根帰還の独立な対応を示せる範囲で次を進める。raw K2 は先に維持する。
- G12 の default 一般化に進むなら、`AuthoredBodyFrame393.slots` の元 positional center と exact name lookup を別々に保持し、実二引数の position 1 を読む default と他名の明示式を同じ並びで検査する。今回は G11 を固定し、G12 の目標定義は固定していない。
- 全体の型推論・完全な表面構文からのフレーム生成は未実装。上の子フレームは独立に checked な元フレームが入力。今回の mixed 例は signed gate 自動生成を主張しない。質問ノートは追加していない。
- 全旧 C419 PickPacket に対し、明示ソースからの計算と既存単一の保持行が同じであることを示した。
- 旧 Yulang2 の `notes/audit/x-oracle.md` を読んだ。X6 の構造 variant head は旧 parser/lowering では表現できない。X7 の隠れた同名 field の報告も旧 parser で止まり、関連型の判定には届いていない。今回の複合 RHS・保持列や typed row/value の Y2 実機一致は検証していない。


## 検証と公開

- 実開始 2026-11-30T00:35:10.402Z、封印を準備した時刻 2026-11-30T01:25:30.619Z。固定 integration/m1-final ae2aa3d64d3acc662ac07ba802a46395e0327e5c、開始時の作業枝 e8763deb0491ec53926074720555959a135d045c。standing 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、封印時 I-106 inbox 2a9987042f07809d3b73e4388cfa4b2bd36c24b4。
- 心拍: 10: e09ae4a134e23a33a05aa0911ea41c7eefa20f91 / 20: 02cb5e3561e41776377a017773724954f2fb6527 / 30: cbd2972e86f2beff063fb94de76d0f0e5491129a / 40: cdc4e624047565419ae74dbde5c95684fc47f1af / 50: dd85387517d1a622b733c4f346820c7f65c9dbaf。
- 20 件の保護 blob（旧供給・固定目標／G11、Audit、README、Lake 定義、指示ファイル、spec）の一致を照合した。封印直前 dd85387517d1a622b733c4f346820c7f65c9dbaf の差分は 57 パス。既存ファイルの変更は umbrella の import 追記と心拍のみ。新規 Lean 本体 41、新監査 12。各ファイルは公開後に元の内容を読み戻した。
- Lean 4.35.0：canonical tree と同じ Git blob を別作業木で lean --trust=0 -DwarningAsError=true で再確認し、全組と集約は終了 0。専用監査の lake build --wfail 終了 0（13 jobs）。新モジュールの公理照会 87 件は標準公理の範囲内。全体 Lake・tools/verify-lean.sh・旧 Yulang2 実機は未実行。
- 旧 explicit pick / default / mixed typed output の監査を元 Git blob のまま再実行（6 ファイル、87 公理照会、すべて終了 0）: Cycle419I74ExplicitPickCore a2a203a9f1203cf78041b953bfe11356d31ab5bb / Cycle419I74ExplicitPickSpec dc3d8341fb99f231c99c936030644554ba6f0110 / Cycle420I74RoleDefaultCore 72143a5fc6e0062df5080e74943690e1658a9171 / Cycle420I74RoleDefaultSpec efcbf897204b956b57f03a108b75f256d17beeab / Cycle442I74MixedFixedCompanion 42f19a20cc1fff5351f2aabf529059ba68735600 / Cycle442I74MixedFixedTypedRead bd937732c81c5a3958d54da56e38a37f2816e3db。

### 中間公開

- goal: bc6042d76751e1edb964a76b16e3dfe1135b4e70
- explicit: 6877a16d43a1aafcc82da60f13975e8b1ba5c361
- checkpoint: 487dec8a0bce4961e2751e05c7fc299647cf1ddc
- syntax-compiler: 80a8e61033e5237889bd16e3c2574311023de331
- compound: ffee906b298221c571b51240a7a4d87da1d0c52b
- whole-original: c255cf14270d413706b146285fbe27db27606d99
- channels: 911e2792f4880b03afba8372dfc0c63ba254d16e
- signed-plain: 8dc17cb305a3b75d0ea5c68dd77b6c981cfca913
- retained: 4f33ca7650ac8f667d65916f024482d046b6bb95
- signed-exact: 830b598f86f774a4a66d5d23cc81519c45c094b2
- computed-where: f07bb2d7e1230f4a0b901367a094a3ab523a7a01
- compatibility: 1065ec23f92fd40474accd7d766156a0618faf73
- scoped-total: e7fb90a353d833c61afcd8d5d808454712c60d0d

### 追加したパス

- lean/Yulang/GeneralDeclarativeI65I74G11ExplicitGoal525.lean
- notes/design/dots-cycle-525-g11-explicit-output-boundary.md
- lean/Yulang/GeneralDeclarativeI65I74G11ExplicitRows525.lean
- lean/Audit/Cycle525OriginalExplicitOutputs.lean
- lean/Yulang/GeneralDeclarativeI65I74G10OrdinaryCheckpointBoundary525.lean
- lean/Audit/Cycle525OrdinaryCheckpointBoundary.lean
- lean/Yulang/GeneralDeclarativeI65I74G11CompilePlan525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11ReadUseExact525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11CompilePlanExact525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11CompileAtlas525.lean
- lean/Audit/Cycle525CanonicalExplicitSyntax.lean
- lean/Yulang/GeneralDeclarativeI65I74G11SyntaxReflection525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11CompoundActualSource525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11CompoundAdversarial525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11CompoundModel525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11ComputedCompound525.lean
- lean/Audit/Cycle525CompoundSyntaxAndModels.lean
- lean/Yulang/GeneralDeclarativeI65I74G11ElectedExplicitFrame525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11EmitFromOriginalFrames525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11CompoundHeadFixture525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11SelectedCompoundFixture525.lean
- lean/Audit/Cycle525WholeOriginalCompound.lean
- lean/Yulang/GeneralDeclarativeI65I74G10NamedViewOrdinaryBoundary525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11ActualRowValueSyntax525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11RowValueModel525.lean
- lean/Audit/Cycle525IndependentSourceChannels.lean
- notes/design/dots-cycle-525-two-source-channels.md
- lean/Yulang/GeneralDeclarativeI65I74G11SignedPlainSyntax525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11SignedPlainFixture525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11DefaultBoundary525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11ActualDefaultBoundary525.lean
- lean/Audit/Cycle525SignedPlainAndDefaults.lean
- lean/Yulang/GeneralDeclarativeI65I74G11EnrichAtlas525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11EnrichedExplicitPostfit525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11OriginalReportPostfit525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11RetainedCompoundFixture525.lean
- lean/Audit/Cycle525ExactRetainedModelBridge.lean
- lean/Yulang/GeneralDeclarativeI65I74G11SignedReportExact525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11SignedPositiveBoundary525.lean
- lean/Audit/Cycle525SignedReportExact.lean
- lean/Yulang/GeneralDeclarativeI65I74G11FrameAtlasCatalogue525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11ChildInventory525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11ChildCatalogueExact525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11ActualChildAtlas525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11ComputedChildReport525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11ChildOutputFlowFixture525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11ComputedChildPostfit525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11ActualChildOutputPostfit525.lean
- lean/Audit/Cycle525DerivedWhereChildOutput.lean
- lean/Yulang/GeneralDeclarativeI65I74G11C419Compatibility525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11ChildWriteAblation525.lean
- lean/Audit/Cycle525CompatibilityAndAblation.lean
- lean/Yulang/GeneralDeclarativeI65I74G11ScopedSourceTotal525.lean
- lean/Yulang/GeneralDeclarativeI65I74G11ScopedNegativeFixture525.lean
- lean/Audit/Cycle525ScopedExplicitTotality.lean
