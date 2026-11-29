# cycle 495: open record の元の名前、隠すラベル、裏付け済みの where 三位置

道具: ChatGPT（作業モデル名は不明）、Lean 4.35.0、Lake、GitHub。委譲なし。現在の I-100 と C494 の完了報告を再読。G05 の固定定理・G04Entry・仕様・旧入口は不変。以下は G06 の局所断片で、一般の report・候補選出／発行は未完。

## 到達点

- A、意味論の正確な境界（補助）。任意の隠す集合 H、H に含まれる外ラベル、payload と任意の tail について、mask H を付けた親 record と mask H を付けた raw tail が同値であることは、後者の非 field 観測が width record と一致することと同値。全深さ・rank・環境。required は tail へそのまま、optional の trivial は records 観測で別に処理する。scalar int や bottom はこの仮定を満たすとみなせない。
- B、width/ exact の区別と実名（局所入力健全性、必要十分）。任意の実 payload 列を持つ width 終端 spine では、mask と裸の値が一致するのは隠す外ラベルが実列に無いときに限る。任意の fitting model と与えられた Supported で、元 origin/record/int 行と同じ元 tail 名の実 width spine があれば、親 mask と元 tail 値に対しても同じ iff。payload 内の同名 field は外側の検査対象でない。exact 終端は同じ条件に延長できない。隠したラベルが spine にあると required probe、無いと陽な既知不在を読む非自明 optional probe で裸の値と mask が分かれる。exact な既存 source subtraction の終端を変えない。実 lower に任意の supported spine があれば既存 Ready は得られるが、mask と裸の値の一致や辞書は付随しない。
- C、direct width の実行を読む有限条件（補助・局所健全性）。任意の元 mode・提示 row ordinal・論理名・実 width 列に対して、元 origin/record/int の位置も確認し、供給済みの Attached の visible 行だけを読む。元行に書いてあるだけでは使用可にならない。元名と mask の同値の最終検査は、正しく裏付けた direct receipt と任意の fitting model の下で外ラベル不在と同値。非該当の wire から言語エラーを結論しない。同じ元の実 X4 の pending が、貼り付けの無い width 尾と隠れる同名 field を含む尾の二つの fitting model を実際に許す。前者で同値、後者で非同値なので、一モデルで真だからといって入力を選ばない。
- D、型の比較と裏付け済みの三位置（局所入力健全性、補助）。元 tail から raw row ordinal と方向の双方が合う実 alias を一歩ずつたどる有限 wire。末尾 width 行だけ既知でも、元名へつながる実 hop に出所が無ければ失敗。元 lower/center/upper の三つの mode ごとに条件を満たすと、同じ元候補・書かれた where clause ID/位置・実三つ組を持つ既存フレームを読める。元 lower は Ready、全ての同じ fitting model で三位置の mask と元値はそれぞれ同値、親 lower の raw K2 は既存の escape で排除する。これはネーム付きの入力についてであり子を発行しない。三位置の bool はその witness の有限 provenance 行上で visibility が一致すれば同じ。別の owner の完了は missing hop を埋めず、独立 source で同じ実行を裏付ければその行は読める。
- 追加の意味論：任意の可視 prefix を通る mask はその field の payload を無変更に保つ。末尾に width 非 field profile を仮定すると、任意の有限 prefix の hidden outer 出現をすべて除き、末尾には mask を残す。同名が二つある外側の列を消しても、別の field の payload 内の同名は残る。exact 終端だけを裸に付け戻す近道は非同値。これは carrier の同値であり、新しい論理名や source 構文を割り当てない。C494 の中心行なし fixture では、同じ元両端の二つの fitting model が中心以外の全名を固定するのに mask は異なる。中心自身には除去対象 field が残るため、同じ State のどの固定された論理名も全モデルでその mask にならない。状態を拡張して正しい名前を作ることまで否定しない。

## 主な Lean 宣言

- `mask_hidden_prefix_cancels_iff495`、`width_spine_mask_identity_iff495`、`outer_mask_never_equals_exact_spine_at_hidden_label495` は carrier の補助／必要十分。
- `actual_backed_width_tail_matches_parent_mask_iff495` と `actual_indexed_mask_name_check_means_same_original_value495` は、各元 mode と実の供給済み行に対する意味論の一致。仮定は同じ State の裏付けと同じ fitting model。
- `same_checked_pending_report_has_two_mask_name_outcomes495` は元 X4 と同一 origin のもとで独立の fitting model を二つ構成する反例。
- `check_original_backed_alias_path_exact495` と `check_original_mask_triplet_exact495` は任意の有限提示 wire の検査の exactness。任意の alias や候補集合全体の完全性ではない。
- `checked_three_backed_names_keep_one_original_where_frame495` は元の try/availability の局所前提。 `the_original_mask_triplet_ignores_all_off_footprint_changes495` は同じ元 p と wire、異なる二つの table の有限 visibility 比較。
- `outer_mask_filters_finite_prefix_and_preserves_masked_terminal495` は任意の有限 prefix と width profile を持つ末尾についての同一 carrier の補助。closed where 発行にはつながない。`same_endpoints_with_no_named_center_residual495` と実 fixture は既存の固定名の不存在を示す局所反例。

## 実対照と未済

幅終端の元 tail 99 と元 field に隠れる tail 20 の両方は actual row として読み取れ、それぞれ fitting model があるが、mask の名前にできるのは前者。実 exact-empty 尾が Ready でも width mask と非同値。元 link に逆→順の二 hop を使った対照は、逆を順に変える・最初を省く・定義行の相手名のすり替えで失敗。元 root ⟨0,3,6⟩、tail ⟨2,5,8⟩、lower の alias 9、実 path [61,89,0] と clause ID 66 を保持し、中央／上だけ裏づけても全体は通らない。別 owner 890 の完了では lower の欠けた alias は読めず、owner 77 の完了または独立 source がその同じ alias を裏付ける対照は通る。元 root 自己辺は実 raw K2 と別証明され、同じ payload/where receipt で隠れない。

実 Yulang2 X4 の audit（work/dots-audit）を再読したが、旧型注釈では record-tail が未対応。旧 runtime spread の「全体を返す」成功を、この where の型レベル引き算の一致に数えない。実機再実行なし。現仕様 §4.3、§6.3、§10.25–28 を照合。一般の無名中心からの名前供給、任意の独立 completion の構成、bounds を含む完全 alias 探索、全候補 report の優先順／発行、G07 の closed residual の一般形は未済。G04Entry や権威に戻らず、質問ノートなし。

## 検証・公開

- A [dc918d7a1d00](https://github.com/momota1029/yulang/commit/dc918d7a1d004ee05420fb7a6ece71758f2b5761)。exact 公開 byte を strict 再演し終了 0、Audit 3 件、標準のみ（公理なし 0）。監査ログ SHA-256 7cc907d038192e6e6498ee9d0dd46bb0d0982bcff07b308e7c4a5053eb0a29a5。
  - lean/Yulang/GeneralDeclarativeI65I74OuterMaskProfile495.lean (c82d16b02d676949484b155d382c8813ab11c28d)
  - lean/Audit/Cycle495I74OuterMaskProfile.lean (f9895d5bc05a394f2c9374b31b3d9e46c9a75029)
  - notes/design/dots-cycle-495-g06-hidden-prefix.md (7125f842dd885653bf39da327164df9c90a98890)
  - lean/Yulang.lean (01c19f3e36ac5b7ec454a3d35c241202a31145c4)
- B [499589888f65](https://github.com/momota1029/yulang/commit/499589888f65fbaf90de841cc14770dbb2448b82)。exact 公開 byte を strict 再演し終了 0、Audit 17 件、標準のみ（公理なし 0）。監査ログ SHA-256 115d1e3b577ec4369333a43ff3d08e660eeac004c30e0d8037e0bdf81f3851b4。
  - lean/Yulang/GeneralDeclarativeI65I74WidthMaskName495.lean (86d3c44d3eb8aed4373e5648e7b16c5fc3eedac5)
  - lean/Yulang/GeneralDeclarativeI65I74BackedTailMask495.lean (8ebaad9514750cc2db4bdac09106a791f344db11)
  - lean/Yulang/GeneralDeclarativeI65I74ExactEndMaskBoundary495.lean (50607b2f914d4565dbddf14ff182cb7263c406ca)
  - lean/Audit/Cycle495I74BackedTailMaskProofs.lean (bcd8e619adf602b4b4fe53fdb886ccf75028dcfa)
  - notes/design/dots-cycle-495-g06-width-names.md (474094e20bec2079421d6580af4845cee0a27a78)
  - notes/design/dots-cycle-495-g06-backed-mask.md (5a393c6f20d92b9f29666fe1b7f1a09abaeef3b7)
  - notes/design/dots-cycle-495-g06-exact-terminal.md (ad755a2ef33e8c61f61861893167b4579de98095)
  - lean/Yulang.lean (5a533d780f278ba7165482e64264b8228050cc7c)
- C [902a1cc0ec9f](https://github.com/momota1029/yulang/commit/902a1cc0ec9f4ff52f383c7d3b9600a82a52c843)。exact 公開 byte を strict 再演し終了 0、Audit 17 件、標準のみ（公理なし 0）。監査ログ SHA-256 c116ad0539d24e7ae97953f8a3fa2a2ec1311a147da8daeea6ee1312ee23fb44。
  - lean/Yulang/GeneralDeclarativeI65I74IndexedWidthMaskRead495.lean (c53d75fdf46b8da01100bc92887019ad91ac29ca)
  - lean/Yulang/GeneralDeclarativeI65I74OpenTailMaskModels495.lean (9ee2b4ea6ca21dc69b8ffdbb574f88f9e4161bcb)
  - lean/Audit/Cycle495I74IndexedTailMaskProofs.lean (48bb160d6408b6caf1f2418dccc0f299b598201c)
  - lean/Audit/Cycle495I74IndexedTailMaskExamples.lean (16f12c1a9023406f5e7e207b194df0be7aee33ba)
  - notes/design/dots-cycle-495-g06-indexed-width-read.md (fc32c48cfef24ed5ff6b1ffb80d2494f9f3262a5)
  - notes/design/dots-cycle-495-g06-pending-control.md (6a6c2c7c6f747753b1c1be8aeab965060e04cab4)
  - lean/Yulang.lean (df2c1825b4e781569ba303104c92522d9e8b58e9)
- D [101da254dff4](https://github.com/momota1029/yulang/commit/101da254dff4b473d8bbcc3697fe50cac1fbd825)。exact 公開 byte を strict 再演し終了 0、Audit 32 件、標準のみ（公理なし 1）。監査ログ SHA-256 b96c2aab48f4a08123cab3b750d67901e9132080550310d6fea2b9a22f479a29。
  - lean/Yulang/GeneralDeclarativeI65I74BackedRawAliasPath495.lean (0332ba7e29cb871879366226661629f73e8fa661)
  - lean/Yulang/GeneralDeclarativeI65I74MaskedOuterErasure495.lean (7093a58467d3e8f338a3703c5eb7b837bc58e0cc)
  - lean/Yulang/GeneralDeclarativeI65I74OriginalMaskTriplet495.lean (7ca8813c215f2639aebe2ab9bcf8c75805dff51a)
  - lean/Yulang/GeneralDeclarativeI65I74MaskWhereVisibility495.lean (9ccabed2e7058b2d8af1fac7af6f6bc1be48e784)
  - lean/Yulang/GeneralDeclarativeI65I74NoOriginalMaskName495.lean (0c022215c1332e726b6b341b2c3774c6ec28fc2d)
  - lean/Audit/Cycle495I74BackedAliasPathExamples.lean (8dd017c74cc6f355be5a1e34d295e0aee8d04a1f)
  - lean/Audit/Cycle495I74OuterErasureExamples.lean (aa2318f9d43dcc51143c4c0849bad47690e583e2)
  - lean/Audit/Cycle495I74OriginalMaskTripletExamples.lean (24edab43299862cf36a65c8174011072aca44cb9)
  - lean/Audit/Cycle495I74MaskVisibility.lean (a6c6b86fe0e67fc82122f290b57af9cf37a99d7e)
  - lean/Audit/Cycle495I74NoCenterMaskName.lean (7334aa0581c526d24752a874227bc937f54fae67)
  - notes/design/dots-cycle-495-g06-original-tail-alias.md (b1244032c98df2d7e399d2540908e4d5ad41e823)
  - notes/design/dots-cycle-495-g06-outer-erasure.md (959aecd757e1b11707dcd71dda8c43fdfe306f25)
  - notes/design/dots-cycle-495-g06-three-backed-names.md (14d0d75a52fc45d30b2d7df70b11a799f076be4c)
  - notes/design/dots-cycle-495-g06-where-visibility-footprint.md (ecb9a9892a0319f03690be24a88495ec138d5022)
  - notes/design/dots-cycle-495-g06-no-unnamed-center-alias.md (1f131fbafa7935d1b44d30b2a71885d300b76514)
  - lean/Yulang.lean (1e59c7d38aa80129eba136a875ce13b00b3d1540)
- 全新規 Lean を依存順に Lean 4.35.0 で lean --trust=0 -DwarningAsError=true、終了 0。対象の Lake ビルド lake --no-cache build --wfail は全 9 対象で終了 0: Cycle495I74OuterMaskProfile (2 jobs)、Cycle495I74BackedTailMaskProofs (2 jobs)、Cycle495I74IndexedTailMaskProofs (2 jobs)、Cycle495I74IndexedTailMaskExamples (4 jobs)、Cycle495I74BackedAliasPathExamples (5 jobs)、Cycle495I74OuterErasureExamples (2 jobs)、Cycle495I74OriginalMaskTripletExamples (6 jobs)、Cycle495I74MaskVisibility (7 jobs)、Cycle495I74NoCenterMaskName (5 jobs)。
- 旧 X4・C492 G05 と C494 既存の実例は現行 exact source を別に再演し 37 件、全て標準公理のみ（ログ SHA-256 acfac6a4e6536d0e7f32d6d6adcb8f3a2d22a6b6a7c93c030c0478905c631fa4）。新規 69 件に禁止構成なし。
- source 閉包 SHA 一致 4691、欠落 0・未同定 0、一覧 SHA-256 328f2a32ef1d66808897a2f951e03da31afac1c61e0cad69d048886cdb8d97bd。既存のビルド済み依存を再利用し、全 lake build と tools/verify-lean.sh は監督役だけの作業なので未実行。全体 PASS と統合は未確認。
- 書込みは work/dots-main のみ。開始 work との差分は報告・心拍を含む 34 パス。既存は集約 import 追記と心拍のみ、集約 Audit と README は byte 不変。
- 実開始 2026-11-28T18:28:38.273Z、権威 dc51fb0613f5df358f1ff4cc86a39dff22981a8b、開始 work bf48d1b9fb727e35dcbf72335dabcf998bf2ae88。時刻の心拍は開始 f1c49cc9fcadc8074843477d42f9fc7214107c9d、10分 6dcc0444931179ea6dc22c0a0274166104f271ab、以後上記、終了記録の作成 2026-11-28T19:18:38.841Z。使用量枠は不明。

## 削除確認

同じ権威 Lean tree を再読。現行 10,732 source の reverse census では旧18入口全てに通常 production と個別 Audit の直接依存がある。例: WhereSamePhase454 は WhereSamePhaseSource454 と Cycle454I74WhereSamePhase、HomogeneousClosedEntry459 は EligibleFieldStart461 と Cycle481I74FlatDispatchActual に残る。明細一覧の SHA-256 は 9b00fe1973e5c52299cde530ecb236189261c73aae2744400d8d7685b42d47e1。削除・移し替えは 0。凍結の中央 Audit/README に触れず、新規個別 Audit のみ。
