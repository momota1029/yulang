# cycle 492: 固定された G05Goal を Lean で閉じる

道具: ChatGPT（作業モデル名は不明）/ Lean 4.35.0 / Lake / GitHub; 委譲: なし

## I-100 の期限での判定

**固定された `G05Goal` を証明済み**。定義を一切変更せず、`fixed_g05_goal_holds_with_the_original_demand_scoped_dispatcher492 : G05Goal` を追加した。任意の元 `FullProblem` とその `CheckedTable` に対し、同じ既存 `checkFlatWithDemandScopedG05Tag488` を全節で用いる。

1. 任意の元座標・許可・局所 decoder・旧報告・旧 witness に対して、旧タグ同士の Bool は `check_full_flat` と一致。旧報告に新証拠、新報告に旧証拠を組み合わせた二つの交差タグは常に false。引数ゼロ・非空を両方確認。
2. `G05ExactVisitInputs487`・`G05ExactLocalProtocol487`・同じ `p.state` の `FitsFull` モデルへの局所証拠の含意を前提に、新タグが受理した任意の組は、元の需要座標、全候補の独立な exact report、元 State の**全ての**適合モデルでの報告証拠を保つ。
3. 同じ独立な visit と局所 protocol の前提で、任意の独立に exact な報告に、同じ元座標で当該 dispatcher が受理する有限 witness がある。引数数による追加の前提も、観測列の表記順の仮定も、C491 の実行可能な emitter 前提もない。

残っているのは固定命題に元からある独立入力・局所意味・モデル証拠の**前提**と、別問題のそれらの compiler による供給、一般照合器、辞書合成、全体の NoFalseRejection A。`G04Entry` は変更・証明せず。G06 へ先回りしない。新しい設定の判断依頼なし。

## 実際の証拠を扱う境界

- 局所 protocol を分離。任意の受理済み組の健全性は、decoder が実際に出した判定の独立な意味と、元 State 全適合モデルへの証拠だけで言える。decoder が全種類を encode できることは不要。逆に、一つの独立 exact report の witness は、その報告に出る非循環行に対応する token があれば存在し、別の入力に対する decoder の健全性までは使わない。独立な意味を decoder の値域で置き換えた仕様ではない。
- 既に exact かつ受理済みの組で、報告全体に対する同じ State のモデル証拠は、その同じ wire の実際の非循環行・登録 ordinal・元宣言・実 token を読む結果に対応したモデル証拠と同値。K2 の構造証拠は独立 exact report 側にあり、そこには局所 token を要求しない。
- 任意の有限候補リストを token の供給に使うときは、各元非循環 slot で名指しされた判定を返す token のうち最初のものを試す。これは判定を選ぶ手続きではない。exact visit と局所 decoder の健全性の下で、有限 menu から wire が得られるのは、報告が exact で、その各実非循環行の判定に対応する token を menu が持つとき、ちょうどそのとき。生成されたそのままの wire は unrestricted decoder の既存入口でも通る。
- すでに exact な報告が有限 menu から生成できないなら、証拠のない実非循環行があることと同値。別の判定や K2 拒否への丸めはしない。menu の追加は同じ報告の証拠存在を保つ一方、選ぶ token の byte 列が同一とは限らない。全可視行が実 K2 の報告は空の local menu でも生成可。

[閉じた契約と境界](../design/dots-cycle-492-g05-closure-boundary.md)。

## 実入力と否定対照

- 実 arity 0 の fixture に対し、健全だが独立な未解決判定まで encode できない decoder でも、受理した報告の exactness は言える。逆に狭い独立ルールを網羅するが別の判定も受け付ける decoder で、正しい任意一件の報告は reify できる。いずれも protocol 全体を満たす例と読み替えない。
- 元の具体的な適合モデルのある非空実例で、実 K2 と二つの rigid match と未解決を保持した同じ wire を確認。局所モデル証拠を任意の偽命題にしても既存 Bool がそれを与えるわけではない。実 K2 の元候補・元引数・同じモデルで通る有限 constructor return は別に保持。
- 実候補の有限 menu では、無効 token を先頭に足しても正しい判定を保つ。未解決の元 ordinal 4 の token だけを抜くと完全 wire は得られないが、bare の実 K2 `[1]` は変わらない。registry を実際に並べ替えた例では新しい元 ordinal `[0,1,3,4]` に対応する menu が通り、旧 ordinal を使った menu は失敗。実訪問しない元引数にしか許可を置いた例は bare で allSafe、偽の陽性報告は不成立。全行実 K2 の例は空 menu のまま `[none,none]` を返す。引数ゼロの別例では、menu に前置した別 token を選んでも既存の unrestricted decoder で同じ判定を受理する。

追加具体例は非公開の補助試験として個別に検査し、公開 Audit から別 Audit を import していない。

## 削除の明細

権威の 10,732 Lean source の正確な SHA から再集計。候補 18 旧入口すべてが通常 production と個別 Audit に今も直接 import される。例: `WhereSamePhase454` は `WhereSamePhaseSource454` の元 `InternalReport` と `exactReport` に使われ、`FlatDispatch481` も旧 raw-grouped 入口を直接呼ぶ。削除できる未参照対象なし。既存ファイル・宣言・import の削除 0、移し替え 0。凍結 Audit 集約・README 不変。C486 の削除は再計上しない。

直接 import の再確認（各行は通常モジュールと Audit の代表一例。直接参照の総数も併記、一覧 SHA-256 `9b00fe1973e5c52299cde530ecb236189261c73aae2744400d8d7685b42d47e1`）:

- `RetainedSplitEntry446` (6): production `GeneralDeclarativeI65I74RetainedLocalHeader446.lean`, Audit `Cycle446I74RetainedHeaderBoundary.lean`。
- `WhereSamePhase454` (3): production `GeneralDeclarativeI65I74WhereSamePhaseSource454.lean`, Audit `Cycle454I74WhereSamePhase.lean`。
- `WhereGuard450` (5): production `GeneralDeclarativeI65I74WhereLegacy450.lean`, Audit `Cycle450I74WhereGuard.lean`。
- `SelectedEntry447` (6): production `GeneralDeclarativeI65I74OpaqueRead448.lean`, Audit `Cycle447I74SelectedEntry.lean`。
- `OpaqueEntry448` (3): production `GeneralDeclarativeI65I74OpaqueVisibility448.lean`, Audit `Cycle448I74OpaqueEntry.lean`。
- `OpaqueWholeEntry448` (6): production `GeneralDeclarativeI65I74ListSiteRead449.lean`, Audit `Cycle448I74OpaqueWholeEntry.lean`。
- `ListSiteEntry449` (4): production `GeneralDeclarativeI65I74ListFrameHead449.lean`, Audit `Cycle449I74ListSiteEntry.lean`。
- `ListFrameEntry449` (5): production `GeneralDeclarativeI65I74ListFrameWireOrder449.lean`, Audit `Cycle449I74ListFrameEntry.lean`。
- `WhereGroupedEntry453` (7): production `GeneralDeclarativeI65I74WhereGroupedSource453.lean`, Audit `Cycle453I74WhereGroupedEntry.lean`。
- `RoutedRecordEntry455` (5): production `GeneralDeclarativeI65I74MixedNative456.lean`, Audit `Cycle455I74RecordNonfirst.lean`。
- `RoutedMixedEntry456` (5): production `GeneralDeclarativeI65I74RoutedNominalPoint456.lean`, Audit `Cycle456I74RoutedMixedEntry.lean`。
- `RoutedNominalMixedEntry456` (5): production `GeneralDeclarativeI65I74RoutedReadyHeader457.lean`, Audit `Cycle456I74RoutedMixedComposition.lean`。
- `RoutedReadyRecordEntry457` (4): production `GeneralDeclarativeI65I74RoutedReadyMixedEntry457.lean`, Audit `Cycle457I74RoutedReadyRecordActual.lean`。
- `RoutedReadyMixedEntry457` (5): production `GeneralDeclarativeI65I74InlineVariant458.lean`, Audit `Cycle457I74ReadyReportBoundary.lean`。
- `RoutedInlineVariantEntry458` (6): production `GeneralDeclarativeI65I74InlineNominalPoint458.lean`, Audit `Cycle458I74RoutedInlineVariantActual.lean`。
- `RoutedInlineStructuralEntry458` (7): production `GeneralDeclarativeI65I74HomogeneousClosedEntry459.lean`, Audit `Cycle458I74RoutedInlineStructuralActual.lean`。
- `ProjectedClosedEntry459` (5): production `GeneralDeclarativeI65I74HomogeneousClosedEntry459.lean`, Audit `Cycle459I74ProjectedClosedActual.lean`。
- `HomogeneousClosedEntry459` (8): production `GeneralDeclarativeI65I74EligibleFieldStart461.lean`, Audit `Cycle459I74HomogeneousClosedActual.lean`。


## 追加ファイルと定理

段階 A（`14978229e51da4733ecf82e5febf57c42768f102`）:
- `lean/Yulang/GeneralDeclarativeI65I74G05Close492.lean` (`c2ff8930f7a264bf611a77ffc0289a1db7f6bcc5`)
- `lean/Yulang/GeneralDeclarativeI65I74G05SplitContract492.lean` (`97fb042b897495750c3f17fe9bd29cc3bbc8fc68`)
- `lean/Yulang/GeneralDeclarativeI65I74G05WireEvidence492.lean` (`19fbd19f077cb668bd68afdb2ea85383d144fe06`)
- `lean/Audit/Cycle492I74G05CloseProofs.lean` (`def48cb1c235aef123afa93c658264b315dd0001`)

段階 B（`e2f0cfbadbd657d48e169abc453fb69da0b7a384`）:
- `lean/Yulang/GeneralDeclarativeI65I74G05FiniteLocalMenu492.lean` (`8776ffca87d4f5f675b60fb5a9d2a3cc563338b7`)
- `lean/Yulang/GeneralDeclarativeI65I74G05ReaderExtension492.lean` (`2681b6264ae0290dc455ea590fad7ac930f56851`)
- `lean/Yulang/GeneralDeclarativeI65I74G05MenuReportReification492.lean` (`d9356e4feb8bf4d78839a4bab90c665069e72b46`)
- `lean/Audit/Cycle492I74G05MenuProofs.lean` (`7e3a2f2fd197386fc78846d5266ce827276e3583`)

段階 C（`f2cc2c4bb4cc8ea80057557ea5fe3bb68507fc11`）:
- `lean/Yulang/GeneralDeclarativeI65I74G05MenuBoundary492.lean` (`5993ef9d14876872087596a0045aa039fe5d6bbb`)
- `lean/Audit/Cycle492I74G05MenuBoundaryProofs.lean` (`ab2dbbcc23e70d96827885398f08a7c61de10ca9`)

`lean/Yulang.lean` に production import 7 行を追加。中央 Audit と README は不変。設計ノートは [契約](../design/dots-cycle-492-g05-closure.md) と [境界](../design/dots-cycle-492-g05-closure-boundary.md)。

- `fixed_g05_goal_holds_with_the_original_demand_scoped_dispatcher492`: 固定 G05Goal 全体。同一の既存 dispatcher で旧 Bool、元座標と全適合モデルでの健全性、独立 exact report の有限 witness が揃う。
- `g05_decoder_range_has_both_formal_protocol_directions492`: 任意の局所 decoder とその値域には、値域の定義から形式上の protocol の両方向が成り立つ。独立な意味の代用としての主張ではない。
- `g05_report_local_meaning_can_transport_only_at_its_actual_nonrecursive_rows492`: 元の exact report で、実際に掲載される元宣言の非循環行だけで意味 a から b への含意があれば、同じ報告は b にも exact。
- `g05_accepted_wire_is_sound_from_only_the_local_decoder_soundness_direction492`: 任意の受理済み組に対し、exact visit、実際に読める判定の独立な意味、全 FitsFull モデルでの局所意味の健全性から、元座標、独立 exactness、全モデル証拠。token producer は不要。
- `g05_exact_report_reifies_from_local_token_availability_at_its_reported_slots_only492`: 任意の独立 exact report に対し、exact visit かつその報告に出る非循環行が各々読める token を持てば、元座標に受理される witness。decoder の全域健全性は不要。
- `g05_exact_accepted_wire_needs_model_evidence_only_at_its_present_local_tokens492`: 任意の exact かつ受理済みの組で、各 FitsFull モデルに対する全体証拠と、その組の実 payload の実非循環行に必要な局所証拠が同値。
- `g05_wire_soundness_can_use_local_evidence_for_only_the_actual_receipt492`: exact visit と、decoder の実読取りが独立な局所意味を持つことの下、同じ受理済み wire の実 payload に対する局所証拠だけで、元座標・独立 exact report・全適合モデルでの証拠が出る。
- `restricted_g05_codec_decodes_iff_original_success_and_actual_menu_membership492`: 任意の元 slot の token で、制限付き decoder が判定を返すことと、元 decoder がその判定を返しメニューに token が含まれることが同値。
- `a_successful_g05_menu_emission_is_in_the_menu_and_decodes_as_the_requested_verdict492`: 任意の slot と所与の判定に対し、生成された token は実メニューの要素であり、その判定を元 decoder で返す。
- `g05_finite_menu_emitter_succeeds_iff_a_checked_token_is_in_the_given_menu492`: 任意の元 slot の所与判定について、メニュー生成が成功するのは、同じ判定を返す局所 token がメニューに存在するとき、ちょうどそのとき。
- `every_verdict_decoded_by_a_restricted_g05_checker_can_be_reemitted_from_its_menu492`: 制限付き decoder がある入力を読んで判定を返すなら、同じ有限メニューでその判定を再生成できる。その token が同じ byte 列とは限らない。
- `a_g05_decoder_extension_preserves_accepted_reports_without_rewriting_any_local_token492`: 全 slot で既存の成功した読みを保存する decoder 拡張なら、以前受理された wire と報告を同じ token のまま受理する。
- `emitted_g05_menu_wire_also_checks_with_the_original_unrestricted_decoder492`: メニューから生成された任意の wire は、元の unrestricted decoder を使う同じ入口でも受理される。
- `accepting_a_g05_wire_under_a_menu_supplies_every_reported_nonrecursive_menu_case492`: メニューに制限した入口で受理された任意の報告に対し、その報告の各実非循環行に対応する元 slot に判定を返すメニュー要素がある。
- `g05_finite_menu_produces_a_wire_iff_the_report_is_exact_and_its_own_slots_are_covered492`: 任意の報告に対し、exact visit と局所 decoder の独立な健全性があれば、メニューから wire を生成できることは、独立 exactness と各実非循環行の証拠の両方があることと同値。
- `g05_menu_emission_is_exactly_the_first_matching_payload_in_its_given_order492`: どの元 slot と所与判定でも、生成される payload はメニュー順で最初にその判定を返すもの。前にある要素はすべてその判定を返さない。
- `an_exact_g05_report_fails_a_finite_menu_iff_an_original_reported_local_slot_has_a_gap492`: exact visit と局所 decoder の独立な健全性の下、任意の既知 exact report が生成失敗することと、実際に掲載された元非循環行の少なくとも一つに該当 token がないことが同値。
- `enlarging_g05_menus_preserves_the_existence_of_a_wire_for_the_same_report492`: exact visit と局所 decoder の独立な健全性の下、すべての元 slot でメニューを拡大しても、同じ任意の報告で wire の存在は保存される。
- `a_g05_report_with_only_required_cycles_needs_no_local_menu_tokens492`: exact visit と局所 decoder の独立な健全性の下、全掲載行が requiredCycle である任意の独立 exact report は、各局所メニューを空にしても wire が存在する。

## 検証

- Lean 4.35.0 で新規 source 全 10 本を `lean --trust=0 -DwarningAsError=true -o …` で検査し、専用 3 個の `lake --no-cache build --wfail Audit.…` も全終了 0（各 2 jobs）。A/B の公開済み source は固定 SHA から再取得して各々厳格再コンパイル、終了 0、ログ SHA-256 `ec60dee9cf9a3959cea460b354488ae9ea9fda703752fac5ec2dd079cb8257bd` / `c43652d2224daf027fbce037f83fb964074900424a4245de152801f4808b6a03`。3 個の Audit の 7/9/3 宣言は標準 `propext`・`Classical.choice`・`Quot.sound` 以下のみ。
- 段階 C は作業環境の再接続待ちで公開後の再コンパイルを実行できなかった。C の両 source は固定 commit から読み戻し、事前の厳格検査・focused build に使ったものと blob SHA および byte が一致。C の事前 focused build ログ SHA-256 `7b5017751a0b7032f99852ed23fadbc0d5fcdef38bf4da134dd8caeff055ad27`。全 10 新 source の公開内容は事前に検査した依存 source 一覧とも SHA 一致（到達 4664 本、欠落・未同定 import 0、一覧 SHA-256 `f2c6d960f1c13703dac011eae1f9ef007a1b28c77415b219ab2db41ed0e834b5`）。依存成果物は再利用。
- 開始時の work から取り直した C481–491 の旧 Audit 10 本の厳格再実行、4 組で終了 0/0/0/0。上記の具体例 4 組も厳格検査に合格。Lean 差分に禁止構成なし。固定 `G05Goal` (blob `f55081ccf832b142f39f69b4766910548e8f4626`) は開始時 work と終盤 work で byte 不変。監督役のみの全体 `verify-lean.sh` と全 `lake build` は実行せず、全体 PASS と統合は未確認。

## 経過と次の境界

- 実開始 2026-11-28T15:31:34.856Z、権威 `dc51fb0613f5df358f1ff4cc86a39dff22981a8b`、開始時 work `9cfe75b5ea4162fefc69536cd9475634bddf9c5f`。常設指示と I-100、前周 completed を確認。開始・10・20・30・40分の心拍 commit: `56905be4d54aee9e35f01e43ef01432b0033dfc2` / `06c3b82d11cbe79a555ddf2b1cfda1184beb44b4` / `14978229e51da4733ecf82e5febf57c42768f102` / `e2f0cfbadbd657d48e169abc453fb69da0b7a384` / `f2cc2c4bb4cc8ea80057557ea5fe3bb68507fc11`。2026-11-28T16:16:36.139Z の再読で権威、inbox、成果側 ref、心拍、保護ファイルに予期しない変更なし。
- 開始時 work との差分は最終報告と心拍を含め 15 パス（新規 13、変更 2）、Lean は新規 10 パス・既存 umbrella 追記のみ。50分目を目安に報告と終了心拍を同 commit に載せる。追加質問 0、指定 work ブランチ以外への書き込みなし。次は新しい指示に従い G06 の open-tail 保留と既知不一致の分離を確認する候補があるが、今周に先回りしなかった。使用量の枠は不明。
