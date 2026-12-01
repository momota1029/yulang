# dots cycle 524: G10 の元候補三値・物理 ordinal と選出

## 指示・範囲

- integration の実 standing orders と I-106 を読み直した。前周は完了済みで、G08 と G09 は固定命題・元前提のまま証明済み。凍結ファイルの変更なし。設計 C443 の行 G10 の小さい本物の範囲に進み、最初の公開で新しい G10Goal を一度固定し、その同じ命題を別モジュールで証明した。旧入口は削除なし。
- spec §6.2/6.3 の呼出側可視性、source input と関連型出力の分離、未確定と不一致、K2 優先を使う。I-103 の「普通の衝突は元 native の可能性を消さず、根拠が付くまで遅延」も維持。曖昧の最終化や duplicate import の言語意味は変えない。
- G10 の旧 C418 は同 tag の plain + int payload と str rival の手習い。今回は元の全可視候補の三状態と二つの ordinal の exact 反映を、既存 G09 の型付き入力の範囲で任意長にした。全 surface→source の実装完了を意味しない。

## 証明と受け入れ条件

1. **G10Goal（健全性・完全性）**。固定 SourceSupply522 のもと、任意の FullProblem・元 ledger・型付き元入力 reader について、各可視候補に実 raw ordinal / decl ID / 肯定的 match, incompatible, defer を持つ完全な report と checker が iff。元 slot の未読は三値のどれでもない。根安全と全 actual signed gate、保留なし、唯一の物理 match の場合にのみ実選出が返る。固定定理: `fixed_G10_goal_for_complete_original_source_marks524`。G10Goal における供給口はそのまま。供給命題を使わなくても成り立つ projection 部分と、実 producer の範囲を混同しない。
2. **signed K2 と元位置（健全性）**。`original_mark_and_signed_k2_reads_have_identical_uncompressed_ordinals524`、`g10_election_is_exact_against_independent_signed_K2_on_the_same_complete_source524`。どの物理候補からも独立に許可された return がないことと、読み戻した signed 全列の安全性を対応づける。根の raw K2 も別に必要。候補 full roster に穴がある場合は、signed code 自体が全負でも選べない。
3. **元実例（受け入れ条件）**。opaque nullary nominal では ID 100 と 102 が二つの別の本物の rigid miss、101 が唯一の match。raw `[0,2,3]`、可視 indexing `[0,1,2]`。未ロードの真の同型候補 112 を意図通り除外し、他 role 111 は raw で飛ばす。物理番号の圧縮、未読、miss の defer への書換えは失敗。元旧 C448 no-write report を実 prefit で照合。構造署名版では ID `[86,81,182]` / raw `[1,2,3]` に二つの実 I-103 guarded tag clash を独立 source から生成し、signed は全負。選出席 `(visible=1,raw=2,id=81)`。どちらかの rival を落とすと同じ安全 signed 列でも失敗。別の真正 pending 試験では ID 94 が defer、ID 95 が match、signed は全負だが選ばれない。未読・偽の負証拠と区別した。
4. **元の入力判断・全モデルでの soundness（健全性）**。`all_other_original_visible_seats_of_a_g10_winner_are_actual_model_sound_misses524` は選出後、各候補席の実否定に対し、任意の同じ old Fits で旧 native・whole plain・grouped の三つの supported positive lane を排除する。選出候補の元 inputs は同じ単一 old モデルで意味を持つ。これは supported lane に限定した反映。
5. **where と B6（健全性・完全性）**。選出した物理席を同じ proof-carrying reader で読み戻してから既存 B6 atlas を開く。実子 declaration 82 と typed RHS `[101,30,31,32]`、元 write `([710],2,0,80)` を照合。raw 1 の旧 report、子を省く、または lower を center に偽装した RHS は拒否。任意の postfit が old Fit とその物理書込みを保つことを証明し、無矛盾な実 postfit と、書込み前なら適合する Int target が適用後だけ消える実モデルを示した。body read の exact ⇔ は checked whole-plain のみ。
6. **source からの生成（完全性）**。元 checked frame と literal source rows から actual local packets を全引数について作る。個々の三つのタグ行、join、issuer、frame の同一 capture、ledger で裏付けられる行を照合。元の有限 head frames 一覧と元 child frames 一覧だけ（実 atlas・source ledger・signed 幾何は別途与える）から、上の三候補の全部、実 where、元 B6 report を生成。ローカル判断／候補番号／where forest／候補 report は外から受けない。有限 child 要求相異なる前提を明記。typed body の元候補は選出してから開く。
7. **共有 G09 と release 境界（健全性）**。同じ元 tape の G09 exact ambiguity が G10 を同時に選出させない（別 gate を与えても不可）。元の三候補は出力先を変えても三候補で、元 slot を欠くと読めない。実 lower が未解決出力の所有者から来る例では、center の衝突と raw signed 列がすでにあっても report なし。同じ普通等式と signed 列で、元所有者の release 後だけ選出と report が通る。これは与えた ledger の実境界の再生であり、一般の release scheduler の証明ではない。

8. **観測と優先順（補助・健全性）**。個々の実席の mark と未読の区別が同一なら、証拠オブジェクトや全 plain frame 候補表の順を変えても全 report と head 選出は不変。body の物理順不変性とは別。raw K2 と checked signed gate は先に short-circuit でき、実 nested 候補の return は center の真の negative と共存しても `.recursive [2]` で、どの typed 入力を渡しても選出を拒む。
9. **混合正例の自動入力と同じ席からの body（健全性・完全性）**。元の全引数に対し、正規化後に join 行を残さない plain の独立根拠、または承認済み unary covariant nominal の元の view を列挙して同一 frame に照合する。個々の供給済み独立 C521 judgment から有限の実 source packet が見つかり、完全な tape が読める。実 ID 91・visible 0・raw 1 では `[30,31,32,0]` と `[31,32,61,70,62]` を元 rows/views から生成。元入力順は plain, nonpoint native、出力先は 80, 81 の別の B6。mixed 実例は supplied `.allSafe [1]` で元 child frames から生成したもので、この混合幾何の generic signed gate 自動供給までは主張しない。body の reads と all-postfit 意味の両方向を同じ winner frame に繋いだ。
10. **未入手 atlas の分離（受け入れ試験）**。同じ普通状態・ledger・元候補で B6 atlas が無い実例でも、二つの否定と唯一の元 head は不変。その後の body read だけ失敗し、atlas のある元例では exact report が出る。出力要求や atlas の入手可否で候補を落とさない。混合候補表の被覆判定も独立な元 frame と iff で、同じ frame 証拠を重複して格納しても候補を増やさない。

11. **混合 signed の残差を特定（補助・反証）**。実 nonpoint native 引数の lower=22 は declared view を持つが、ordinary の全元等式の左端 10,11,12 とは alias が無い（有限 side cut）。ここから任意の C519 Positions・signed tally・receipt について、旧 ordinary-only signed 入口は二引数を読めず必ず none、という kernel 定理を示した: `no_old_ordinary_only_signed_tape_can_be_accepted_for_the_proved_real_mixed_input524`。混合正例が無効なのではなく、独立に型付きの named observation を読める signed source 橋が残る。古い入口が false を返すことを candidate mismatch と混同しない。

## 未確認・次の候補

- 一般 syntax から全 authored frame と全 candidate 証拠を無仮定で生成すること、全 native／その他の構造混合／同 tag nested rival の producer 網羅、全 where 固定点・停止性、任意の重複 proof event の B6 不変性は未証明。本周の exact renderer は supplied checked frames と対象正例の有限 scope に限る。根安全と head だけでは body が必ず成功するとは結論しない。M1 全体の主型性は未達。
- 次: この範囲外の native／構造混合候補を独立ソースから生成し、mixed の全 actual signed gate を自動生成する。G10 で「未読＝不一致」とせず、native が未確定なら元の待ち理由を残す。独立 source の同一席に複数の checked frame が返る場合は、body の child／output 観測を照合してから選出の証拠を再利用する。
- 質問ノートなし。新しい意味論選択、削除、性能計測は行わない。使用量の枠は不明。

## Yulang2 と仕様

固定された work/dots-audit の `notes/audit/x-oracle.md` の X6 を事前に照合。旧実機は構造 variant head を構文・lowering で受けられず、今回の guarded 構造例や新しい三値／ordinal と同じ判定を実機で実行できたとは扱わない。旧 C418/448 の証明・検査器と spec §6.2–6.3 を別の位置づけで読んだ。opaque bare は旧 Lean C448 へ同じ実例を渡して照合。旧 C418 Boundary/Core/Spec 三監査は開始時 Git blob 01fe33c8… / 304529fb… / 330ad712… と同一バイトで別作業木に読み戻し、必要な既存 Locator/NoHead/ModelFree 三依存も固定 blob から個別再構築。各 lean --trust=0 -DwarningAsError=true は終了 0、標準公理照会 42 件、従来の実例出力 [true,true,false,false]。新 Yulang CLI や旧 Yulang2 実機をこの周に再ビルド・実行したわけではない。

## 公開と機械検証

- 実開始 23:32:36 UTC、報告封印 2026-11-30T00:22:55.863Z。固定 integration/m1-final "ae2aa3d64d3acc662ac07ba802a46395e0327e5c"、開始作業枝 "95790a2d9594281a211ff8916bbf031a144c7fcd"。常設指示 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、封印時 I-106 inbox 2a9987042f07809d3b73e4388cfa4b2bd36c24b4。
- 旧 G07、G08 目標とその証明、新旧供給前提、固定 G09・今回最初に固定した G10 と従来検査の実 blob を読み戻し、順に b9c029c94b1adfef4f858f8f1354e9c0aae0a6de / 007d66eeb5be1cacd81c8c3cdbfabe1d53b9d579 / 2772809c7fb6bb678881f171c80e7d8188fcfa6f / 5822c17acf3012b65dd2bc4fbcb64bec0833e586 / eedd6bb54e3995e38f4d3fdedc344741083fbf95 / a2264a66994637572e2fc202bf7e10b6664c808c / 09a2a77ca5222d9047827e37fc359080b7359d05 / 7290f710f2416ae508f0dd10cb15f3147ffb13a8 / bb65031226c7ce828ce6f0661d3f906717d4c229 / 7034ea952def2994e6c97639f32f627636ff5171 / 40ad7672fde7acdb63bd439b01b3bb107559b89e / ada90fc4c50255c88a8002dc768d5ca146462e46 / a88a3bc7892551873b3b5ca7d4da71d9f0dd83a6 が一致。凍結 Audit と README、および spec は差分なし。
- 封印前 d14fdc909aaa415d03bc8a6a0b84ef18e0a90178 の正確な差分は 60 パス。新 Lean 本体 40、新監査 16、既存は umbrella の import 追記と heartbeat のみ。小分けを含むすべての新規ファイル、コードと監査の canonical Git blob を読み戻した。
- Lean 4.35.0。各公開 source と一致する別作業木で lean --trust=0 -DwarningAsError=true を使用、各組・集約は終了 0。専用監査の lake build --wfail 終了 0、17 jobs。公理照会 134 件は標準公理の範囲内。全体の Lake と tools/verify-lean.sh は常設の制限どおり未実行。
- 公開組（固定 commit / 公理数）:
  - goal: 32ae828f956e93f418dfe17f9cb4357007b26192 / 3
  - reflection: d0df5b5d0bb5930f389ae871d8a64e9d339df49d / 8
  - signed: 638bb51c3b6cd5c26bce03b81cd4a3f6013a1a73 / 9
  - bare: a4f0ce4a23951c77e12d87a2a3864726e1a883ca / 11
  - guarded: dc9d7ae8310357beb86b74d7e9f94ca1535d2c95 / 11
  - model: 6fb4b7130c396b03692e85902448b92c679a3052 / 3
  - body: a61f2b5ea6e79f6f33a8039e4302898a9422abe6 / 11
  - forest: 306f9f2fe04d66bff18d06d390f9f9b80ea16374 / 13
  - compiler: 5e2b1f3dda7956db14b393542cd490bbb8bc434b / 17
  - compatibility: 4cd534cf66e7d088f02071146532b51eaae90899 / 9
  - preflight: b22c574923c1879549e9e45eca0c18c542b4ba9e / 8
  - mixed: 535a563526b11bb44a9f01778cfd224c587d8397 / 14
  - mixed-emit: f233f59b47eaeb1fc8e5bad7cd042aedc2b22528 / 7
  - input-only: 9685a55f0c452e1c4999f97c9a99517759442659 / 1
  - mixed-catalogue: 90d7029b44bde78101549b0747ee99df2ed5d475 / 4
  - boundary: 9a5825447a7917c8b58d10264611fb44e42656a4 / 5

### 公開した新規ファイル

- lean/Yulang/GeneralDeclarativeI65I74G10Goal524.lean
- lean/Audit/Cycle524FrozenG10Goal.lean
- notes/design/dots-cycle-524-g10-original-candidate-marks.md
- lean/Yulang/GeneralDeclarativeI65I74G10MarkReflection524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10Election524.lean
- lean/Audit/Cycle524ExactOriginalMarks.lean
- lean/Yulang/GeneralDeclarativeI65I74G10SeatIntegrity524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10SignedElection524.lean
- lean/Audit/Cycle524OriginalSignedElection.lean
- lean/Yulang/GeneralDeclarativeI65I74G10ActualBareReader524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10BareElection524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10BareFixture524.lean
- lean/Audit/Cycle524ActualOpaqueRivals.lean
- lean/Yulang/GeneralDeclarativeI65I74G10GuardedReader524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10MultiGuardedFixture524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10PendingFixture524.lean
- lean/Audit/Cycle524ActualGuardedAndPending.lean
- lean/Yulang/GeneralDeclarativeI65I74G10ModelSeparation524.lean
- lean/Audit/Cycle524ModelSeparatedRivals.lean
- lean/Yulang/GeneralDeclarativeI65I74G10PlainBody524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10PlainReport524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10PlainEmitter524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10ActualBody524.lean
- lean/Audit/Cycle524ExactPlainBody.lean
- lean/Yulang/GeneralDeclarativeI65I74G10OriginalForest524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10ActualFrameEmission524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10ActualPostfit524.lean
- lean/Audit/Cycle524AutomaticForestAndPostfit.lean
- lean/Yulang/GeneralDeclarativeI65I74G10PlainWireInventory524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10AutomaticPlainArgument524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10AutomaticPlainTape524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10OriginalHeadCatalogue524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10FullAutomaticFixture524.lean
- lean/Audit/Cycle524PlainSourceCompiler.lean
- notes/design/dots-cycle-524-g10-from-source-frames.md
- lean/Yulang/GeneralDeclarativeI65I74G10G09Compatibility524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10SharedAmbiguityFixture524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10ActualReleaseEpoch524.lean
- lean/Audit/Cycle524SharedRosterAndEpoch.lean
- lean/Yulang/GeneralDeclarativeI65I74G10ObservableMarks524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10PreflightFirst524.lean
- lean/Audit/Cycle524ObservableAndPreflight.lean
- lean/Yulang/GeneralDeclarativeI65I74G10NominalGroupProducer524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10NormalizedPlainProducer524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10MixedHeadProducer524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10ActualMixedInputs524.lean
- lean/Audit/Cycle524ComputedMixedSource.lean
- lean/Yulang/GeneralDeclarativeI65I74G10ElectedMixedBody524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10MixedFrameEmitter524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10ActualMixedEmission524.lean
- lean/Audit/Cycle524ElectedMixedEmission.lean
- lean/Yulang/GeneralDeclarativeI65I74G10AbsentAtlas524.lean
- lean/Audit/Cycle524InputOnlyMissingAtlas.lean
- lean/Yulang/GeneralDeclarativeI65I74G10MixedCatalogueExact524.lean
- lean/Yulang/GeneralDeclarativeI65I74G10MixedCatalogueFixture524.lean
- lean/Audit/Cycle524MixedCatalogueExact.lean
- lean/Yulang/GeneralDeclarativeI65I74G10MixedSignedBoundary524.lean
- lean/Audit/Cycle524MixedSignedBoundary.lean
