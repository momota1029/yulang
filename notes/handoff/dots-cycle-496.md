# cycle 496: open-record の元 where 入力の判定と証拠

現在の指示 I-100、C495 の完了報告、現 specification を再読した。ChatGPT（作業モデル名不明）、Lean 4.35.0、Lake、GitHub を使用。Yulang で委譲なし。以下は G06 の元の literal where 候補に対する局所証明。G05 の固定結果と G04Entry は変更せず、G07 の一般の closed residual には進んでいない。

## 達成したこと

1. **下端の既知性とその否定を有限に判定（局所健全性・完全性）。** 任意の普通制約状態および独立に渡された適合 provenance 表の下で、実 interval と変数間の ordinary atom から作った有向到達を閉じる。次に相互 bound と、source または完了出力として使用できる変数式だけで alias 到達を閉じる。実下端から届く使用可の constructor 行があるときに、かつそのときに限って既知。自己同一は列挙領域外でも reflexive。中間表は各 pivot で具体化し、効率の主張や経路最短性はしない。未知側についても、有限 bound 閉包と alias 領域を構成し、供給できることと知る constructor が無いことの iff を示した。rank を使う小さい証明書は別の十分条件。join や片側 bound は constructor を作らない。
2. **元の literal where 候補の報告（局所健全性・完全性）。** 任意の FullProblem・origins/座標候補・元 roster の提案・別途与えられた provenance 表に対して、元の需要の raw 根 K2 を先に処理する。実 center にある既知 non-Int scalar なら候補だけが不一致。合えば元の source から作った三位置と相関を保ち、既知 Int の裏づけがある状況で実 lower の遅延／可読を分ける。未確定 center や認識範囲外はこの入口では報告が無いので、それだけで保留とみなさない。報告側の ordinal、clause ID、発生位置、lower/center/upper のすべてを検査。interval に書いてある名前を付け替えず、実 bounds が推論できる場合も受理する。legacy X4 が持たない reflexive interval は足さない。適合モデル一つ一つで同じ元の head/where の相関が保たれる。辞書・候補選出・子の発行はしない。
3. **raw K2 は readiness projection の外（健全性・完全性）。** 任意の元 ordinary state と要求引数で、実 normalized decoder の少なくとも一つの構造辺を踏み、元の下端へ raw alias で戻るかを計算する。既存 RootCycle および旧 indexed wire が存在することと同値。純 alias cycle と、元に戻らない下流だけの cycle を除外する。未完の行も raw graph ではカウントする。元根 K2 は既存 R6 の書き込みなし拒否を再構成できる。I-93 の一般の型商／inline にまだ表現されない K2 を閉じたとはしていない。
4. **供給が増えたときに同じ候補の何が変わるか（局所入力健全性、補助）。** 同一 raw State で同じ使用可行集合なら、表示順・重複・source と release を区別する表現の違いで結果は変わらない。同じ元形が実際に fit し、使用可行集合が増えるなら、既知は既知のまま。保留が可読になった場合は、同じ occurrence と三つ組について、使用可になった正にその constructor 行か、既存末端に至る実経路に追加された変数 alias 行がある。未完のみの元式でも、Fit する全モデルで同じ型を強制する場合がある。それでも独立の利用根拠なしに Ready にはしない。
5. **残部名や packet 検査との境界（局所入力健全性、補助）。** C495 の clean 三位置、既知 center、同じ State の fit がそろえば同じ報告で可読、かつ全 fit で三位置の mask と裸 tail が同値。逆は成り立たない。同名 field が隠れる実 fitted lower は Ready だが、その logical name が mask とはいえない。まだ発行していない where 入力の readiness と、別途実際に要求されたときのその根 K2 を取り違えない。packet 入口で、提示した source／output 行が実 ordinary state に存在することを検査する。偽の物理行は報告を供給できないが、偽の packet が元根 K2 を消すこともない。release の authority 自体はこの検査から作らない。
6. **非 Int の正の証拠の範囲を監査（補助）。** 既存の scalar 報告をそのまま保ち、別の補助で任意の適合表から実 alias と正しく整形された nominals／record／variant／pair／empty record の head を読めた場合に、同じ元 Int pattern は任意の fitting model で読めないと示した。これまでの non-Int scalar を含むが、旧診断からの置換・全候補レポートへの挿入は行っていない。実 pair の適合モデルと release の有無の対照を追加。任意の raw constructorTag を代用してはいけない。誤った引数個数の Str には raw tag があっても、既存 denotation が bottom となり Int の部分型に入る実モデルがある。


## 主な Lean 宣言

- `FiniteClosure496.run_exact`、`check_directed_bound_exact496`、`projected_alias_graph_exact496` は任意の元状態・任意の端点で実到達と論理を両向きに接続する。 `check_projected_constructor_exact496`、`finite_projected_unknown_receipt_iff496`、`computed_projected_unknown_receipt_is_exact496` は供給済みで付着した表に相対的な既知／未知。
- `check_original_where_span_exact496`、`retained_span_correlates_the_same_model_in_all_modes496` は本物の bounds と各原 mode を使う。 `check_original_where_report_exact496`、`original_delayed_report_keeps_the_actual_frame496`、`original_ready_report_keeps_the_actual_frame496` は同じ元候補・全三位置。 `checked_local_field_mismatch_excludes_exactly_the_reported_candidate_head496` は任意の fitting model と任意の捕捉で指定候補だけを排除。
- `check_raw_site_cycle_exact496`、`IndexedRawCycle496.exact_raw_cycle_decision_iff_existing_checked_wire496` は元 state と実需要の旧判定。 `raw_root_report_reconstructs_the_existing_R6_rejection496` は実 root の旧報告。 `verified_legacy_pending_still_has_its_local_delayed_report496` は任意の既存 verified X4、実 roster cell と同じ int の独立裏づけがある場合に両報告を保つ。
- `gained_constructor_has_an_actual_new_route_reason496`、`an_original_delayed_report_can_only_delay_or_read_at_the_same_site_after_release496` は同一 State で供給変化の実座標を示す。 `an_original_certified_mask_triplet_has_the_same_ready_report496`、`known_original_lower_can_be_incompatible_with_a_same_named_mask496` は可読と残部名の境界。 `packet_original_where_is_exact_off_raw_root_cycle496` は実 root cycle が無いときの物理添付と局所判定の iff。

- `positive_typed_mismatch_excludes_that_original_where_head496` と `erroneous_primitive_arity_has_a_raw_tag_but_bottom_semantics496` は raw 既知性から意味的型不一致へ飛ばないための対照。

## 対照・仕様照合

元三位置 ⟨2,5,8⟩、元候補 ordinal 1、clause 66、occurrence [61,89,0]。同じ fitting model のまま owner 77 の実逆向き alias を使えるときだけ lower が可読になり、別 owner・位置を動かす・三位置を入れ替える・別 ordinal は通らない。実 str で元 int pattern が不一致の、適合するモデルもある。下端の未解決と str の取り違えなし。直接辺無しの transitive bound と、旧 X4 の reflexive case の双方を通した。下流だけの raw cycle、alias だけの cycle、隠れた同名フィールド、偽物理行、子を本当に要求した場合の別の raw K2 を別々に検証。既存 C495 の mask 付き用例と同じ selector に接続した。

現仕様 §4.3、§6.3 の「出力の等式自体は K2 に使う／展開には独立の根拠が要る／実 record tail を使うまで遅延」と §10.25–28 を照合。Yulang2 の最新監査の X4 は record-tail 型注釈を実機で表せず、旧 runtime spread は型レベルの証拠にしない。Yulang2 実機の再実行なし。G06 全体（任意の open head、全候補優先順、選出／where 発行への接続）は未達。G04Entry から authority を再構成しない。次の候補は、実候補 tape の同じ roster に入る局所 report の反映、又は既存の型付き拡張を外部から渡された際の残部名 transport。新たな仕様判断や質問ノートなし。

## 検証・公開

- authority: dc51fb0613f5df358f1ff4cc86a39dff22981a8b、standing 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-100 5dbffec4b4d8b9b6664230cb5f7773b9b9d71301。直前の公開 dfa3836b851a490ea24ee74b5de6b4f5c1096c3a から 46 個のファイルを追加し、この報告を新規追加。Yulang umbrella は import のみ追記、心拍更新、既存 Audit.lean・README.md・spec・旧モジュールは無変更。work/dots-main のみ。
- 6 段階の focused strict: Lean 4.35.0 --trust=0 -DwarningAsError=true（各 exit 0）。公開 commit の各ファイルを取得して同じ strict で再実行し、ローカルと出力の SHA-256 が一致した。名前付き監査 107 件（依存なし 1、他は Lean 標準のみ）。追加の禁止構成なし。
  - A 384a6d188cedde41c1c9e0e3135437a41bb8186e、監査 22、strict SHA-256 38f71fb1494daa42d6a68453df40194f7945b95bb9e768a3d10f0c8034e9d86a。
  - B e161c77bb8513f1dff36c9b8a5229af82174d55f、監査 41、strict SHA-256 718e2251b5fe05c7d7b5e739c751f79a4d7edb736d1772349cded2e5f9c0f006。
  - C c6a6f85e050a0aa34795750feae2fe38fe0cb128、監査 18、strict SHA-256 88551afa49f02a4f978c208ab68419fb4222f055fcd0fa675a51303453e36dd9。
  - D d9b32fc20eb896780964d1d6c80c218d1b4a7d9c、監査 11、strict SHA-256 eed4676bec451c659c5b08928b5e804a2d01064183aac925a206a94bac55a1ba。
  - E d6d4be27b93dc993bc5e24a63974719e6ebc1ed8、監査 6、strict SHA-256 2581d94fdcb9b14a8f00f7caadcbd85b682271630fa9d887356c000616f12127。
  - F 87e67b6d20885fc21bfc82f0446d970e39b336fc、監査 9、strict SHA-256 cdeb236009eca12ae11ae5ea5c056944a8844f0e416a219b7088f98ded8e5c5d。
- 小規模 Lake targets A–F まで各 exit 0、(3 jobs) / (10 jobs) / (11 jobs) / (10 jobs) / (9 jobs) / (5 jobs)。旧 C414・C492・C494・C495 の pinned fixture を再確認、監査 78 件、exit 0、SHA-256 6b679ba5a482098ea21c272538c40f35d1618ff9ebacaecf4e840e379d4a6b79。
- 追加の実行 smoke: 6 ケースとも true、ローカルと公開取得版で一致（SHA-256 6bbb4fb214212d1fd3d1a84b515b85180428fa070e3b98b9e1b75925b258c054）。
- ソース依存の照合 4592 件、missing/unknown 0、SHA-256 7ff814c42518c2d483d8f70f86904fc906a170c3b796989ddaf0448d907e8e1c。全体の lake build と tools/verify-lean.sh は監督役に残した（未実行）。
- 削除明細: 0 ファイル／0 宣言削除。authority Lean 10,732 件の exact import census（9b00fe1973e5c52299cde530ecb236189261c73aae2744400d8d7685b42d47e1）で、I-100 指定の18候補すべてに production と専用 Audit の直接 import が残る。leaf／固定声明も変更なし。追加は production 19、専用 Audit 11、設計メモ 16。
- 開始 2026-11-28T19:31:58.188Z、報告 2026-11-28T20:22:00.668Z、経過 50 分。使用量の枠は不明。
