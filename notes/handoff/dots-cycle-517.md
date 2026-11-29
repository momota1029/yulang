# Yulang C517 — G07 の残件を一つに確定し、G08 の合流後捕捉へ

## I-104 の期限（3 周目）

**G07 は未完。残件は一つ、`G07OriginalSplitSourceProducer517 : Prop`。**
`G07Goal515` も反例のある旧 `G07Goal` も書き換えていない。任意の元問題と独立
ledger について、固定の `SourceSupply507` から、その問題・ledger に共通する
一つの読み手を得る必要がある。読み手は各正確な元報告につき有効な代表木を一つだけ
読めればよい。各セルで必要なのは、同じ完全な需要／同じ物理 slot 上の型付きの
勝者（head と元の可視位置）と、別に読んだ元の有限本体の値・配置である。
候補全証拠木の列挙、相手の証拠 tape、計算済み B6 出力、書込み後のモデルは入力に要らない。
供給命題は証明・公理化していない。この実行経路に十分な境界であり、別の検査器にも
必要とは証明していない。

- `separate_original_head_and_words_replay_exactly_the_normalized_original_cell517`:
  任意の元の実セルにつき、元の head と実本体の数値列から、同じ元の可視・raw 位置、
  where 順と書込みを保った有限正規形のセルを B6 から読む。中心だけを照合し、
  head の下・上端と本体の下・上端を同じとはしない。元の二列は同じ完全な request と
  slot に限ってつなぐ。C509 の head (21,21,21)／本体 (95,21,96) は成功。
  中心 22 の差替えと余った末尾データは拒否。旧 Nat wire は変更なし。
- `replay_an_original_header_from_its_real_selected_head_without_receiving_any_rival_tape517`:
  任意の元の選択は、同じ型付き勝者と元の可視位置から全可視順で再生できる。
  それ以外の各候補には既存の実 native 不一致が必要で、未読や二重の origin から
  不一致・保留を作らない。fixture では可視 1、raw 2、宣言 92 を再取得した。
  `rebuilt_rosters_keep_the_exact_whole_report_and_match_the_split_cell_reader517`:
  任意の実アンカーをこの読み手で再生しても、辞書、実節と順、元の tree/writes は同じ。
- `closing_the_original_split_source_producer_closes_the_unchanged_frozen_G07_goal517`:
  上記の名前つき残件を仮定すると、旧平坦 Bool、異種タグ拒否、raw K2 の優先、
  すべての正確な元報告、適用した**同じリテラル行の後**の全 Fits の意味が揃う。
  前の型を int 等には決めない。I-103 の native 保留／証明書方針、record tail subtraction、
  hidden field、候補・子の順位は変えていない。残件の具体的な作業は、実 compiler の
  元勝者と本体が選択報告に先立って共有 slot で得られることの供給完全性。

## G08 に着手（閉鎖ではない）

- spec §6.3 と C443 G08 の実範囲を確認。元の同一 tag の plain binder 群（任意の
  有限順序木、2 個以上）を読み、実 origin・宣言・元引数・三座標の variant 行と、
  合流先の実 join 行を確認する。**全員が同じ合流後の Capture を取る**。腕ごとに
  値を分けない。任意の型を許し、Int 用の行を要求しない。
- `general_plain_local_report_has_a_witness_iff_it_has_the_original_judgment517`:
  任意の旧状態、実需要、局所報告について、有限 locator による Bool true の証人が
  あることと、元の行・origin の独立した所属、同じ宣言と元の並び、同じ全捕捉を満たす
  宣言的証拠があることが同値。報告側には発行元と各捕捉順、witness 側には物理位置だけ。
  全 Fits で正規化した payload の意味は、その実 join の値。一つの全 Capture の
  下端・中心・上端を各モードで読む。意味を出すために新しい等式を加えない。
- 三 binder の実例は (30,31,32) を三つへ割当て、str と variant 99 str の合流が
  ある具体的な Fit を与えた。個別腕、誤 issuer、順番の入替え、nominal を plain と
  偽る入力は false。元 root に循環を加えると実行前に false。plain の中の、
  訪れない腕だけの循環を新しい拒否理由にはしない。
- 既承認の unary covariant nominal は separate lane。plain 正規化は名付き型を
  作らず、元の nominal `Joined` を plain として読めない。実 `WrittenJoinEvent381`
  からだけ旧 B6 を再生し、旧の元 occurrence／raw ordinal／合流後中心と書込みを保つ。
  名付き型の分割に変更を加えず、未確認の nonplain の意味は決めていない。

- 正の読取りには、元 ledger の制限に実三座標行と実 join 行がすべて載ることも
  検査できる。同じ raw 行があっても未支持の join から正の報告は作らず、単に別の
  診断を作ることもない。同じ元宣言の二つの別引数について、位置を保つ有限順序表も
  検証。証人の交換・誤った元宣言を拒否する。旧 Bool をそのまま保つ局所の和入口は
  追加したが、旧 G07 完全性をそこで使うときの名前つき前提は明示したまま。

## 次

G08 は局所照合・有限証人・実モデルでの意味まで。任意の承認済み nominal 形状を
生成する証明、安定した全候補テープ、任意の where と実書込みを含む**全選択報告**へ
の接続は未完。次は元の G05 選択推論の局所候補を G08 の tagged judgement に結び、
旧入口と G07 の名前つき未完前提を保存して全報告への接続を検討する。
仕様上の新しい判断待ちはなく、質問ノートなし。新規 Rust／全体 CI／性能測定なし。
モデル名と使用枠は不明。

## 公開と機械検証

- 実開始 16:34:24 UTC。固定 integration/m1-final `33ecb111b792c9ab5475830b2dfc203251e80f49`、開始時の作業枝 `83e1da10acf3fcce490919388ca1993fd571b339`、I-104 の inbox `78bf97602f835ac34aca0f40b4e9120c2263552d`。上流変更はなし。
- 凍結 blob は旧 `d634582d5954faf69236e14b1df1ea2c2b2734c2`、新 `bb65031226c7ce828ce6f0661d3f906717d4c229`。期限の残件は `7034ea952def2994e6c97639f32f627636ff5171`。
- 封印前先端 `d26a42b54d23b85a672ec0aa4274ae3e0ade7507` の正確な差分は 37 パス、新 Lean 27。旧 umbrella は import 追記のみ、旧 Audit・README・spec と旧 Lean は変更なし。
- 公式 Lean 4.35.0。公開 blob と一致するソースに `lean --trust=0 -DwarningAsError=true`、集約と専用対象の `lake build --wfail` は終了 0（7 jobs）。公理照会 80 件はすべて標準の範囲。全体 Lake・`tools/verify-lean.sh` は実行していない。
- グループ（固定 commit / 公理照会）:
  - split: `23a3de47241d84c5fb2473234e0fb106c78d4636` / 16
  - roster: `93ca8659134ee2278dc14dd3d9ec2317c7111765` / 13
  - plain: `b7b4dbe83bfd1984b5eef9c88887c8c670f42148` / 23
  - localreport: `d5cc2cec0d2836e1711f0747792d4d2b621bf1c7` / 16
  - ready: `b48004aea7bfc51d3e38aebba9f7bc80d507b13a` / 8
  - inventory: `48accd2deb02ef58a815f105d57353ac4df0120b` / 4

### 追加した主要ファイル

- `lean/Yulang/GeneralDeclarativeI65I74G07SplitCellReader517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G07SplitCellRoundtrip517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G07SplitActualSlots517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G07FiniteSplitTables517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G07SplitSourceFixture517.lean`
- `lean/Audit/Cycle517I104SplitCells.lean`
- `notes/design/dots-cycle-517-separate-cell-source.md`
- `lean/Yulang/GeneralDeclarativeI65I74G07ReplaySettledRoster517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G07FindCheckedHeader517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G07ChosenInput517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G07ReassembleChosenAnchor517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G07SplitSourceBoundary517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G07ReplayedRivalFixture517.lean`
- `lean/Audit/Cycle517I104RosterBoundary.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G08PlainMergeSyntax517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G08ActualWholeRows517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G08WholePlainReplay517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G08PlainNominalDisjoint517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G08ThreePlainFixture517.lean`
- `lean/Audit/Cycle517G08PlainWhole.lean`
- `notes/design/dots-cycle-517-g08-whole-payload.md`
- `lean/Yulang/GeneralDeclarativeI65I74G08WholePlainMeaning517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G08ExactLocalReport517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G08WholeCaptureScope517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G08WholeReportFixture517.lean`
- `lean/Audit/Cycle517G08ExactLocalReport.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G08ApprovedNominalRead517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G08ApprovedNominalFixture517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G08LocalEnvelope517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G08SupportedLocalReport517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G08VisibleFixture517.lean`
- `lean/Audit/Cycle517G08ReadyAndApproved.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G08OrderedLocalInventory517.lean`
- `lean/Yulang/GeneralDeclarativeI65I74G08OrderedInventoryFixture517.lean`
- `lean/Audit/Cycle517G08OrderedInventory.lean`
