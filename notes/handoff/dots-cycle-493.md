# cycle 493: G06 の元 tail と候補の照合

道具: ChatGPT（作業モデル名は不明）/ Lean 4.35.0 / Lake / GitHub; 委譲: なし

## 範囲と到達点

最新の I-100 と C492 の完了報告を再読。C492 は固定 `G05Goal` を work 上で証明済みで、今回は C443 設計の次行 G06 の一つの土台に着手する。I-100 のとおり許可の生成や `G04Entry` には戻らない。spec §6.3 の record 引き算までの保留と §10.25–28 のモデル・相関の境界はそのまま。G06 **全体は未完**。固定 G05 と旧 X4 の既存入口・声明は byte 不変。

1. 出力なしの元 singleton point 需要について、元 origin の実 index・root／label／field／tail と二つの raw 行の存在を照合する。C414 の「全体がその二行」を「二行が実際に含まれる」に広げた。対象 tail の直接左辺・origin が無いことを別に検査。同じ元 root で既存の有限 escape を検査して、本物の raw-root K2 を保留のために隠せないようにする。同じ origin index で別の tail 名を渡すこともできない。
2. 直接左辺の不在は、別名に定義がないという意味ではない。実 raw Alias 上で一定と検証された rank が tail と他の行・origin を分けるなら、**任意の実 Alias** に到達しても定義行・origin はない。従って現在の元 ordinary State で構成子を知れず、同じ rows から source／完了済み output だけを読む任意の既存 `Supported` 投影でも知れない。既存の `Delayed` が言えるのは、実際にその tail を lower 名として使う引数を持つ、既に与えられた需要に対して。新しい候補選択や子の生成ではない。
3. 一件の候補の形は既存の `rosterCell485` で元 visible index と元宣言 ordinal の両方を照合する。一つの明示 int field、tail binder を同じ role で使う実 where、元の登録 int、role 表、coverage/header、出力 binder・関連型書き込みなし。その候補以外の宣言が可視でもよいが、選出・全候補の exact report までは結論しない。正しい元セルを置いた C414 の候補もこの局所検査を通る。

## 実入力の対照

- 既存の実 C414/X4 fixture は新しい検査と旧 pending を両方通る。無関係な定義行を別名に足した例は新しいものだけを通る。従って新しい raw 条件を旧 R6 の exact-scope pending と読み替えない。
- 元 tail そのものへの既知 `{}` 行または直接 Alias、ずれた origin、tail 名の取り違えを拒否。raw fragment 自体を残したまま元 root に実 variant 自己辺を足した例は、独立に raw AliasCycle を構成でき、同じ escape の提示を拒否する。
- tail 2 に直接行がなくても、実際の二行 `3 = 2` と `3 = {}` があれば既存 `Knows` が tail 2 へ届く。単純な直接不在は通る一方、rank 隔離証拠は拒否。逆に何も変えていない安全な X4 で rank を粗くしただけでも隔離が落ちる。失敗は certificate の不合格であって言語の不一致ではない。相互の実 bounds (2≤3, 3≤2) からも同じ既知構成子が届き、raw 直接不在は通るが隔離は落ちる。一方向の hidden-bound だけなら正しい単調 rank で隔離を通せる実例があるが、旧 pending は通らない。したがって隔離を制約全体の不在と読み替えない。
- 同じ実 `{}` 行に、ただ一つの output owner 77 からしか根拠を与えない対照を実際の `Supported` に載せた。owner 未完のときは投影にどの構成子も現れず、完了のときは同じ場所で `{}` を読む。raw graph の事実と、どの由来を読めるかを分離している。
- 異 role の宣言と同 role の decoy がある実 registry で、可視 index 1 と元 ordinal 2 の正しい組だけを受理。並べ替えると `(0,0)` が通り、古い `(1,2)` は落ちる。binder・int symbol・clause ID をすり替えたもの、既知 tail／実 Alias／実 root K2 の同じ候補も false。

- 実 int 行を空 record 行に置き換えた対照は元 field に既知構成子を持つが、この open-tail 証拠は通らない。元 X4 で併合検査が実際に通った場合には、lower 2 を持つ別途与えた実需要の `Delayed` を任意の `Supported` 投影について再演した。

## 残る境界

現時点の ordinary rows での十分な隔離証拠であり、arbitrary open-tail の必要条件でもない。親の raw 行の相互整合、型としての全ての知識の不存在、未発行の native/released output の不存在、実 where の生成、閉じた residual/correlation、既知不一致の独立判定、全候補の G06 入口/健全性/有限 witness は未証明。失敗から型エラーや K2 を結論しない。次の候補は、(i) 元 where の実捕捉から lower 名を導く、(ii) 元の端点を相関ごと保持した具体化と completed authority を区別する。一般 G04、G07 や言語の決定には先回りしない。質問ノートなし。

## 削除の明細

権威の Lean tree は C492 と同一。SHA 一致を再確認した直前の exact 10,732 source census で、候補18旧入口は全件が通常 production と個別 Audit に直接 import される（一覧 SHA-256 `9b00fe1973e5c52299cde530ecb236189261c73aae2744400d8d7685b42d47e1`）。例: WhereSamePhase454 は WhereSamePhaseSource454 と Cycle454I74WhereSamePhase、HomogeneousClosedEntry459 は EligibleFieldStart461 と Cycle481I74FlatDispatchActual が直接使用。削除0、移し替え0、凍結 Audit/README・固定 G05/G04・旧入口の変更なし。

## 追加ファイルと定理

段階 A (`7219af2e7ea86182e8dc0b7c4ab8ba316c0d8455`):
- `lean/Yulang/GeneralDeclarativeI65I74OriginalRawTail493.lean` (`bbdbb45dc1f11177952a501f935e82bed93546fc`)
- `lean/Audit/Cycle493I74OriginalRawTailProofs.lean` (`f3cf8f2d3ec777baa8495f4af83edb164489deb1`)
- [設計](../design/dots-cycle-493-g06-original-tail.md)

段階 B (`ae7b7d35c5e4f4708f1624e6b69ebfbfdac187ac`):
- `lean/Yulang/GeneralDeclarativeI65I74OriginalRawTailAlias493.lean` (`26820456d6a7d09f1dfbdb79117dfadb3768bf34`)
- `lean/Yulang/GeneralDeclarativeI65I74OriginalRawTailReadiness493.lean` (`7867ac99bac08407a57b43c3ab6a66a3db3e2e54`)
- `lean/Audit/Cycle493I74RawTailReadinessProofs.lean` (`d66369bb7b7633438dfb52d3c9a12180d664be4e`)
- [設計](../design/dots-cycle-493-g06-alias-boundary.md)

段階 C (`c53a45b9a8182fd4db08b2e86e5033a337236b76`):
- `lean/Yulang/GeneralDeclarativeI65I74OriginalRawTailRoster493.lean` (`7517f77f00c322b258725ad5a8d66a15bddb33c2`)
- `lean/Audit/Cycle493I74RawTailRosterProofs.lean` (`9055e2c85a715fd65d30fbd4529aa4bdad530eb2`)
- [設計](../design/dots-cycle-493-g06-original-roster.md)

集約 `lean/Yulang.lean` には新規 production の import 4 行だけを追加。中央の `lean/Audit.lean` は凍結のまま、段階ごとの 3 Audit は専用。

- `checkOriginalTailOrigin493_exact`: 任意の要求・origin index・提示座標に対し、検査成功はその実 index に同じ slot と literal open endpoint の origin があることと同値。
- `checkOriginalRawTailFragment493_exact`: 任意の要求と wire で、元 singleton point、実 origin と異なる三名、二行の存在、tail 左辺と origin の不在をまとめた独立 raw 条件を判定。
- `checkOriginalRawUnboundTail493_exact`: 任意の要求と wire で、元 raw 条件と同じ根の既存 escape の成功を同時に判定。
- `checkedOriginalRawUnboundTail493_excludes_original_root_K2`: 任意の受理済み raw receipt は元 raw 条件を満たし、元要求の実 raw-root K2 はない。
- `existingOpenTail414_supplies_original_raw_fragment493`: 旧 exact OpenInput の実 origin index と同じ根の escape があれば、元座標で新 raw 検査も通る。
- `originalRawUnboundTail493_rejects_direct_tail_row`: 提示した元 tail に実左辺を持つ任意の行が現在にあれば、その raw-unbound 検査は false。
- `originalRawUnboundTail493_rejects_root_K2`: 元要求で実 raw-root K2 が存在すれば、任意の提示座標と wire で raw-unbound 検査は false。
- `originalRawTailNames493_unique_for_same_wire`: 同一要求・同一 wire で二つの提示座標が raw 条件を満たすなら一致。
- `checkRawTailAliasRankSeparated493_exact`: 任意の wire の rank に対し、rank 分離検査は、元の全行左辺・全 origin が tail と別 rank であることと同値。
- `checkAliasIsolatedOriginalRawTail493_exact`: 任意の要求・wire に対し、隔離検査は元 raw 条件・根の escape・rank 分離の積と同値。
- `checkedAliasIsolatedOriginalRawTail493_sound`: 任意の受理済み隔離 receipt は元 raw 条件を満たし、根は raw K2 でなく、任意の実 Alias に左辺も origin もない。
- `checkAliasIsolatedOriginalRawTail493_rejects_actual_aliased_equation`: 任意の元 tail の実 Alias の到達先に、実左辺を持つ任意の行があれば隔離検査は false。
- `checkAliasIsolatedOriginalRawTail493_rejects_actual_aliased_origin`: 任意の元 tail の実 Alias の到達先に実 origin があれば隔離検査は false。
- `checkedAliasIsolatedOriginalRawTail493_has_no_raw_constructor_knowledge`: 受理済み隔離証拠がある元 tail には、現在の元 ordinary State のどの構成子 tag にも Knows がない。
- `checkedAliasIsolatedOriginalRawTail493_has_no_available_constructor`: 任意の completed と同じ現在の State に与えた Supported の下、受理済み隔離証拠の元 tail はどの tag も読めない。
- `checkedAliasIsolatedOriginalRawTail493_delays_demand_at_that_lower`: 任意の同じ ordinary State の Supported と需要で、実引数の lower が隔離した tail なら既存の Delayed が成り立つ。
- `supported_constructor_at_actual_tail_refutes_alias_isolation493`: 任意の同じ State の Supported が元 tail で任意の tag を読めるなら、当該隔離検査は false。
- `checkedAliasIsolatedOriginalRawTail493_cannot_be_ready_at_that_lower`: 任意の同じ State の Supported と需要で、実引数の lower が隔離した tail なら既存の Ready ではない。
- `checkOriginalTailRole493_exact`: 任意の role 表・番号について、実 role 検査は表が有効でその番号の実行があることと同値。
- `checkTailCandidateLocalShape493_exact`: 任意の実候補に対して、対象 head・where・出力なし・coverage/header・int 実解決の有限検査が局所形条件と同値。
- `checkOriginalRosterTailCandidate493_exact`: 任意の full 問題で、候補検査は二つの元 index と実宣言が合い、その宣言が局所形を持つことと同値。
- `checkOriginalIsolatedTailCandidate493_exact`: 任意の full 問題で、併合検査は raw 条件・同じ根の escape・rank 分離・元候補の四条件と同値。
- `checkedOriginalIsolatedTailCandidate493_sound`: 任意の受理済み併合検査は raw-root K2 を排除し、実 Alias に定義がなく、名指しの元候補を確認する。
- `an_existing_X4_candidate_checks_at_its_original_roster_cell493`: 旧 X4 の実候補を覆う任意の正しい元 roster セルで、実 int の名・binder・where ID を用いれば新しい候補検査も通る。
- `checkedOriginalIsolatedTailCandidate493_delays_the_named_lower`: 併合検査が通り、任意の同じ ordinary State に対する Supported の需要の実引数が当該 tail を lower に持てば、既存 Delayed が成り立つ。

## 検証

- Lean 4.35.0 で新規 7 本を依存順に `lean --trust=0 -DwarningAsError=true -o …`。各段階終了 0。各 `#print axioms` は 8/10/7 計 25 公開定理で、標準の `propext`、`Classical.choice`、`Quot.sound` 以下のみ。
  - A: 公開 tree から byte を再取得し、厳格再コンパイル終了 0; SHA-256 `31cf3070beecb3801678094937ab52b465cc90b43f45636707c4c8f1fcc1500e`。
  - B: 公開 tree から byte を再取得し、厳格再コンパイル終了 0; SHA-256 `508811e1cf7f6b21b606971642f07c506e6a44bfd173b70de607c1158025c24b`。
  - C: 公開 tree から byte を再取得し、厳格再コンパイル終了 0; SHA-256 `d1498324a8de3cf34052e3913eb4eea3bc9ef156b3f3ef94b3414a9bc9f3dd41`。
- `lake --no-cache build --wfail Audit.Cycle493I74OriginalRawTailProofs`、`Audit.Cycle493I74RawTailReadinessProofs`、`Audit.Cycle493I74RawTailRosterProofs` は各 2 jobs、終了 0/0/0。ローカル Audit は新旧とも厳格フラグを使用。
- C414 の Core/NoAuthority/Observations と C492 の CloseProofs/MenuBoundaryProofs は現行開始点から取り直し厳格終了 0、27 宣言。元 X4 fixture も権威 SHA を読み戻し厳格終了 0。新しい実例は非公開の 3 ファイル、21 定理を個別に厳格検査、終了 0、標準のみ。ログ SHA-256 は既存 `d03b82b833f2096746ede7b83bf8a185eb91ac409890e56dc6fdb6d7ef91ab2d`、具体例 `f6f5826620472656ed26f1ca7501400b541883408132eaddd2a14779e031fe27`。
- 対象群の依存 source は SHA 一致 4653、欠落 0、未同定 0、一覧 SHA-256 `8a1eda30b17a8cd9aef6811385d283baaad540d428eb2b1b54562e45cdfdc36e`。依存済み成果物を再利用。Lean 差分に禁止構成なし。監督役のみの全 `lake build`・`verify-lean.sh` は実行せず、全体 PASS と統合は未確認。

## 経過

- 実開始 2026-11-28T16:26:22.212Z。権威 `dc51fb0613f5df358f1ff4cc86a39dff22981a8b`、開始ワーク先 `aae2421b6dfaf2060c8d2d21f1c798fc3f50a35f`。開始 / 10 / 20 / 30 / 40 分の心拍: `56283756e6b7ec9655d3338cbda9579e56d6abe2` / `593f15efe2fa4c3752d2733b01bb93556ced2631` / `7219af2e7ea86182e8dc0b7c4ab8ba316c0d8455` / `ae7b7d35c5e4f4708f1624e6b69ebfbfdac187ac` / `c53a45b9a8182fd4db08b2e86e5033a337236b76`。2026-11-28T17:11:23.973Z に同じ権威・作業先・心拍・保護 SHA を再確認。
- 開始時 work との差分は最終報告と心拍を含め 13 パス（新規 11、変更 2）、Lean は新規 7 本と既存集約追記のみ。公開は `work/dots-main` のみ。50分目で公開、使用量の枠は不明。
