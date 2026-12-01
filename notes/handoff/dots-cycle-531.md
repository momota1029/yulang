# dots cycle 531: G17 の実際の未完了根拠を、候補前に同じ元位置で読む

## 今回の結論

C443 の G17 と spec §6.3（L157–213）のうち、**元位置・元の規則から取った有限の根拠表が供給される範囲**を Lean 化した。未完了出力以外に頭の根拠がないと分かったところと、調べるべき根拠がまだ表にないところを同じにしない。未完了の等式自体は普通の式のままなので、根の raw K2 があれば保留・再開より先に拒否する。一般の solver、全ての source 読み取り、全 G18 発行、モデル存在を主張しない。

- `fixed_G17_goal_with_original_receipts_and_guard531`：固定 `SourceSupply522` のもと、任意の元の要求と、その各入力 ordinal について与えた有限の元 provenance table を対象とする。真正な raw K2 と guard が同値。raw-safe 時には、元の typed authored／完了根拠への正確な物理経路があれば頭の読み取りを再開する。独立根拠がなく実未完 row が元経路にある場合だけ、新しい範囲の pending を出す。正確な報告以外は比較器が通さない。再開は選出や release ではない。
- `a_relevant_cycle_lies_on_an_actual_path_to_unfinished_work531` と位相三補題：実の閉じた歩行を持つ根、閉じた歩行に依存するが自身は輪の外の根、関連する輪を持たない鎖を区別。外と非循環の比較は同じ C434 出力の cell に依存路を付け換えた有限表の対照で、任意の新構文からその種の source を得た主張ではない。
- `original_G15_pending_child_keeps_its_written_position_without_a_write531`：任意の実 G15 子診断が元節位置で pending なら、そこで得られる子の Event はなく、書込み列は空。支持森にある同名の出力で代用しない。G16 の指定済み有限 write 追加の旧 raw base は変更しない。
- `G17_eligibility_does_not_replace_the_exact_G10_winner531`：元から調べる必要のある入力位置だけを指定したとき、入口の条件は実根拠と従来の G10 選出の連言。raw、signed の旧優先規則を変えず、実未完の required head を「照合して落ちた候補」としない。
- `finite_ground_check_iff_inductive_proof_using_all_required_sources531`：表にある全前提がそろう必要がある有限規則では、最小閉包を元位置数以下の周回で得る。一前提の場合にだけ既存の歩行判定に一致する。片方だけ真正な根拠があって、もう片方は自己循環する対照では再開しない。更新しないと空の根拠を証明できる有限 cut は、すべての代替規則に欠けた前提が少なくとも一つあり、cut 内に独立 root がないことを要求する。これは固定した一前提 scope の G17Goal を変えるものではない。

## 原典からの対照

- C434 の元の B6、親の speculative Eq と未完了の元子を読んだ実例で、旧 pending と新報告の双方が通る。未完 Eq は保存したまま、新しい別 authored 由来が入った場合は再開。未完 Eq が実際に raw K2 を作る例では、その由来や新独立根拠があっても拒否。別 occurrence と同じ節目、古い pending shape のまま出すこと、元 B6 がない例を誤受理しない。
- 既存 C438 の実済み producer とその許可を旧 readback から取り出す。入力の lower slot に authored Origin がない対照でも、元の occurrence・typed 出力・元の保持行をもつ既存のポートだけから再開できる。同じ target の別 occurrence、同じ nominal の別保持行、移した completed label は拒否。実の完了も保持もない側には新しい許可を発行しない。
- `original_C434_is_a_nonempty_complete_argument_scope531`：旧 C434 の実 episode から新しい元有限表の型を一式実体化した。全入力レポートで旧唯一の元位置を省略しない。

## 次の境界

G18 は、任意のより小さい実完了森で元の typed output を保持先と照合し、元の許可をもつ再開ポートへ渡すところ。元 where の正確な二段以上の形、違う発生位置、更新前の版、未完了、保持だけで許可がない場合を分ける。旧 C438 の一例から一般 release 規則は導かない。別の言語仕様や凍結済み定義を編集せず、まず既存の個別 supply と必要十分な次の証拠境界を置く。

全体 Lake、tools/verify-lean.sh、旧 Yulang2 実機は未実行。検証は固定 Lean の限定ビルド、個別監査と読み戻しに限る。


## 検証と公開

- 実開始 2026-11-30T06:30:42.237Z、封印を準備した時刻 2026-11-30T07:21:05.863Z。固定 integration/m1-final ae2aa3d64d3acc662ac07ba802a46395e0327e5c、開始時の作業枝 2d7d12dc03879f1a35c3a0533798981c5d2977b4。standing 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、封印時 I-106 inbox 2a9987042f07809d3b73e4388cfa4b2bd36c24b4。
- 心拍: 10: ea915f007a06e635cc854e021c5721d69a7528ea / 20: ff8cb2ed6dd122d3d8b51eddf9d48d9512c36eb6 / 30: 94b57b82abb03e3809a3c3e5a3ef1bc1322fc968 / 40: 02194bbba6d1e1bd16adf2306d54719f3d7482a4 / 50: 20661e1cc19786c5f4c4b4cb8aa8ceaf6bf9639f。
- 42 件の保護 blob（旧供給・固定目標／G11–G17、Audit、README、Lake 定義、指示ファイル、spec）の一致を照合した。封印直前 20661e1cc19786c5f4c4b4cb8aa8ceaf6bf9639f の差分は 38 パス。既存ファイルの変更は umbrella の import 追記と心拍のみ。新規 Lean 本体 24、新監査 10。各ファイルは公開後に元の内容を読み戻した。
- Lean 4.35.0：公開 tree とローカルの検証済みソースの Git blob を突き合わせた。lean --trust=0 -DwarningAsError=true の全対象監査・集約は終了 0。別作業木での独立再実行は 10/10 組が終了 0（それ以外は同一バイト列でのローカル検証と公開後の照合）。専用監査の lake build --wfail 終了 0（11 jobs）。新モジュールの公理照会 80 件は標準公理の範囲内。全体 Lake・tools/verify-lean.sh・旧 Yulang2 実機は未実行。
- 旧 C434/C438 actual pending/completed の監査を元 Git blob のまま再実行（5 ファイル、34 公理照会、すべて終了 0）: Cycle434I74PendingAssociatedSpec dbe2893676452b1410fd009f31a33dd7011d9aca / Cycle434I74PendingAssociatedAuthoredReopen 08ba7a8f0dabbef700a8494d16e434bfa335e703 / Cycle434I74PendingAssociatedParentEquality dbee357b4359706cd206d4fc76d5dc16e9165469 / Cycle434I74PendingAssociatedRawGraph 89cf178da495d4f04f6ae9b9b1fb5bcc6efbc00f / Cycle438I74CompletedLowerEndToEnd a45334fc6abc41bfd7b016d4781b67bdd16e1401。

### 中間公開

- finite-grounding-and-raw-priority: 696b509bbeab73d317e0edc45e5d3fdb176a6a2a
- original-typed-receipts-and-legacy-episode: 6453823af14e321c75b47e4cf00717eeed2e66c1
- fixed-G17-original-argument-meaning: 0a3ac207338f336f97dabee93a7e2aade2c02c89
- actual-C434-entry-and-raw-controls: 58732bd65bb04aca73eddbbe6037e81436ef8aa7
- actual-completed-C438-independent-control: 6e6ffed966cf6d500addf2f0e032465ed9a1f479
- original-where-and-external-topology-controls: 2c12a5165c8c09a299bf0deee3f7e563d1738c9d
- all-required-source-grounding: 8682b3d7d3515deb350488b5c771379a391a6aea
- whole-literal-scope-and-missing-ground-certificate: e5a8f462b0b3877ba3c8fa7d7e37225618473d6c
- same-physical-source-refresh-and-raw-veto: 7cc8f946be18779219fab0b587f9aa9cb7b72736
- required-heads-before-original-election: ca393c7b9abf377e3d03de39506e7860727054c4

### 追加したパス

- lean/Yulang/GeneralDeclarativeI65I74G17Support531.lean
- lean/Yulang/GeneralDeclarativeI65I74G17Topology531.lean
- lean/Yulang/GeneralDeclarativeI65I74G17RawGate531.lean
- lean/Audit/GeneralDeclarativeI65I74G17FiniteSupport531Axioms.lean
- notes/design/dots-cycle-531-g17-exact-unfinished-support.md
- lean/Yulang/GeneralDeclarativeI65I74G17Wire531.lean
- lean/Yulang/GeneralDeclarativeI65I74G17OriginalReceipts531.lean
- lean/Yulang/GeneralDeclarativeI65I74G17LiteralEpisode531.lean
- lean/Audit/GeneralDeclarativeI65I74G17OriginalReceipts531Axioms.lean
- lean/Yulang/GeneralDeclarativeI65I74G17SourcePath531.lean
- lean/Yulang/GeneralDeclarativeI65I74G17Goal531.lean
- lean/Audit/GeneralDeclarativeI65I74G17Goal531Axioms.lean
- lean/Yulang/GeneralDeclarativeI65I74G17OldEntry531.lean
- lean/Yulang/GeneralDeclarativeI65I74G17FixtureSource531.lean
- lean/Yulang/GeneralDeclarativeI65I74G17LiteralControls531.lean
- lean/Audit/GeneralDeclarativeI65I74G17LiteralControls531Axioms.lean
- lean/Yulang/GeneralDeclarativeI65I74G17CompletedPort531.lean
- lean/Yulang/GeneralDeclarativeI65I74G17CompletedFixture531.lean
- lean/Yulang/GeneralDeclarativeI65I74G17CompletedControls531.lean
- lean/Audit/GeneralDeclarativeI65I74G17Completed531Axioms.lean
- lean/Yulang/GeneralDeclarativeI65I74G17OriginalWhere531.lean
- lean/Yulang/GeneralDeclarativeI65I74G17TopologyControls531.lean
- lean/Audit/GeneralDeclarativeI65I74G17OriginalWhere531Axioms.lean
- lean/Yulang/GeneralDeclarativeI65I74G17Conjunctive531.lean
- lean/Yulang/GeneralDeclarativeI65I74G17ConjunctiveControls531.lean
- lean/Audit/GeneralDeclarativeI65I74G17Conjunctive531Axioms.lean
- notes/design/dots-cycle-531-g17-conjunctive-support-boundary.md
- lean/Yulang/GeneralDeclarativeI65I74G17LiteralScope531.lean
- lean/Yulang/GeneralDeclarativeI65I74G17FiniteCut531.lean
- lean/Yulang/GeneralDeclarativeI65I74G17FullLiteralControl531.lean
- lean/Audit/GeneralDeclarativeI65I74G17LiteralScope531Axioms.lean
- lean/Yulang/GeneralDeclarativeI65I74G17StableRefresh531.lean
- lean/Yulang/GeneralDeclarativeI65I74G17RefreshControls531.lean
- lean/Audit/GeneralDeclarativeI65I74G17Refresh531Axioms.lean
- lean/Yulang/GeneralDeclarativeI65I74G17BeforeElection531.lean
- lean/Audit/GeneralDeclarativeI65I74G17BeforeElection531Axioms.lean
