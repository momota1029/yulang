# cycle 560: 固定 G04Entry を証明し、実行時の出所照合を切り分けた

I-109 の G04Entry（固定 C559 から 2 / 3）。[C485 の本文](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G04Entry485.lean) は一字も変更していない（blob `4d64aef638d0c54b039f27f90a5bc193a667fe3a`）。

## 固定命題

`Producer479.fixed_g04_entry_holds_propositionally560 : G04Entry` を証明。任意の元 `FullProblem` と同じ current の `CheckedTable` ごとに、一つの Bool 値関数が固定された五条項を満たす。旧×旧は全入力で `check_full_flat` と一致、混在二組は false。signed 受理は、同じ元の問題・位置表・関係・外から与えた prior の独立 `TypedInput` と忠実な wire、全要求根の元の安全・guard、同じ report に同値。有資格の任意の事象と独立な根リストから、C480 の wire を元の根リストと組にして受理へ渡す。受理の意味は元の終端の正負、元の実辺と安全な接頭部、一つの同じ再構成式による全元 `FitsFull` での `Walk`。signed の**存在証人**は古典的可否であり、プログラムとしてこの述語を決定した結果ではない。既存の先行定理から物理経路と意味を移す部分も別名で検証した。

## 実行できる部分と一つの残条件

- `canonical_signed_root_bit_exact560`：任意の状態・位置・関係・元の点で、実到達 cone とその有限型商をデータから再構成し、元の guard と正負を反映。範囲不足は none。これを `List (Fin n)` の全実根に順序・長さつきで走らせた `request_signed_root_indices_exact560` は固定の全根条件と同値。追加の checkpoint は要求しない。元相内の型商の話で、I-108 の新端点 graph や modelwise/common の選択は行わない。
- `exact_signed_input_passes_the_full_data_prefilter560`：元の意味を満たす任意の signed 入力は、有限の事前検査を通る。source では prior の三欄、保存された列、最初の raw と author ordinal、同じ report。release では実 raw 行、完成 association、元 origin と元経路、同じ report。失敗なら固定された独立事象なし、成功だけでは元 `Read` や実 native grant の導出とはしない。
- `staged_entry_matches_the_frozen_witness_on_all_inputs560` は、通過データだけで `SignedOriginMeaning560` を反映する具体的な継続関数（契約 `SignedContinuationExactOnSurvivors560`）を与えれば、実行する三方向振り分けが固定証人と**全入力で**一致することを証明。忠実な有限 wire も同条件で受理される。一般の継続関数を作ったとは数えない。
- `phase_blind_output_cannot_replay_every_actual_release560`：任意の成功した実 release 読みで、同じ元の問題・current・board・wire のまま grant だけ空にした phase は none。実 phase を無視した一つの出力では、その二つを両方再生できない。source/release のモード選択、prior、有限 association を結果から後付けしない。比較に使うのは同じ型の構成可能な phase で、実機の可到達性や許可の変更は主張しない。これは phase を参照する読取りに対する情報境界で、**`G04Entry` の `∃ event` の反例ではない**。

## 対照と検証

- 公式 Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)。対象二 import の閉包 4,556 件を固定リポジトリの Git blob と照合。既存の同一バイトと整合する 3,881 olean を再利用し、残り 675 件だけを直接 `lean -j 1 --trust=0 -DwarningAsError=true` で検査（個別上限 180 秒、675 / 675、exit 0）。閉包 manifest SHA-256 `5702001520e229e48fbe1caa8472d6f1942eb40e657a5cfe5d03f1f8d8dde74d`。
- 新規本体4件と専用 Audit 1件を上と同じ strict 引数で検証、すべて exit 0。`816c5831975baf43ab1294d858814eec8dd4cbe3` の公開バイトから5件を別パスに再取得し再コンパイル／監査し、すべて exit 0。同じ公理出力。Audit の参照先は production のみ。標準集合 `propext, Classical.choice, Quot.sound` 以外なし。
- 実行 guard 21、対照宣言5。元の第一根が安全でも未選択の第二根が戻ると診断は通らず、根を省略・重複・並べ替えても通らない。source の誤った raw ordinal、欠落 stamp、別 manifest、同 ID 別宣言 ordinal の report を拒む。release は association だけで origin の代用をせず、固定 literal 対照では全根と静的事前検査も同じまま、grant を持つ phase で実 report、空の grant では none。これは実機コンパイラを動かした試験ではない。
- `work/dots-main` のみに非 force。設計・専用 Audit と追加4本、既存集約に import 4 行と公理照会 5 行を追記、既存 Lean 本文・仕様・計画・固定目標は不変更。集約追記は `7c6f32a0647987829a12db1915002a0ff3eb26c1`。全体 Lake、全体 gate、Rust、Yulang2 は未実行。使用量の枠は不明。
- 実開始 `2026-12-01T12:29:29.017Z`、権威 `0c5b2ed8d0c65dd211f3e07731d829c4e1cfb714`、前の完了 `ba793d608846fe5b71a5216ca41a2dc951999fb1`、指示・inbox は `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4` と `36b2494192f2ea370f261d712f02599f9d6f04dd`。読み直し時点で I-109、全面 STOP なし。心拍は開始と 10 分刻み、成果は 20・30 分に固定し照合した。
- 心拍コミット（開始／+10／+20／+30／+40／+50）：`59950ccedca4df1bb83056cdf6c4fe0809ac9648`、`7c86db478a5d949badeb3a36ee139acc943d55e2`、`5a38fb4a7189b04b1cc2291694bc5465718a21c5`、`816c5831975baf43ab1294d858814eec8dd4cbe3`、`fb8f5af2d0cc712bd56e22e7073798b7bcf3f7bd`、`529eda8e6086108f776dbe67342145001ea87fe9`。報告は開始から約 50 分。

## 次

固定 `G04Entry` は**存在命題として**閉じた。コンパイラに使う signed 全体の独立な出所復元は `SignedContinuationExactOnSurvivors560` のまま残る。実際の grant が必要なら元相の独立入力から読ませ、結果から仮定しない。I-109 の最新 inbox を次周の最初に読み直し、同じ進行指定なら元 SourceLedger 生産の段で、先に独立な元 source から ledger を得る命題だけ固定する。今周は SourceLedger、G07/G08、G03b 以降に着手せず、質問ノートなし。

## 専用監査の再取得出力

```text
'Yulang.GeneralDeclarativeI65.I72.Producer479.signed_entry_is_exact_roots_and_independent_origin560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.staged_signed_entry_reflects_the_original_on_an_exact_continuation560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.staged_entry_matches_the_frozen_witness_on_all_inputs560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.qualified_event_has_an_accepted_wire_at_the_staged_entry560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.fixed_g04_entry_holds_propositionally560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.signed_entry_existence_witness_exact560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.exact_signed_wire_retains_its_terminal_trail_and_all_original_models560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.an_exact_input_issues_a_finite_accepted_wire_with_the_same_roots560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.canonical_signed_root_bit_exact560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.canonical_signed_root_safe_exact560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.all_canonical_signed_roots_exact560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.request_signed_root_indices_exact560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.checked_release_root_retains_literal_origin560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.cleared_grants_refuse_the_same_native_write560' depends on axioms: [propext,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.clearing_only_grants_blocks_the_same_release_reader560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.phase_blind_output_cannot_replay_every_actual_release560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.compare_author_tables_exact560' depends on axioms: [propext, Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.compare_signed_reports_exact560' depends on axioms: [propext]
'Yulang.GeneralDeclarativeI65.I72.Producer479.faithful_signed_inputs_pass_their_physical_authority_prefilter560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.exact_signed_input_passes_the_full_data_prefilter560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.a_rejected_signed_prefilter_has_no_original_accepted_event560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.a_release_cannot_pass_with_no_completed_association560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.G04EntryAudit560.supplied_grant_replays_the_actual_route560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.G04EntryAudit560.there_is_no_phase_blind_release_for_this_literal_route560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.G04EntryAudit560.actual_first_root_passes560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.G04EntryAudit560.actual_second_root_is_returning560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Yulang.GeneralDeclarativeI65.I72.Producer479.G04EntryAudit560.actual_second_request_root_blocks_the_signed_diagnostic560' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
