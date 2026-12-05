# Yulang dot cycle C659 — original covariant-row endpoints

- Nominal slot: 2026-12-05 22:30 UTC (2026-12-06 07:30 JST).
- Started: 2026-12-05 22:33:53 UTC. Seal prepared: 2026-12-05 23:24:10 UTC. Elapsed: 50 min 17 s.
- Publication: `momota1029/yulang`, `work/dots-main` only, non-force expected parent and byte readback.
- Scope: I-134 guard progress. C650's independent audit is present on
  integration; C651 records activation. No full I-134 freeze, count or
  closure is claimed. No change to integration, specification, old
  legacy packets, frozen declarations, candidate selection or Rust.
- Reread integration `1258475ea30ce155b49846f96b4a588a854902c7`, standing note
  `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`, inbox
  `d29455b7cfb46f7da72760f718b66f3c3a536bd4`; the same revision and both instruction blobs were reread at seal, with no STOP.

## Result

The old local receipt labels the covariant edge `actual → head`
but stores the row **binder** bytes at that destination. The shared
solver graph already targets the implementation **head**. The new
physical checker uses the original head window for that endpoint
and a separate bidirectional equality for the row binder. In the
original example these are `e.yu:[564,565)` (actual), `h.yu:[0,28)`
(head), and `h.yu:[24,26)` (binder), all checked in Lean. The generic proof covers every
properly written head, not just these byte numbers.

- `RowProvenance659` checks both original windows for every edge,
  direction, kind and polarity, and exactly preserves the old ordered
  slot constraints and shared keyed graph, including all three
  common source edges with an empty loaded roster.
- `OriginalRowDecision659` adds this independent graph to the exact
  prior checked ordinary result, including when it reports no match
  or ambiguity. The ready dictionary and value wire are unchanged.
  Static, earlier upper-tier and delayed decisions do not gain a
  guessed graph. A raw graph can be independently readable even
  when static rejection forbids attaching it. At original guarded K2,
  earlier release and the graph coexist without a dictionary. A visible
  where-cycle failure has its own checked physical row receipt. The
  literal K2 child lexical leaf is kernel-checked with explicit cyclic
  and clean receiver shapes. Full original K2 composition is covered
  by runtime controls; the attempted monolithic kernel reduction timed out.
- Every checked row model agrees with the original graph. The incoming
  row is exactly any superset of the authored seed, with a pointwise
  least extension once fixed. A loaded independent head may contain
  an extra effect: covariance creates no reverse inclusion. This strict
  model is also proved directly on the original active source.
- Both ordinary interpreted anchors and the incoming row can be
  fixed. Joint model existence is equivalent to equivalence of the
  two value anchors **and** inclusion of the authored seed in the
  incoming row. On the original ready active example this second
  condition is precisely membership of `E` (not equality to `{E}`).
  Its real pure contrast admits every incoming row, including the empty
  row, when the value anchors agree.
  The two source interpretations remain explicit semantic inputs of
  the model theorem, not source-parser inputs.
- Legacy interchange first authenticates every old packet against the
  original bytes, then normalizes it; equality after normalization is
  not a substitute for checking the old packet. Both guarded round
  trips are exact. For fixed original files
  each admitted path has a unique terminal ordinal even without a
  candidate or final result. The two actual ambiguous child orders have
  isomorphic row model sets after an explicit bijection of the original
  physical keys, not equality of their absolute byte windows.

See [source design and replay](../design/i134-c659/README.md) and
[guard inventory](../design/i134-c659/guard-design.md), plus the
[pre-freeze crosswalk](../design/i134-c659/freeze-crosswalk.md).

## 主要定理と到達した範囲

- `checked_edge_has_original_windows659`: 任意の元ファイル群・呼出し出現・受理された報告列について、その報告に入る任意の辺の両端が、同じ読み込み済み head と実引数の元バイト窓である。行 kind・極性と辺の向きも、独立に読んだ関係に戻る。
- `checked_joint_exact659` / `joint_preserves_previous659`: 任意の原本・出現・提出結果について、共同報告の受理と元の結果・行の関係は同値。行報告を忘れると従来の最終判定に厳密に戻る。受理された通常の判定にだけ、別途読み直した出典つきの行を添える。
- `checked_joint_fixed_input_solvability659`: 任意の受理済み共同報告で辞書が確定しているとき、任意に指定した元の二つの値解釈と実引数行について、生成問題にその条件を満たす解があることと、値の同値性・元の効果下限の包含は同値。辞書の確定から、任意の値解釈の一致を推論しない。
- `original_E_and_anchor_exact659` / `pure_original_row_and_anchor_exact659`: 実際の効果あり・純粋の各原本に上の定理を適用。前者では実引数行が `E` を含むことが必要十分な行条件、後者では任意の実引数行を許す。元の実装は同じ。
- `checked_graph_has_independent_strict_head659`: 任意の受理済み行報告、他の head・binder と物理位置を共用しない読み込み済み候補、効果下限を含む実引数行、そこにない効果を取る。その候補の head と binder だけに効果を追加でき、逆包含が偽のモデルがある。実例は `original_strict_covariance_witness659`。
- `accepted_k2_cycle_has_physical_receipt659`: 任意の出典つきで受理された通常の K2 報告では、可視 where の循環を示す候補は報告内に正しい物理 receipt を持つ。where の循環がなければ、残る理由は従来の根または第1位置の循環。実ファイル全体の K2 経路は実行対照、子ファイルの小さな語彙的部分は Lean の核で確認。
- `graph_occurrence_unique659` / `export_legacy_exact659`: 任意の固定原本・同じパスで読める通常の呼出し位置は一意。旧形式との変換は任意の受理対象について元バイトを先に照合し、両方向で同じ報告に戻る。

I-134 の出典・方向・全行モデル・旧判定保存と原本対照を前進させた。
外側の命題は固定していないので、固定周・期限はまだ数えない。
意味論を選ぶ新しい質問ノートは作らず、未分類事項は crosswalk に分離。
公開対象は 49 ファイル（心拍と報告を含む）。

## Verification

- `bash notes/design/i134-c659/replay-focused.sh "$LEAN" "$VERIFIED_BASE_OBJECTS"`:
  exit 0 for the exact source commit
  `69b26060f435544a3e08dbf50b71e2b4d4c7779f`.
  Focused official Lean 4.35.0, `-j 1 --trust=0 -DwarningAsError=true`.
  Re-materialized the GitHub bytes and checked their Git blob IDs.
  Fresh focused module objects; twelve exact immutable fixture hashes; reused
  already verified base module objects for prior C652–C658 dependencies.
- 75 distinct declarations audited (standard axioms only); 27 new executable checks passed. New controls cover public/private/ambiguous/K2,
  separate windows and swapped/missing direction, unchanged legacy
  input, incorrect occurrence (including empty roster), and an original
  static failure with independently readable raw graph.
- 116 old focused regression controls passed (C640, C645, C654, C656,
  C657). Separately, 50 C648/C649 PASS lines (including case
  collections), and 107 I-133/C650 runtime/compatibility/matrix PASS
  lines (one line covers the 84 matrix cases). The C650 declaration
  audit succeeded. Its auxiliary large literal replay was initially
  killed while running alongside other checker jobs. A separate run then passed with exit 0 and the exact UTF-8 premise.
  A [supplemental inherited replay](dots-cycle-659-inherited-boundaries.txt)
  also passed with 101 PASS lines, including 840 bundle-order cases,
  C635/C642/C643/C646 controls, the C649 permutation proof and
  declaration/literal-certificate axiom audits. These are targeted
  replays, not a fresh build of all dependencies.
- [Focused replay and regression output](dots-cycle-659-focused-replay.txt).
  [Repository diff-only validation](dots-cycle-659-verify-lean-no-build.txt)
  `bash tools/verify-lean.sh "$EXACT_LEAN_DIFF_TREE" 247730ce0c13ef5e6d08dc02d127ac1c37144d9b --no-build`
  exited 0 for the six canonical library/audit/import/documentation
  payloads rematerialized over the C658 Lean merge base. No full Lake build,
  whole-pipeline/Yulang2 parity, Rust or independent second operator review.
- Original key sources remain unchanged. No initial or terminal
  approval was needed for this bounded authorized branch publication.
  Quota consumption/allowance was not exposed.

## Remaining

Before a full I-134 freeze, finish and name these remaining bounded
obligations (working names, not existing Lean declarations):

1. `OriginalOrdinaryAnchorMeaning134`: a nontrivial first-position
   interpretation recovered from the actual regular producer and head capture.
2. `OriginalOrdinaryRowGuardInventory134`: the exact outer static/K2 domain,
   with admitted C645 cases and the excluded no-member fallback kept distinct.
3. `OriginalK2PipelineLiteral134`: compose source ingress, earlier producer,
   the actual lexical cycle and guarded result in the kernel without reducing
   the entire original pipeline in one step. Do not broaden the old fixed ordinary
recognizer, infer an ordinary-value equation for the row slot, or confuse
source-role precedence with eventual row solvability.
