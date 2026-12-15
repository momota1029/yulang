# Yulang dots cycle 499: exact original-source correlation for G06

## 日本語の要点

- **任意の元の where 引数**：`original_g06_where_nat_wire_exact499`。実際に配置された子の引数と元の節のパターン列について、順序を保った `WhereArg` が成り立つことと、有限の数列が検査を通ることは同値。各引数の下端・中心・上端を再帰的に照合する。
- **通常と宣言型の両方の head**：`g06_original_deep_head_has_exact_mixed_nat_wire499`。元の root 引数と元の宣言の head 全体の `DeepHead` は有限の数列で検査できる。通常側は中心の直接照合または凍結した両端、宣言型側は元の二つの出典、宣言済みの比較、再帰的な束縛を別々に検査する。直接出典に親の発行者という仮定は加えない。
- **実際の相関に追加判定器は不要**：`original_g06_correlation_has_its_own_exact_finite_nat_reader499`。同じ出典で head と where を照合し、束縛の下端・中心・上端の名前も固定する。元フレームの許可、正の型付き衝突、完了根拠は固定命題どおり独立な前提として残す。
- **入口の健全性と完全性**：`concrete_g06_local_entry_has_exact_original_wire_iff499` と `concrete_g06_local_entry_retains_original_where_meaning_in_each_fit499`。独立な前提のもと、有限証拠を伴う受理は元の局所的意味と同値で、任意の同じ状態の適合モデルで元の節を保つ。旧 Flat481 を変えず、新側では本物の根 K2 が不正な物理表より先に判定される。
- **限界**：ここで閉じたのは固定命題の局所成分。固定 `G06Goal` の型はそのまま、ひとまとめの定理化は次の検証に残した。準備完了は選ばれた元引数の下端の話で、候補の選出や子の実際の発行までは言わない。

主なソース: [元の where の検査](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G06RecursiveNatClause499.lean)、[宣言型の出典と比較](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G06ModeWindow499.lean)、[相関の完全な有限検査](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G06ExactSourceNat499.lean)、[実入口](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G06ConcreteEntry499.lean)、[実例と誤った証拠の回帰検査](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle499I74G06ConcreteWhereExample.lean)。

## Authority and scope

Actual start: 2026-11-28 22:31:33 UTC. Re-read frozen `integration/m1-final` at `46cf6f91fd34dce95eb28aa4c81a4e8939bd24b9`, standing blob `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`, and I-101 blob `b9fd02137350cb0d144866f08b5c2a40557250f4`. C498 finished at `ce838706b61da1bacdc1dd5cb27286437628eddb` with its published report and completed heartbeat, so no crash recovery was needed. The work and reporting branch is `work/dots-main` only.

The fixed `G06Goal : Prop` declaration (blob `93e30f2a6bdfdc6966e52e47a616bab755e92e7a`) was not edited or axiomatized. This cycle supplies a concrete checker and its independently stated component theorems; it does not declare a theorem of type `G06Goal`. No deletes, no return to G04Entry/G05/G07, no repeated full reverse census, no modifications of the verifier, and no new Audit-to-Audit import.

## Ordinary sources and exact arbitrary where arguments (A)

- **Exactness / soundness:** `g06_recursive_ordinary_read_exactly_finite_wire499` handles the old `Read` syntax, not new semantic rules. Each node matches an original stored equation ordinal and kind; variable leaves use bound paths. Primitive/record/variant/join preserve the current mode; nominal argument reads use actual mode. No row is inferred from later issuance or authorization.
- **Exactness:** `original_recursive_clause_has_exact_g06_where_read499`, with `original_g06_where_nat_wire_exact499`, covers any original ordered where argument list on its actual child request and clause. It checks the real lexical bounds and the three actual lower/center/upper positions. The parser requires a fully consumed list and gives no extra where authority.
- **Soundness / completeness:** `g06_arbitrary_ordinary_head_iff_finite_center_wire499` and its list theorem cover every existing ordinary head route: direct or frozen endpoints; full written equation or recursive ordinary read. Frozen source bounds apply only to the original mode-sensitive reads. `original_g06_ordinary_head_has_exact_nat_span499` supplies the finite Nat encoding. `original_g06_ordinary_dispatch_exact_at_the_supplied_frame499` was the interim exact ordinary lane; it deliberately did not assert completeness for declared native head derivations.
- **Regression:** role 8's actual second where clause at `[91,1]` now accepts a nested variant over a record using six physical read rows. A single modified nested upper record row at the same source position causes rejection; trailing bytes cause rejection. A supplied same-state fitting model validates its actual compound argument. This is not a singleton or a readiness claim about all its sibling arguments.

## Declared native sources and no correlation oracle (B)

- **Authorship:** `indexed_g06_native_pair_replays_only_the_two_actual_source_endpoints499` retains the exact lower and upper origins, chosen from the actual state's list. For an authored route the full stored issuer must match the original route triple. A direct route preserves its stored issuer and does not claim parent ownership. A negative regression uses physically and syntactically identical rows with wrong full issuer or prefix, or swapped positions.
- **Exactness:** `original_g06_declared_comparison_iff_sparse_compiler_membership499` preserves source licensing and both old endpoint admissions. The reverse proof preserves all leaves of the original `Compare`, including the two within-interval and two cross-interval invariant obligations. `every_original_g06_mode_window_has_exact_indexed_replay499` uses only admitted original lower/upper observations, with no center invention.
- **Soundness / completeness:** `native_deep_read_is_exactly_finite_g06_fuel499` recognizes exactly the existing arbitrary native `DeepRead`; `exact_native_deep_read_has_sufficient_replay_fuel499` even retains the very same ordered Binding list. The mixed row/interval regression uses distinct actual endpoints and a fitting model, and rejects a missing reverse value atom, a crossed mode table, and insufficient fuel.
- **Exactness:** `g06_original_mixed_head_receipts_are_exact499` covers arbitrary lists of old ordinary or native `DeepHead` cases in their original order. `original_g06_correlation_has_its_own_exact_finite_nat_reader499` discharges the C498 extra correlation-reader condition for any original source authority. The reader checks all three literal binder names and both typed subpackets. Frame authority, original completion support and typed positive-conflict input are **still independent, named premises** as in the target, not supplied by a successful read.

## Concrete entry and behavior (C)

`checkG06ConcreteEnvelope499` keeps Flat481 unchanged in the old lane and rejects both crossed witness/report tags. Its raw original K2 takes priority on the **new** lane before attachment or the source readers. `concrete_g06_local_entry_has_exact_original_wire_iff499` gives exact finite witness existence for the original local meaning of any new report under the target's independent premises. `concrete_g06_local_entry_retains_original_where_meaning_in_each_fit499` gives soundness in every fitting model of the same state. No extra correlation callback occurs at this concrete entry.

The real role-7 root and role-8 second clause example in the original two-role scenario uses the same concrete packet before and after completed owner 77. Before the alias release only its delayed result matches, after it only the ready result matches. A wrong original frame, trailing subtoken, and wrong actual bound row ordinal all fail. A real raw-root cycle overrides a deliberately impossible attachment even when both supplied source readers reject.

## Limits and next verification

The verified components match the local obligations of the frozen goal. The next step is independent review of the exact introductions and then, when authorized, a separately named `G06Goal` theorem assembled from the existing verified lemmas, without reducing the goal's quantification or deleting old entrances. The runtime's invocation/election and dictionary/child issuance were not inferred. Ready means a constructor is known at the original selected **argument's lower position**. It need not describe the nested binder's lower position or all siblings. Budget use unknown.

## Published verification

- Partial commits A `0a2746b0985da2cea36097d6d24aeccf8493fb20`, B `a0b1cf1250d145d7cbaa5ef722c7dc5c694ac4bb`, C `ddd76330d3ca335a1604da147684e312b021f197`. All new source files were downloaded from those specific commits, compared byte-for-byte, and recompiled separately against the exact prior target closure. Lean 4.35.0 strict `--trust=0 -DwarningAsError=true`: 20 production modules and 18 independent audit files; 91 distinct declarations, standard axioms only. Pinned focused Lake: 19 jobs, exit 0. No Audit imports another Audit.
- Log SHA-256: strict A `f4aa8dae954c1ab7c0076a582dd5c20685a03cefb0f80a7466891006b13b7b58`, strict A+B `b46f63f0574a190f5e0e5cf5f3677950e9ac38309d40369d457472f3df18651d`, strict A+B+C `ccfed18d6257206a1111f5af0e432bbfcbbc544cabcd5357727ac2718b353b28`, focused Lake of the published sources `8d353c9fc9e7a29e2b050f3b206c3f74c6f324e3e6aba5c64118872e9799f626`.
- Scope: 55 new source/audit/design files, one append-only umbrella import list (20 imports) and heartbeat. The canonical handoff adds one file, making 58 changed paths; nothing was deleted. No full workspace build, supervisor verifier, runtime execution, CI, or new Yulang2 external oracle run was done.
