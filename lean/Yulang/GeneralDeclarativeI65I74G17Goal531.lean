import Yulang.GeneralDeclarativeI65I74G17SourcePath531
import Yulang.GeneralDeclarativeI65I74G16Journal530

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)
open OriginalWhere529 (SameSourceWhere529 WhereReport529)
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceSupply522)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open OriginalHandoff530 (retainOriginalNamedWrites530)

/-- One source scope per actual argument, with original ordinals.
The scoped G17 reader does not transform the ordinary raw graph.
Unknown-vs-unfinished are recorded separately for every position,
rather than assigning a new priority between older candidate rules. -/
structure PhysicalArgumentScopes531 (R : SourcePrimitives) (s : FullState) (q : Request)
    (allow : PortAuthority531 s.base) (arc : PhysicalSite531 → PhysicalSite531 → Prop) where
  scope : (i : Fin q.demand.arguments.length) → OriginalSupportScope531 R s q allow arc
  exactOrdinal : ∀ i, (scope i).argument = i

inductive DemandReport531 where
  | rawRootK2
  | argumentReports (rows : List ScopedReport531)
  deriving DecidableEq, Repr

def summarizeOriginalDemand531 {R : SourcePrimitives} {s : FullState} {q : Request}
    {allow : PortAuthority531 s.base} {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : PhysicalArgumentScopes531 R s q allow arc) : DemandReport531 :=
  if checkRawDemandCycle496 s.base.core.current.ordinary q.demand then .rawRootK2 else
    .argumentReports (List.ofFn fun i => exactReport531 s.base q (a.scope i).w (a.scope i).root)

def checkOriginalDemand531 {R : SourcePrimitives} {s : FullState} {q : Request}
    {allow : PortAuthority531 s.base} {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : PhysicalArgumentScopes531 R s q allow arc) (whole : DemandReport531) : Bool :=
  decide (whole = summarizeOriginalDemand531 a)

theorem whole_read_checks_original_argument_order_and_does_not_reroute531
    {R : SourcePrimitives} {s : FullState} {q : Request}
    {allow : PortAuthority531 s.base} {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : PhysicalArgumentScopes531 R s q allow arc) (offered : DemandReport531) :
    checkOriginalDemand531 a offered = true ↔ offered = summarizeOriginalDemand531 a := by
  simp [checkOriginalDemand531]

theorem whole_demand_guard_dominates_all_argument_scopes531
    {R : SourcePrimitives} {s : FullState} {q : Request}
    {allow : PortAuthority531 s.base} {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : PhysicalArgumentScopes531 R s q allow arc) :
    summarizeOriginalDemand531 a = .rawRootK2 ↔ RootCycle s.base q := by
  have gate : checkRawDemandCycle496 s.base.core.current.ordinary q.demand = true ↔ RootCycle s.base q :=
    check_raw_demand_cycle_exact496 ..
  cases h : checkRawDemandCycle496 s.base.core.current.ordinary q.demand <;>
    simp_all [summarizeOriginalDemand531]

theorem raw_safe_demand_keeps_every_original_argument_at_its_ordinal531
    {R : SourcePrimitives} {s : FullState} {q : Request}
    {allow : PortAuthority531 s.base} {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : PhysicalArgumentScopes531 R s q allow arc) (safe : ¬ RootCycle s.base q) :
    ∃ reports : List ScopedReport531,
      summarizeOriginalDemand531 a = .argumentReports reports ∧
      reports.length = q.demand.arguments.length ∧
      ∀ i : Fin q.demand.arguments.length,
        reports[i.val]? = some (exactReport531 s.base q (a.scope i).w (a.scope i).root) ∧
        ∃ c, (a.scope i).w.cells[(a.scope i).root]? = some c ∧ c.site = inputSite531 q i := by
  have no : checkRawDemandCycle496 s.base.core.current.ordinary q.demand = false := by
    cases h : checkRawDemandCycle496 s.base.core.current.ordinary q.demand with
    | false => rfl
    | true => exact (safe ((check_raw_demand_cycle_exact496 ..).mp h)).elim
  let reports := List.ofFn fun i => exactReport531 s.base q (a.scope i).w (a.scope i).root
  refine ⟨reports,by simp [summarizeOriginalDemand531,no,reports],by simp [reports],?_⟩
  intro i
  refine ⟨by simp [reports],?_⟩
  simpa only [a.exactOrdinal i] using (a.scope i).address

/-- Fixed local G17 statement: each finite original support catalogue
gives exact raw priority and exact original scoped independent/pending
statuses, including the physical unfinished receipt. This is not a
total source-catalogue compiler or a proof of release authority. -/
def G17Goal : Prop :=
  SourceSupply522 →
  ∀ (R : SourcePrimitives) (p : FullProblem) (allow : PortAuthority531 p.state.base)
    (arc : PhysicalSite531 → PhysicalSite531 → Prop)
    (a : PhysicalArgumentScopes531 R p.state p.root allow arc),
  (summarizeOriginalDemand531 a = .rawRootK2 ↔ RootCycle p.state.base p.root) ∧
  (∀ offer, checkOriginalDemand531 a offer = true ↔ offer = summarizeOriginalDemand531 a) ∧
  ∀ i : Fin p.root.demand.arguments.length,
    let scope := a.scope i
    (rawPending531 p.state.base p.root scope.w.table scope.root = .reopenHead ↔
      ¬ RootCycle p.state.base p.root ∧ ScopedIndependentReceipt531 scope) ∧
    (rawPending531 p.state.base p.root scope.w.table scope.root = .genuinePending ↔
      ¬ RootCycle p.state.base p.root ∧ ¬ ScopedIndependentReceipt531 scope ∧
        HasUnfinished531 scope.w.table scope.root) ∧
    (rawPending531 p.state.base p.root scope.w.table scope.root = .genuinePending →
      ∃ (j : Nat) (c : Cell531), scope.w.cells[j]? = some c ∧
        (scope.root = j ∨ SourceWalk531 (OriginalArcAt531 scope.w arc) scope.root j) ∧
        Nonempty (UnfinishedHeadReceipt531 R p.state c.site))

theorem fixed_G17_goal_with_original_receipts_and_guard531 : G17Goal := by
  intro _ R p allowed arc a
  refine ⟨whole_demand_guard_dominates_all_argument_scopes531 a,
    whole_read_checks_original_argument_order_and_does_not_reroute531 a,?_⟩
  intro i
  let ascope := a.scope i
  refine ⟨old_finished_or_authored_original_read_reopens_in_the_same_raw_state531 ascope,?_,?_⟩
  · rw [raw_safe_genuine_pending_is_not_a_missing_head_observation531,
      independent_mark_reflects_real_receipt_along_an_original_path531]
  · intro pending
    obtain ⟨j,c,hit,path,source⟩ :=
      exact_pending_explanation_contains_a_genuine_unfinished_source_and_its_own_path531 ascope pending
    exact ⟨j,c,hit,(finite_original_paths_read_real_edges_at_every_stage531 ..).mp path,source⟩

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
