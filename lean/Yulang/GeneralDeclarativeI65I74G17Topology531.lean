import Yulang.GeneralDeclarativeI65I74G17Support531

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open OpenTail414.FiniteClosure496 (Walk close close_exact)

def cyclesAt531 (g : SupportTable531) (r : Nat) : Bool :=
  close g.sites g.edge r r

theorem actual_dependency_cycle_uses_a_nonempty_walk531 (g : SupportTable531) (r : Nat) :
    cyclesAt531 g r = true ↔ Walk g.edge r r :=
  close_exact g.bounded r r

def reachesRelevantCycle531 (g : SupportTable531) (r : Nat) : Bool :=
  markFrom531 g (fun v => cyclesAt531 g v && unfinished531 g v) r

def RelevantCycle531 (g : SupportTable531) (r : Nat) : Prop :=
  ∃ v ∈ g.sites, Path531 g r v ∧ Walk g.edge v v ∧ HasUnfinished531 g v

theorem a_relevant_cycle_lies_on_an_actual_path_to_unfinished_work531
    (g : SupportTable531) (r : Nat) :
    reachesRelevantCycle531 g r = true ↔ RelevantCycle531 g r := by
  simp only [reachesRelevantCycle531,RelevantCycle531,a_mark_has_its_own_exact_reachable_site531,
    Bool.and_eq_true,actual_dependency_cycle_uses_a_nonempty_walk531,unfinished_mark_needs_a_real_dependency_path531]

inductive PendingShape531 where
  | insideCycle | downstreamOfCycle | acyclic
  deriving DecidableEq, Repr

def pendingShape531 (g : SupportTable531) (r : Nat) : PendingShape531 :=
  if cyclesAt531 g r then .insideCycle else
    if reachesRelevantCycle531 g r then .downstreamOfCycle else .acyclic

theorem inside_cycle_is_not_merely_reflexive_reachability531 (g : SupportTable531) (r : Nat) :
    pendingShape531 g r = .insideCycle ↔ Walk g.edge r r := by
  rw [←actual_dependency_cycle_uses_a_nonempty_walk531]
  cases h : cyclesAt531 g r <;> cases k : reachesRelevantCycle531 g r <;> simp [pendingShape531,h,k]

theorem external_downstream_case_separates_the_root_from_the_cycle531 (g : SupportTable531) (r : Nat) :
    pendingShape531 g r = .downstreamOfCycle ↔ ¬ Walk g.edge r r ∧ RelevantCycle531 g r := by
  rw [←actual_dependency_cycle_uses_a_nonempty_walk531,←a_relevant_cycle_lies_on_an_actual_path_to_unfinished_work531]
  cases h : cyclesAt531 g r <;> cases k : reachesRelevantCycle531 g r <;> simp [pendingShape531,h,k]

theorem acyclic_case_has_no_cycle_on_an_unfinished_dependency_path531 (g : SupportTable531) (r : Nat) :
    pendingShape531 g r = .acyclic ↔ ¬ Walk g.edge r r ∧ ¬ RelevantCycle531 g r := by
  rw [←actual_dependency_cycle_uses_a_nonempty_walk531,←a_relevant_cycle_lies_on_an_actual_path_to_unfinished_work531]
  cases h : cyclesAt531 g r <;> cases k : reachesRelevantCycle531 g r <;> simp [pendingShape531,h,k]

def inspectPending531 (raw : Bool) (g : SupportTable531) (r : Nat) : Option PendingShape531 :=
  match scopedStatus531 raw g r with
  | .genuinePending => some (pendingShape531 g r)
  | _ => none

theorem pending_shape_is_written_only_for_actual_unfinished_only_support531
    (raw : Bool) (g : SupportTable531) (r : Nat) (shape : PendingShape531) :
    inspectPending531 raw g r = some shape ↔
      raw = false ∧ ¬ Independent531 g r ∧ HasUnfinished531 g r ∧ pendingShape531 g r = shape := by
  have exactStatus := genuine_pending_iff_safe_supported_only_by_unfinished531 raw g r
  unfold inspectPending531
  cases h : scopedStatus531 raw g r <;> simp_all

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
