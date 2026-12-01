import Yulang.GeneralDeclarativeI65I74ProjectedFiniteClosure496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531

open OpenTail414.FiniteClosure496 (Graph Walk Contained close close_sound close_complete)

structure SupportTable531 where
  sites : List Nat
  edge : Graph
  authored : Nat → Bool
  completed : Nat → Bool
  unfinished : Nat → Bool
  bounded : Contained edge sites

def reaches531 (g : SupportTable531) (root to : Nat) : Bool :=
  decide (root = to) || close g.sites g.edge root to

def Path531 (g : SupportTable531) (root to : Nat) : Prop :=
  root = to ∨ Walk g.edge root to

theorem finite_original_dependency_path_is_exact531 (g : SupportTable531) (root to : Nat) :
    reaches531 g root to = true ↔ Path531 g root to := by
  rw [reaches531,Bool.or_eq_true,decide_eq_true_eq]
  exact or_congr Iff.rfl ⟨close_sound g.sites,close_complete g.bounded⟩

def markFrom531 (g : SupportTable531) (mask : Nat → Bool) (root : Nat) : Bool :=
  g.sites.any fun v => reaches531 g root v && mask v

theorem a_mark_has_its_own_exact_reachable_site531 (g : SupportTable531)
    (mask : Nat → Bool) (root : Nat) :
    markFrom531 g mask root = true ↔ ∃ v ∈ g.sites, Path531 g root v ∧ mask v = true := by
  simp only [markFrom531,List.any_eq_true,Bool.and_eq_true,finite_original_dependency_path_is_exact531]

def independent531 (g : SupportTable531) (root : Nat) : Bool :=
  markFrom531 g g.authored root || markFrom531 g g.completed root

def Independent531 (g : SupportTable531) (root : Nat) : Prop :=
  (∃ v ∈ g.sites, Path531 g root v ∧ g.authored v = true) ∨
  (∃ v ∈ g.sites, Path531 g root v ∧ g.completed v = true)

theorem independent_is_authored_or_completed_at_one_original_site531
    (g : SupportTable531) (r : Nat) :
    independent531 g r = true ↔ Independent531 g r := by
  simp only [Independent531,independent531,Bool.or_eq_true,a_mark_has_its_own_exact_reachable_site531]

def unfinished531 (g : SupportTable531) (root : Nat) : Bool :=
  markFrom531 g g.unfinished root

def HasUnfinished531 (g : SupportTable531) (root : Nat) : Prop :=
  ∃ v ∈ g.sites, Path531 g root v ∧ g.unfinished v = true

theorem unfinished_mark_needs_a_real_dependency_path531 (g : SupportTable531) (r : Nat) :
    unfinished531 g r = true ↔ HasUnfinished531 g r :=
  a_mark_has_its_own_exact_reachable_site531 g g.unfinished r

inductive ScopeVerdict531 where
  | rejectK2 | reopenHead | genuinePending | outside
  deriving DecidableEq, Repr

def scopedStatus531 (rawRoot : Bool) (g : SupportTable531) (r : Nat) : ScopeVerdict531 :=
  if rawRoot then .rejectK2 else if independent531 g r then .reopenHead else
    if unfinished531 g r then .genuinePending else .outside

theorem genuine_pending_iff_safe_supported_only_by_unfinished531
    (raw : Bool) (g : SupportTable531) (r : Nat) :
    scopedStatus531 raw g r = .genuinePending ↔
      raw = false ∧ ¬ Independent531 g r ∧ HasUnfinished531 g r := by
  rw [← independent_is_authored_or_completed_at_one_original_site531,
    ← unfinished_mark_needs_a_real_dependency_path531]
  cases raw <;> cases h : independent531 g r <;> cases h' : unfinished531 g r <;>
    simp [scopedStatus531,h,h']

theorem independent_evidence_reopens_but_does_not_select531
    (raw : Bool) (g : SupportTable531) (r : Nat) :
    scopedStatus531 raw g r = .reopenHead ↔ raw = false ∧ Independent531 g r := by
  rw [← independent_is_authored_or_completed_at_one_original_site531]
  cases raw <;> cases h : independent531 g r <;> cases h' : unfinished531 g r <;>
    simp [scopedStatus531,h,h']

theorem safety_is_checked_before_the_scoped_dependency_table531
    (raw : Bool) (g : SupportTable531) (r : Nat) :
    scopedStatus531 raw g r = .rejectK2 ↔ raw = true := by
  cases raw <;> cases h : independent531 g r <;> cases h' : unfinished531 g r <;>
    simp [scopedStatus531,h,h']

theorem a_missing_path_is_not_reported_as_an_actual_pending_chain531
    (raw : Bool) (g : SupportTable531) (r : Nat) :
    scopedStatus531 raw g r = .outside ↔
    raw = false ∧ ¬ Independent531 g r ∧ ¬ HasUnfinished531 g r := by
  rw [← independent_is_authored_or_completed_at_one_original_site531,
    ← unfinished_mark_needs_a_real_dependency_path531]
  cases raw <;> cases h : independent531 g r <;> cases h' : unfinished531 g r <;>
    simp [scopedStatus531,h,h']

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
