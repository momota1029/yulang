import HeldRoot666

namespace Dots.I137.C666.RecoveryOwner

inductive NodeCase where
  | normal | missing | invalid | error | nestingLimit
  deriving DecidableEq, Repr

structure Branch where
  /-- Outer option means a diagnostic is emitted at this step; the inner
  option is its direct-root ordinal, not a new global record number. -/
  emitted : Option (Option Nat)
  /-- Here the outer option means the traversal enters a child frame. -/
  descends : Option (Option Nat)
  suppressDirectRawErrors : Bool
  deriving DecidableEq, Repr

def childRank (frameIsRoot : Bool) (inherited : Option Nat) (rank : Nat) : Option Nat :=
  if frameIsRoot then some rank else inherited

def sourceBranch (frameIsRoot : Bool) (inherited : Option Nat) (rank : Nat) :
    NodeCase → Branch
  | .normal => ⟨none, some (childRank frameIsRoot inherited rank),false⟩
  | .missing => ⟨some inherited, none,false⟩
  | .invalid => ⟨some inherited, some (childRank frameIsRoot inherited rank),false⟩
  | .error => ⟨some inherited, some (childRank frameIsRoot inherited rank),true⟩
  | .nestingLimit => ⟨some (childRank frameIsRoot inherited rank),none,false⟩

theorem descendants_inherit_rank (inherited : Option Nat) (rank : Nat) (kind : NodeCase)
    (continues : (sourceBranch false inherited rank kind).descends.isSome = true) :
    (sourceBranch false inherited rank kind).descends = some inherited := by
  cases kind <;> simp [sourceBranch,childRank] at *

theorem missing_stays_in_parent (root : Bool) (inherited : Option Nat) (rank : Nat) :
    sourceBranch root inherited rank .missing = ⟨some inherited,none,false⟩ := rfl

theorem invalid_and_error_report_parent_then_enter_child (root : Bool)
    (inherited : Option Nat) (rank : Nat) :
    (sourceBranch root inherited rank .invalid).emitted =
      (sourceBranch root inherited rank .error).emitted ∧
    (sourceBranch root inherited rank .invalid).emitted = some inherited ∧
    (sourceBranch root inherited rank .invalid).descends = some (childRank root inherited rank) ∧
    (sourceBranch root inherited rank .error).descends = some (childRank root inherited rank) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem only_descending_error_suppresses_direct_tokens (root : Bool)
    (inherited : Option Nat) (rank : Nat) (kind : NodeCase) :
    (sourceBranch root inherited rank kind).suppressDirectRawErrors = true ↔ kind = .error := by
  cases kind <;> simp [sourceBranch]

theorem nesting_limit_reports_child_without_descent (root : Bool)
    (inherited : Option Nat) (rank : Nat) :
    sourceBranch root inherited rank .nestingLimit =
      ⟨some (childRank root inherited rank),none,false⟩ := rfl

/-- A direct-root missing event is not labeled by its would-be child rank.
A direct nesting-limit report is labeled by that rank. Neither assertion
requires the diagnostic record ordinal to equal the direct-root ordinal. -/
theorem direct_root_branches_have_different_emitted_owners (rank : Nat) :
    (sourceBranch true none rank .missing).emitted = some none ∧
    (sourceBranch true none rank .nestingLimit).emitted = some (some rank) := by
  exact ⟨rfl,rfl⟩

theorem parent_report_without_root_label_uses_physical_touch
    (target extent : I137Observer662.Span) (selectedRank : Nat) :
    I137Observer662.Interferes target selectedRank ⟨none,extent⟩ ↔
      I137Observer662.PhysicalTouch target extent := by
  simp [I137Observer662.Interferes]

theorem same_label_nesting_report_blocks_even_without_touch
    (target extent : I137Observer662.Span) (selectedRank : Nat) :
    I137Observer662.Interferes target selectedRank ⟨some selectedRank,extent⟩ :=
  Or.inl rfl

#print axioms descendants_inherit_rank
#print axioms missing_stays_in_parent
#print axioms invalid_and_error_report_parent_then_enter_child
#print axioms only_descending_error_suppresses_direct_tokens
#print axioms nesting_limit_reports_child_without_descent
#print axioms direct_root_branches_have_different_emitted_owners
#print axioms parent_report_without_root_label_uses_physical_touch
#print axioms same_label_nesting_report_blocks_even_without_touch

end Dots.I137.C666.RecoveryOwner
