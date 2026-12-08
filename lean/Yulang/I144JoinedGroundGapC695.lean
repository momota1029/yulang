import Yulang.I144DeferralConservationC695
import Yulang.I144GroundCoverageCriterionC695
import Yulang.I144KernelGroundBoundaryC695

/-! The deadline assessment is about the frozen observers, not a refutation
of independent F or a global impossibility of a better solver. -/
namespace Yulang.I144.C695.KernelBoundary
open C690.Fragment (Program F)
open C690.Interface (Admissible Typed)
open NestedFinite (input program)

def FullExactFor (view : {s n : Nat} → (i : Program s n) → View i) : Prop :=
  ∀ {s n : Nat} (i : Program s n), Admissible i → F i → ∀ v out,
    Typed i v out ↔ ∃ a ∈ (view i).plans, a.Up v out

def FullPrincipalFor (view : {s n : Nat} → (i : Program s n) → View i) : Prop :=
  ∀ {s n : Nat} (i : Program s n), Admissible i → F i →
    (∃ v out, Typed i v out) →
      ∃ a ∈ (view i).plans, ∀ v out, Typed i v out ↔ a.Up v out

theorem actual_counterexample {view : {s n : Nat} → (i : Program s n) → View i}
    (same : view program = run program) :
    ¬ FullExactFor view ∧ ¬ FullPrincipalFor view := by
  have no : (view program).plans = [] := same ▸ actual_pending_no_output.2.1
  obtain ⟨out,typed⟩ := NestedFinite.input_typed
  have ad : Admissible program := admissible_input
  refine ⟨fun all => ?_,fun all => ?_⟩
  · obtain ⟨p,listed,_⟩ := (all program ad NestedFinite.inside () out).mp typed
    rw [no] at listed
    exact List.not_mem_nil listed
  · obtain ⟨p,listed,_⟩ := all program ad NestedFinite.inside ⟨(),out,typed⟩
    rw [no] at listed
    exact List.not_mem_nil listed

theorem ground_entry_not_full : ¬ FullExactFor run ∧ ¬ FullPrincipalFor run :=
  actual_counterexample rfl

theorem joined_entry_not_full :
    ¬ FullExactFor FamilyHandoff.Joined ∧ ¬ FullPrincipalFor FamilyHandoff.Joined :=
  actual_counterexample rfl

theorem shadow_pending_receipt :
    ∃ packed, Shadow.explain (n := 1) input = .clarified packed ∧ packed.before = exactOriginal :=
  Shadow.clarify_supported input exactOriginal actual_run NestedFinite.inside
    Shadow.Controls.nested_structurally_supported

theorem first_ground_obligation_fails :
    ¬ CoverageCriterion.PendingEmpty (run program) := by
  intro empty
  obtain ⟨out,typed⟩ := NestedFinite.input_typed
  exact empty exactOriginal actual_pending_no_output.1 () out typed

theorem deadline_assessment :
    (¬ FullExactFor FamilyHandoff.Joined) ∧ (¬ FullPrincipalFor FamilyHandoff.Joined) ∧
      FamilyHandoff.FixedJoinedRejection :=
  ⟨joined_entry_not_full.1,joined_entry_not_full.2,FamilyHandoff.joined_safe⟩

end Yulang.I144.C695.KernelBoundary
