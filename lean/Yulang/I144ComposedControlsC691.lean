import Yulang.I144ComposedEntryC691

/-! Positive and negative controls exercise the actual candidate output.
A missing field has no model; it is not silently typed as bottom. -/
namespace Yulang.I144.C691.ComposedControls
open C690.Fragment (Program F)
open C690.Interface (Typed)
open C691.Composed (Packet Code compile)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C689
open C690.ValuationObstruction (applied positive negative)
open CommonPayloadProjection (fieldType)
open Yulang.I143.C679.LetEta (comp_refl)

def ast (tag : Nat) : Resolved 1 := .field tag (.record 7 applied .emptyRecord)
def req (tag : Nat) : SymbolicEntry.Input 1 := ⟨C690.Controls.send.table,ast tag⟩
def prog (tag : Nat) : Program 1 1 := .family (req tag)

def branchAST (bad : Bool) : Resolved 1 :=
  .branch (.branch (.lit .bool) (.lit .bool) (.lit (if bad then .int else .bool)))
    (.record 7 applied .emptyRecord) (.record 8 (.lit .unit) .emptyRecord)
def branchInput (bad : Bool) : SymbolicEntry.Input 1 := ⟨C690.Controls.send.table,branchAST bad⟩
def branchProg (bad : Bool) : Program 1 1 := .family (branchInput bad)

def fieldPlan (tag : Nat) : Packet (req tag).table (req tag).ast :=
  (compile (req tag).table (req tag).ast).get (by cases tag <;> rfl)
def branchPlan (bad : Bool) : Packet (branchInput bad).table (branchInput bad).ast :=
  (compile (branchInput bad).table (branchInput bad).ast).get (by cases bad <;> rfl)

theorem field_candidate (tag : Nat) :
    Composed.candidate (prog tag) = .plan (req tag) (fieldPlan tag) := by
  apply Composed.actual_plan (waiting := ⟨.family (req tag)⟩)
  · exact rfl
  · exact rfl
  · cases tag <;> rfl

theorem branch_candidate (bad : Bool) :
    Composed.candidate (branchProg bad) = .plan (branchInput bad) (branchPlan bad) := by
  cases bad <;> rfl

theorem field_actual_principal (tag : Nat) :
    ∃ a ∈ (Composed.candidate (prog tag)).results, ∀ v out, Typed (prog tag) v out ↔ a.Up v out := by
  rw [field_candidate]
  exact ⟨_,List.mem_singleton_self _,Composed.exact_scheme _ _⟩

theorem branch_actual_principal (bad : Bool) :
    ∃ a ∈ (Composed.candidate (branchProg bad)).results, ∀ v out,
      Typed (branchProg bad) v out ↔ a.Up v out := by
  rw [branch_candidate]
  exact ⟨_,List.mem_singleton_self _,Composed.exact_scheme _ _⟩

theorem field_missing (v : Fin 1 → Common.Ty) (out : Computation) : ¬ Typed (prog 8) v out := by
  intro t
  have h := ((fieldPlan 8).exact v out |>.mp t).1
  obtain ⟨_,value,e⟩ := h
  have absent : fieldType [] 8
      (Common.record 7 ((Composed.Code.read v (fieldPlan 8).code).1) Common.exactEmpty) = none := rfl
  change fieldType [] 8 (Common.record 7 _ Common.exactEmpty) = some value at e
  contradiction

theorem field_at_bool : ∃ out, Typed (prog 7) positive out := by
  refine ⟨(fieldPlan 7).code.read positive,((fieldPlan 7).exact _ _).mpr ⟨?_,comp_refl _⟩⟩
  change ((True ∧ Core.PresenceGeneration.Comp.le Common.model
      (Common.model.base .bool,Common.rowEmpty) (Common.model.base .bool,Common.rowEmpty)) ∧
      True ∧ Common.Subtype Common.exactEmpty Common.emptyRecord) ∧ _
  exact ⟨⟨⟨trivial,comp_refl _⟩,trivial,Common.exactEmpty_below_width⟩,⟨_,rfl⟩⟩

theorem field_at_int_empty (out : Computation) : ¬ Typed (prog 7) negative out := by
  intro t
  have h := (((fieldPlan 7).exact _ _).mp t).1
  have clash : Common.Subtype (.base .bool) (.base .int) := h.1.1.2.1
  exact (by decide : Inference.Base.bool ≠ .int) ((BaseOrder.base_iff _ _).mp clash)

theorem branch_at_bool : ∃ out, Typed (branchProg false) positive out := by
  refine ⟨(branchPlan false).code.read positive,((branchPlan false).exact _ _).mpr ⟨?_,comp_refl _⟩⟩
  refine ⟨⟨⟨⟨trivial,Common.subtype_refl _⟩,trivial,trivial⟩,?_⟩,?_⟩
  · exact (Common.common_union_is_join _ _ _).mpr
      ⟨Common.subtype_refl _,Common.subtype_refl _⟩
  · exact ⟨⟨⟨trivial,comp_refl _⟩,trivial,Common.exactEmpty_below_width⟩,
      trivial,trivial,Common.exactEmpty_below_width⟩

theorem branch_wrong_guard (v : Fin 1 → Common.Ty) (out : Computation) :
    ¬ Typed (branchProg true) v out := by
  intro t
  have h := (((branchPlan true).exact _ _).mp t).1
  have bad : Common.Subtype (.union (.base .bool) (.base .int)) (.base .bool) := h.1.2
  have intBool := ((Common.common_union_is_join _ _ _).mp bad).2
  exact (by decide : Inference.Base.int ≠ .bool) ((BaseOrder.base_iff _ _).mp intBool)

end Yulang.I144.C691.ComposedControls
