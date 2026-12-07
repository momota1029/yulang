import Yulang.I143DirectReceipt687

/-! The constant lambda's least semantic computation is pure.
Contextual weakening can still assign it any immediate row. -/
namespace Yulang.I143.C687.OneWeakening
open Common (Ty Row rowLe rowEmpty)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Core.PresenceGeneration (Comp)
open C679.LetEta (comp_refl pure)
open C685.ArrowShape (rowAll)
open Yulang.I142.C677 (Input Declarative infer)

def int : Ty := .base .int
def result : Computation := pure int
def domain : Computation := (.top,rowAll)
def least : Computation := pure (Comp.arrow Common.model domain result)

def input : Input 1 := ⟨[],[],.lam (.lit .int)⟩
theorem admissible : input.Admissible := ⟨rfl,by simp [input]⟩

theorem exact_principal (out : Computation) : Declarative input out ↔ Comp.le Common.model least out := by
  change Typing [] ([] : List (Binding 1)) (.lam (.lit .int)) out ↔ _
  constructor
  · intro h
    cases h with
    | lam body relation =>
      rename_i a b
      have litBound : Comp.le Common.model result b := by
        cases body with
        | lit hit => exact hit
      have fn := (Common.common_arrow_iff domain.1 a.1 result.1 b.1 domain.2 a.2 result.2 b.2).mpr
        ⟨CommonEffectTypeNormalisation.subtype_top _,fun _ _ => trivial,litBound.1,litBound.2⟩
      exact ⟨Common.subtype_trans fn relation.1,Common.rowEmpty_le _⟩
  · intro h
    exact .lam (a := domain) (b := result) (.lit (comp_refl _)) h

theorem any_immediate (R : Row) : Declarative input (least.1,R) :=
  (exact_principal _).mpr ⟨Common.subtype_refl _,Common.rowEmpty_le _⟩

theorem infer_covers (cert : DirectReceipt.checked input = true) (R : Row) :
    ∃ a ∈ (infer input).alternatives,
      ∃ (rr : a.RParameters) (vv : a.VParameters), Common.CompEquivalent (a.instantiate rr vv) (least.1,R) :=
  DirectReceipt.readback input admissible cert _ (any_immediate R)

theorem principal_instance (cert : DirectReceipt.checked input = true) :
    ∃ a ∈ (infer input).alternatives,
      ∃ (rr : a.RParameters) (vv : a.VParameters), ∀ out, Declarative input out ↔
        Comp.le Common.model (a.instantiate rr vv) out := by
  obtain ⟨a,infered,rr,vv,eq⟩ := infer_covers cert rowEmpty
  refine ⟨a,infered,rr,vv,?_⟩
  intro out
  rw [exact_principal]
  exact ⟨fun h => ⟨Common.subtype_trans eq.1.1 h.1,Common.rowLe_trans eq.2.1 h.2⟩,
    fun h => ⟨Common.subtype_trans eq.1.2 h.1,Common.rowLe_trans eq.2.2 h.2⟩⟩

end Yulang.I143.C687.OneWeakening
