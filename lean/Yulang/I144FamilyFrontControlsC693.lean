import Yulang.I144FamilyFrontC693

namespace Yulang.I144.C693.GenericFamily.Controls
open C690.Fragment (Program F)
open C690.Interface (Typed Admissible Valuation)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C687 Yulang.I143.C689 Yulang.I143.C679.LetEta

abbrev r := Structural.RecordGap.raw
abbrev recordProgram := Structural.RecordGap.program

theorem previous_record_is_now_guarded :
    ∃ p : Root r, run recordProgram = .guarded r p :=
  actual_family_plan _ Structural.RecordGap.gap_inside.1

theorem previous_record_principal :
    ∃ a ∈ (run recordProgram).plans, ∀ v out, Typed recordProgram v out ↔ a.Up v out :=
  actual_all_family_principal _ Structural.RecordGap.gap_inside.1

def batch : SymbolicEntry.Input 1 := ⟨[],.letE
  (.pair (.lam (.var 0)) (.variant 8 (.lit .bool)))
  (.app (.fst (.var 0)) (.lit .int))⟩
def batchProgram : Program 1 1 := .family batch

theorem batch_inside : F batchProgram := by decide

theorem batch_plan : ∃ p : Root batch, run batchProgram = .guarded batch p :=
  actual_family_plan _ batch_inside

theorem batch_independently_typed (v : Valuation batchProgram) : Typed batchProgram v (pure (.base .int)) := by
  let int : Computation := pure (.base .int)
  let boolean : Computation := pure (.base .bool)
  let tag : Computation := (Common.model.variant 8 boolean.1,boolean.2)
  let arrow := pure (Core.PresenceGeneration.Comp.arrow Common.model int int)
  let pair := C690.FamilySemantics.productComp arrow tag
  have idT : CommonEffectRecursiveSource.Typing (scopes := 1) [] [] (.lam (.var 0)) arrow :=
    (C690.BindingConstructors.identity_scheme _ _ _).mpr ⟨int,comp_refl _⟩
  have tagT : CommonEffectRecursiveSource.Typing (scopes := 1) [] [] (.variant 8 (.lit .bool)) tag :=
    .variant (.lit (comp_refl boolean)) (comp_refl _)
  have pairT := CommonEffectRecursiveSource.Typing.pair idT tagT (comp_refl pair)
  have lookup : CommonEffectRecursiveSource.Typing (scopes := 1) []
      [.mono (pure pair.1)] (.var 0) pair :=
    .var rfl (.mono ⟨Common.subtype_refl _,by intro p hp; exact False.elim hp⟩)
  have projected : CommonEffectRecursiveSource.Typing (scopes := 1) []
      [.mono (pure pair.1)] (.fst (.var 0)) arrow :=
    .fst lookup ⟨Common.subtype_refl _,fun p h => h.elim False.elim False.elim⟩
  have called : CommonEffectRecursiveSource.Typing (scopes := 1) [] [.mono (pure pair.1)]
      (.app (.fst (.var 0)) (.lit .int)) int :=
    .app projected (.lit (comp_refl int))
    ⟨Common.subtype_refl _,fun _ h => h.elim False.elim False.elim⟩
  exact .letComputed pairT called ⟨Common.subtype_refl _,fun _ h => h.elim (fun x => x.elim False.elim False.elim) False.elim⟩

def negativeFamily : SymbolicEntry.Input 1 := ⟨[],.app (.lit .int) (.lit .unit)⟩

theorem negativeFamily_inside : F (Program.family (s := 1) negativeFamily) := by decide
theorem negativeFamily_no_model (v : Fin 1 → Common.Ty) (out : Computation) :
    ¬ Typed (Program.family (s := 1) negativeFamily) v out := EchoControls.lit_not_app .int

theorem uninhabited_guarded (p : Root negativeFamily) (v : Fin 1 → Common.Ty) (w : p.Param) :
    ¬ p.check v () w := by
  intro valid
  exact negativeFamily_no_model v _ ((root_model (s := 1) negativeFamily p v _).mpr ⟨w,valid,comp_refl _⟩)

theorem actual_old_ground_rejection : (run Structural.Controls.bad).rejects = true :=
  Structural.Controls.bad_actual_rejection

def groundEcho : Program 1 1 := .ground EchoApply.input

theorem groundEcho_admissible : F groundEcho ∧ Admissible groundEcho :=
  ⟨by decide,EchoApply.close_admissible⟩

theorem groundEcho_typed (v : Valuation groundEcho) : Typed groundEcho v EchoApply.minimum :=
  EchoApply.minimum_typed

end Yulang.I144.C693.GenericFamily.Controls
