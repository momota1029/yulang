import Yulang.I144HandlerCompositionC690

/-! Small theorem-level controls for the fixed boundary and basic
record/row rules. No condition in F is defined from these controls. -/
namespace Yulang.I144.C690.BoundaryEvidence
open Yulang.I143.C689
open Controls (unionFixture ordinaryFixture strip strip2 ground)
open Core.PresenceGeneration (extend Comp)
open CommonEffectRecursiveSource (Expr Typing Binding)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I142.C677 (Declarative raw)

theorem union_fixture_pending_with_model :
    ∃ d : Interface.Residual (ground unionFixture),
      EntryPoint.run (ground unionFixture) = .deferred d ∧
        d.Holds () MinimalUnionCounterexample.witness := by
  have scope : Fragment.test (ground unionFixture) = false := rfl
  exact ⟨EntryPoint.original (ground unionFixture),
    Rejection.unhandled_is_own_residual (ground unionFixture) scope,
    (Rejection.deferred_models (EntryPoint.original (ground unionFixture)) () _).mpr
      MinimalUnionCounterexample.typed⟩

theorem strip_and_strip2_exact_models (out : Computation) :
    (raw strip).Holds (extend Empty.elim out) ↔
      (raw strip2).Holds (extend Empty.elim out) :=
  StripModels.generated_equiv _ _ 0 (.var 0) out

theorem unused_argument_row_weakening (r : Common.Row) :
    Declarative Controls.one ((Common.arrow .top (fun _ => True) (.base .int) Common.rowEmpty),r) := by
  change Typing [] [] (.lam (.lit .int))
    (Common.arrow .top (fun _ => True) (.base .int) Common.rowEmpty,r)
  exact .lam (a := (.top,fun _ => True)) (b := pure (.base .int)) (.lit (comp_refl _))
    ⟨Common.subtype_refl _,Common.rowEmpty_le _⟩

def fields : RecordComposition.Fields 1 :=
  [(7,.lit .bool,pure (.base .bool)),(8,.lit .int,pure (.base .int))]

theorem literal_minimum (s : Nat) (name : Inference.Base) :
    LetComposition.Minimum [] ([] : List (Binding s)) (.lit name) (pure (.base name)) := by
  intro out
  constructor
  · intro typing
    cases typing with
    | lit h => exact h
  · exact Typing.lit

theorem field_components :
    ∀ f ∈ fields, LetComposition.Minimum [] [] f.2.1 f.2.2 := by
  intro a mem
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact literal_minimum 1 .bool
  · exact literal_minimum 1 .int

theorem field_sees_first_label (out : Computation) :
    Typing [] [] (.field 7 (RecordComposition.build fields)) out ↔
      Comp.le Common.model (.base .bool,RecordComposition.effects fields) out :=
  RecordComposition.field_minimum [] [] 7 fields (pure (.base .bool)) rfl field_components out

theorem field_missing_label (out : Computation) :
    ¬ Typing [] [] (.field 12 (RecordComposition.build fields)) out :=
  RecordComposition.missing_field_untypable [] [] 12 fields rfl field_components out

end Yulang.I144.C690.BoundaryEvidence
