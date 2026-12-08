import Yulang.I146C701CoverageBoundary

/-! The new outward-capture coverage witness has an exact mathematical
description. Its nested function depends on the outer computation
only through the outer evaluation row, which is unchanged by clipping. -/
namespace Yulang.I146.C701.Boundary

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared (exact_call_shape)
open Yulang.I146.C701.Covariant (ArgModel Demands clipped satisfies all_covariant_demand_models)
open Yulang.I145.C697.Arrow (fnValue evalRows arrow_le rows_mono)
open Yulang.I145.C697.ExactCall (constrain_to_argument)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (comp_refl)
open Common (rowEmpty rowLe_refl)

def innerFunction (domain answer : Computation) (cap : Common.Row) : Computation :=
  fnValue domain (evalRows cap answer) rowEmpty

theorem inner_rows_go_covariantly (dom ans x y : Computation) (less : Comp.le Common.model x y) :
    Comp.le Common.model (innerFunction dom ans x.2) (innerFunction dom ans y.2) :=
  (arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,rows_mono less.2 (comp_refl _),rowLe_refl _⟩

def rawInput (arg : Computation) : ArgModel := ⟨fun _ => arg,fun _ => comp_refl _⟩

def reifiedInput (domain answer : Computation) : ArgModel :=
  ⟨fun x => innerFunction domain answer x.2,fun h => inner_rows_go_covariantly _ _ _ _ h⟩

def pending (domain inner outer : Computation) : Demands :=
  [(rawInput domain,inner),(reifiedInput domain inner,outer)]

theorem outward_lambda_source_models (root upper : Computation) :
    Typing [] ([.mono root] : List (Binding s)) (.lam (.app (.var 1) (.var 0))) upper ↔
      ∃ dom answer, Common.Subtype root.1 (Comp.arrow Common.model dom answer) ∧
        Comp.le Common.model (innerFunction dom answer root.2) upper := by
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨d,b,typed,wider⟩
    obtain ⟨a,fit,later⟩ := (exact_call_shape (Γ := [.mono d,.mono root])
      (fun _ => mono_var (v := root) (i := 1) rfl) (fun _ => mono_var (v := d) (i := 0) rfl) b).mp typed
    exact ⟨d,a,fit,le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,later,rowLe_refl _⟩) wider⟩
  · rintro ⟨d,a,fit,up⟩
    exact ⟨d,evalRows root.2 a,(exact_call_shape (Γ := [.mono d,.mono root])
      (fun _ => mono_var (v := root) (i := 1) rfl) (fun _ => mono_var (v := d) (i := 0) rfl) _).mpr
      ⟨a,fit,comp_refl _⟩,up⟩

theorem outward_application_uses_both_demands (x out : Computation) :
    Typing [] ([.mono x] : List (Binding s)) (.app (.var 0) (.lam (.app (.var 1) (.var 0)))) out ↔
      ∃ dom inner outer, satisfies (pending dom inner outer) x ∧
        Comp.le Common.model (evalRows x.2 outer) out := by
  rw [Typing.app_iff]
  constructor
  · rintro ⟨dom,res,row,f,a,above⟩
    obtain ⟨d,b,first,within⟩ := (outward_lambda_source_models x _).mp a
    have caller := (mono_var (v := x) (i := 0) rfl).mp f
    obtain ⟨c,read,applyTo,bound⟩ := (constrain_to_argument x (innerFunction d b x.2) out).mp
      ⟨dom,res,row,caller,within,above⟩
    refine ⟨d,b,c,?_,le_trans _ _ _ (rows_mono applyTo.2 (comp_refl _)) bound⟩
    intro q present
    rcases List.mem_cons.mp present with rfl | later
    · exact first
    · obtain rfl := List.mem_singleton.mp later
      exact applyTo.1
  · rintro ⟨d,b,c,fit,above⟩
    refine ⟨innerFunction d b x.2,c,x.2,?_,?_,above⟩
    · exact .var rfl (.mono ⟨fit _ (List.mem_cons.mpr (.inr List.mem_cons_self)),rowLe_refl _⟩)
    · exact (outward_lambda_source_models x _).mpr ⟨d,b,fit _ List.mem_cons_self,comp_refl _⟩

theorem outward_capture_has_a_clipped_model (out : Computation) :
    Declarative outwardCapture out ↔
      ∃ dom a b raw,
        let x := clipped (pending dom a b) raw
        Comp.le Common.model (fnValue x (evalRows x.2 b) rowEmpty) out := by
  change Typing [] [] (.lam (.app (.var 0) (.lam (.app (.var 1) (.var 0))))) out ↔ _
  rw [Typing.lam_iff]
  have shape (d a b : Computation) :=
    all_covariant_demand_models (pending d a b) (fun x => evalRows x.2 b)
      (fun h _ => rows_mono h.2 (comp_refl _)) out
  constructor
  · rintro ⟨x,got,body,upper⟩
    obtain ⟨d,a,b,both,lower⟩ := (outward_application_uses_both_demands x _).mp body
    exact ⟨d,a,b,(shape d a b).mp ⟨x,both,
      le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,lower,rowLe_refl _⟩) upper⟩⟩
  · rintro ⟨d,a,b,raw,upper⟩
    obtain ⟨x,both,above⟩ := (shape d a b).mpr ⟨raw,upper⟩
    exact ⟨x,evalRows x.2 b,(outward_application_uses_both_demands x _).mpr ⟨d,a,b,both,comp_refl _⟩,above⟩

end Yulang.I146.C701.Boundary
