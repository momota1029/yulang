import Yulang.I146RootSignedVarianceC701

/-! Independent typing of the double-contravariant authored callback
argument. The result of its inner call and its immediate row are
existential choices in the model family, not input fields. -/
namespace Yulang.I146.C701.Signed.Higher

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared (exact_call_shape)
open Yulang.I146.C701.Covariant (negativeCapture ArgModel Demands all_covariant_demand_models)
open Yulang.I145.C697.Arrow (evalRows arrow_le rows_mono fnValue)
open Yulang.I145.C697.ExactCall (constrain_to_argument)
open Yulang.I145.C697.Clamp (upper_left)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff subtype_top)
open Common (rowEmpty rowLe_refl subtype_refl subtype_trans)

def fnArg (x output : Computation) (immediate : Common.Row) : Computation :=
  (.inter (Comp.arrow Common.model x output) .top,immediate)

def returnedClosure (x output : Computation) (immediate : Common.Row) : Computation :=
  fnValue (fnArg x output immediate) (evalRows immediate output) rowEmpty

theorem returned_closure_is_covariant (x y output : Computation) (immediate : Common.Row)
    (h : Comp.le Common.model x y) :
    Comp.le Common.model (returnedClosure x output immediate) (returnedClosure y output immediate) := by
  have domain : Comp.le Common.model (fnArg y output immediate) (fnArg x output immediate) := by
    refine ⟨(inter_upper_iff _ _ _).mpr ⟨?_,subtype_top _⟩,rowLe_refl _⟩
    exact subtype_trans (upper_left _ _)
      ((arrow_le y output x output rowEmpty rowEmpty).mpr ⟨h,comp_refl _,rowLe_refl _⟩).1
  exact (arrow_le _ _ _ _ _ _).mpr ⟨domain,comp_refl _,rowLe_refl _⟩

def higherArg (out : Computation) (immediate : Common.Row) : ArgModel :=
  ⟨fun x => returnedClosure x out immediate,fun h => returned_closure_is_covariant _ _ _ _ h⟩

theorem captured_closure_every_result (x out : Computation) :
    Typing [] ([.mono x] : List (Binding s)) (.lam (.app (.var 0) (.var 1))) out ↔
      ∃ value row, Comp.le Common.model (returnedClosure x value row) out := by
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨g,b,inside,above⟩
    obtain ⟨a,applied,upper⟩ := (exact_call_shape (Γ := [.mono g,.mono x])
      (fun _ => mono_var (v := g) (i := 0) rfl) (fun _ => mono_var (v := x) (i := 1) rfl) _).mp inside
    have accepts : Comp.le Common.model g (fnArg x a g.2) :=
      ⟨(inter_upper_iff _ _ _).mpr ⟨applied,subtype_top _⟩,rowLe_refl _⟩
    exact ⟨a,g.2,le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr ⟨accepts,upper,rowLe_refl _⟩) above⟩
  · rintro ⟨a,rows,upper⟩
    let g := fnArg x a rows
    refine ⟨g,evalRows g.2 a,?_,upper⟩
    apply (exact_call_shape (Γ := [.mono g,.mono x])
      (fun _ => mono_var (v := g) (i := 0) rfl) (fun _ => mono_var (v := x) (i := 1) rfl) _).mpr
    exact ⟨a,upper_left _ _,comp_refl _⟩

theorem call_to_captured_closure_every_result (x out : Computation) :
    Typing [] ([.mono x] : List (Binding s)) (.app (.var 0) (.lam (.app (.var 0) (.var 1)))) out ↔
      ∃ value row result,
        Common.Subtype x.1 (Comp.arrow Common.model (returnedClosure x value row) result) ∧
        Comp.le Common.model (evalRows x.2 result) out := by
  rw [Typing.app_iff]
  constructor
  · rintro ⟨domain,ret,er,fn,argument,above⟩
    obtain ⟨value,row,below⟩ := (captured_closure_every_result x _).mp argument
    have callable := (mono_var (v := x) (i := 0) rfl).mp fn
    obtain ⟨answer,read,applyTo,bound⟩ := (constrain_to_argument x (returnedClosure x value row) out).mp
      ⟨domain,ret,er,callable,below,above⟩
    exact ⟨value,row,answer,applyTo.1,le_trans _ _ _ (rows_mono applyTo.2 (comp_refl _)) bound⟩
  · rintro ⟨value,row,result,fit,above⟩
    refine ⟨returnedClosure x value row,result,x.2,?_,?_,above⟩
    · exact .var rfl (.mono ⟨fit,rowLe_refl _⟩)
    · exact (captured_closure_every_result x _).mpr ⟨value,row,comp_refl _⟩

def demands (inner : Computation) (localRows : Common.Row) (result : Computation) : Demands :=
  [(higherArg inner localRows,result)]

theorem exact_double_crossing_source (out : Computation) :
    Declarative negativeCapture out ↔
      ∃ (inner : Computation) (localRows : Common.Row) (result raw : Computation),
        let narrow := Yulang.I146.C701.Covariant.clipped (demands inner localRows result) raw
        Comp.le Common.model (fnValue narrow (evalRows narrow.2 result) rowEmpty) out := by
  change Typing [] [] (.lam (.app (.var 0) (.lam (.app (.var 0) (.var 1))))) out ↔ _
  rw [Typing.lam_iff]
  have Q (inner : Computation) (r : Common.Row) (answer : Computation) :=
    all_covariant_demand_models (demands inner r answer) (fun x => evalRows x.2 answer)
      (fun h _ => rows_mono h.2 (comp_refl _)) out
  constructor
  · rintro ⟨x,b,proof,above⟩
    obtain ⟨a,r,value,fit,upper⟩ := (call_to_captured_closure_every_result x _).mp proof
    have accepted : Yulang.I146.C701.Covariant.satisfies (demands a r value) x :=
      fun _ hit => (List.mem_singleton.mp hit).symm ▸ fit
    exact ⟨a,r,value,(Q a r value).mp ⟨x,accepted,le_trans _ _ _
      ((arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,upper,rowLe_refl _⟩) above⟩⟩
  · rintro ⟨a,r,value,raw,above⟩
    obtain ⟨x,checks,up⟩ := (Q a r value).mpr ⟨raw,above⟩
    exact ⟨x,evalRows x.2 value,(call_to_captured_closure_every_result x _).mpr
      ⟨a,r,value,checks _ List.mem_cons_self,comp_refl _⟩,up⟩

end Yulang.I146.C701.Signed.Higher
