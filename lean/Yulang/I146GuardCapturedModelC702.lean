import Yulang.I146GuardLexicalControlsC702
import Yulang.I146GuardChainModelC702

/-! Independent typing of the guarded lexical closure. The capture is
monomorphic in the surrounding root; the local formal is an independent
parameter, not an allocated call result and never Boolean-clamped. -/
namespace Yulang.I146.C702.Guard.Mixed

open Inference (Base)
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared (exact_call_shape)
open Yulang.I146.C701.Joint.Computed (booleanClamp clamp_is_boolean good_guard_can_be_clipped_without_weakening)
open Yulang.I146.C701.Covariant (ArgModel Demands clipped satisfies all_covariant_demand_models)
open Yulang.I146.C702.Guard.Chain (valueInput guardModel)
open Yulang.I145.C697.Arrow (fnValue arrow_le evalRows rows_mono)
open Yulang.I145.C697.ExactCall (constrain_to_argument)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.CommonEffectUniversalArms (union_le_iff)
open Common (rowEmpty rowJoin rowLe_refl subtype_trans)

def guardedFormal (x a g : Computation) : Computation :=
  (a.1,rowJoin (rowJoin x.2 g.2) a.2)

def acceptsGuard (tag : Base) (x g : Computation) : Prop :=
  Common.Subtype x.1 (Comp.arrow Common.model (valueInput tag) (booleanClamp g))

theorem captured_body_results (tag : Base) (Γ : List (Binding s)) (x a out : Computation) :
    Typing [] (.mono a :: .mono x :: Γ) (closureBody tag).embed out ↔
      ∃ g, acceptsGuard tag x g ∧ Comp.le Common.model (guardedFormal x a g) out := by
  change Typing [] (.mono a :: .mono x :: Γ)
    (.branch (.app (.var 1) (.lit tag)) (.var 0) (.var 0)) out ↔ _
  rw [Typing.branch_iff]
  have rootRead := fun o => mono_var (sig := []) (Γ := .mono a :: .mono x :: Γ) (v := x) (i := 1) (out := o) rfl
  have localRead := fun o => mono_var (sig := []) (Γ := .mono a :: .mono x :: Γ) (v := a) (i := 0) (out := o) rfl
  constructor
  · rintro ⟨e,l,r,g,lhs,rhs,upper⟩
    obtain ⟨guard,called,known⟩ :=
      (exact_call_shape rootRead (fun _ => Typing.lit_iff _ _ _ _) _).mp g
    have reduced := subtype_trans called ((arrow_le (valueInput tag) guard (valueInput tag)
      (booleanClamp guard) rowEmpty rowEmpty).mpr
      ⟨comp_refl _,good_guard_can_be_clipped_without_weakening guard known.1,rowLe_refl _⟩).1
    have l := (localRead l).mp lhs
    refine ⟨guard,reduced,⟨subtype_trans l.1 ((union_le_iff _ _ _).mp upper.1).1,?_⟩⟩
    intro k h
    exact upper.2 k (h.elim (fun p => .inl (known.2 k p)) (fun q => .inr (.inl (l.2 k q))))
  · rintro ⟨g,called,upper⟩
    refine ⟨rowJoin x.2 g.2,a,a,?_,.var rfl (.mono (comp_refl _)),.var rfl (.mono (comp_refl _)),?_⟩
    · exact (exact_call_shape rootRead (fun _ => Typing.lit_iff _ _ _ _) _).mpr
        ⟨booleanClamp g,called,clamp_is_boolean _,rowLe_refl _⟩
    · refine ⟨(union_le_iff _ _ _).mpr ⟨upper.1,upper.1⟩,?_⟩
      intro k h
      exact upper.2 k (h.elim Or.inl (fun q => .inr (q.elim id id)))

def localArrow (a g x : Computation) : Computation :=
  fnValue a (guardedFormal x a g) rowEmpty

def captureArgument (a g : Computation) : ArgModel :=
  ⟨localArrow a g,by
    intro p q under
    apply (arrow_le _ _ _ _ _ _).mpr
    refine ⟨comp_refl _,⟨Common.subtype_refl _,?_⟩,rowLe_refl _⟩
    intro k h
    exact h.elim (fun z => .inl (z.elim (fun u => .inl (under.2 k u)) Or.inr)) Or.inr⟩

theorem captured_lambda_argument (tag : Base) (Γ : List (Binding s)) (x out : Computation) :
    Typing [] (.mono x :: Γ) (.lam (closureBody tag).embed) out ↔
      ∃ a g, acceptsGuard tag x g ∧ Comp.le Common.model (localArrow a g x) out := by
  rw [Typing.lam_iff]
  constructor
  · rintro ⟨a,y,inside,upper⟩
    obtain ⟨g,ok,res⟩ := (captured_body_results tag Γ x a y).mp inside
    exact ⟨a,g,ok,le_trans _ _ _
      ((arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,res,rowLe_refl _⟩) upper⟩
  · rintro ⟨a,g,ok,upper⟩
    exact ⟨a,guardedFormal x a g,(captured_body_results tag Γ x a _).mpr
      ⟨g,ok,comp_refl _⟩,upper⟩

def demands (tag : Base) (localArg g ret : Computation) : Demands :=
  [(guardModel tag,booleanClamp g),(captureArgument localArg g,ret)]

theorem root_captured_call_model (tag : Base) (x out : Computation) :
    Typing [] ([.mono x] : List (Binding 1)) (.app (.var 0) (.lam (closureBody tag).embed)) out ↔
      ∃ a g ret, satisfies (demands tag a g ret) x ∧ Comp.le Common.model (evalRows x.2 ret) out := by
  rw [Typing.app_iff]
  constructor
  · rintro ⟨a,b,e,hf,ha,upper⟩
    have H := (mono_var (Γ := ([.mono x] : List (Binding 1))) (v := x) (i := 0) rfl).mp hf
    obtain ⟨arg,g,good,A⟩ := (captured_lambda_argument tag [] x a).mp ha
    obtain ⟨v,_,called,next⟩ := (constrain_to_argument x (localArrow arg g x) out).mp ⟨a,b,e,H,A,upper⟩
    refine ⟨arg,g,v,?_,le_trans _ _ _ (rows_mono called.2 (comp_refl _)) next⟩
    intro q mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact good
    · obtain rfl := List.mem_singleton.mp tail
      exact called.1
  · rintro ⟨a,g,v,both,upper⟩
    refine ⟨localArrow a g x,v,x.2,.var rfl (.mono ⟨?_,rowLe_refl _⟩),?_,upper⟩
    · exact both _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact (captured_lambda_argument tag [] x _).mpr ⟨a,g,both _ List.mem_cons_self,comp_refl _⟩

theorem closed_capture_models (tag : Base) (out : Computation) :
    Declarative (direct tag) out ↔
      ∃ a g v raw,
        let d := clipped (demands tag a g v) raw
        Comp.le Common.model (fnValue d (evalRows d.2 v) rowEmpty) out := by
  change Typing [] [] (.lam (.app (.var 0) (.lam (closureBody tag).embed))) out ↔ _
  rw [Typing.lam_iff]
  have all (a g v : Computation) :=
    all_covariant_demand_models (demands tag a g v) (fun x => evalRows x.2 v)
      (fun h _ => rows_mono h.2 (comp_refl _)) out
  constructor
  · rintro ⟨x,v,inside,upper⟩
    obtain ⟨a,g,result,fit,h⟩ := (root_captured_call_model tag x v).mp inside
    obtain ⟨raw,below⟩ := (all a g result).mp ⟨x,fit,le_trans _ _ _
      ((arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,h,rowLe_refl _⟩) upper⟩
    exact ⟨a,g,result,raw,below⟩
  · rintro ⟨a,g,v,raw,below⟩
    obtain ⟨x,fit,upper⟩ := (all a g v).mpr ⟨raw,below⟩
    exact ⟨x,evalRows x.2 v,(root_captured_call_model tag x _).mpr ⟨a,g,v,fit,comp_refl _⟩,upper⟩

end Yulang.I146.C702.Guard.Mixed
