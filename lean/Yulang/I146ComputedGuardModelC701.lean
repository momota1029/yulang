import Yulang.I146GuardedRootNextBoundaryC701

/-! Preparation for the outstanding computed Boolean guard. Unlike
the literal guard case, the result of an actual call must be constrained
to Bool. The two demands share the root and its row; neither is an input
witness to the executable inference path. -/
namespace Yulang.I146.C701.Joint.Computed

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared (exact_call_shape)
open Yulang.I146.C701.Joint (computedGuard)
open Yulang.I146.C701.Covariant (ArgModel Demands clipped satisfies all_covariant_demand_models)
open Yulang.I145.C697.Arrow (fnValue arrow_le evalRows rows_mono)
open Yulang.I145.C697.ExactCall (constrain_to_argument)
open Yulang.I145.C697.Clamp (upper_left)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.PurePairLet (mono_var)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff)
open Yulang.CommonEffectUniversalArms (union_le_iff)
open Common (rowEmpty rowJoin rowLe_refl subtype_refl subtype_trans)

def unitInput : Computation := pure (.base .unit)

def afterGuard (x a : Computation) : Computation := (x.1,rowJoin x.2 a.2)

def guardArg (a : Computation) : ArgModel :=
  ⟨fun x => afterGuard x a,fun h =>
    ⟨h.1,fun k found => found.elim (fun prior => .inl (h.2 k prior)) (fun q => .inr q)⟩⟩

def demands (g out : Computation) : Demands :=
  [(⟨fun _ => unitInput, fun _ => comp_refl _⟩,g),(guardArg g,out)]

def booleanClamp (raw : Computation) : Computation := (.inter raw.1 (.base .bool),raw.2)

theorem clamp_is_boolean (raw : Computation) :
    Common.Subtype (booleanClamp raw).1 (.base .bool) := Yulang.I145.C697.Clamp.upper_right _ _

theorem good_guard_can_be_clipped_without_weakening (c : Computation)
    (good : Common.Subtype c.1 (.base .bool)) :
    Comp.le Common.model c (booleanClamp c) :=
  ⟨(inter_upper_iff _ _ _).mpr ⟨subtype_refl _,good⟩,rowLe_refl _⟩

theorem guard_argument_model (x out : Computation) :
    Typing [] ([.mono x] : List (Binding s))
      (.branch (.app (.var 0) (.lit .unit)) (.var 0) (.var 0)) out ↔
      ∃ a, Common.Subtype x.1 (Comp.arrow Common.model unitInput a) ∧
        Common.Subtype a.1 (.base .bool) ∧ Comp.le Common.model (afterGuard x a) out := by
  rw [Typing.branch_iff]
  constructor
  · rintro ⟨eg,l,r,test,a,b,up⟩
    obtain ⟨g,called,clamped⟩ := (exact_call_shape (Γ := [.mono x])
      (fun _ => mono_var (v := x) (i := 0) rfl) (fun _ => Typing.lit_iff _ _ _ _) _).mp test
    have left := (mono_var (v := x) (i := 0) rfl).mp a
    refine ⟨g,called,clamped.1,
      ⟨subtype_trans left.1 ((union_le_iff _ _ _).mp up.1).1,?_⟩⟩
    intro key hit
    exact up.2 key (.inl (clamped.2 key hit))
  · rintro ⟨a,bound,yes,upper⟩
    let eg := rowJoin x.2 a.2
    refine ⟨eg,x,x,?_,.var rfl (.mono (comp_refl _)),.var rfl (.mono (comp_refl _)),?_⟩
    · exact (exact_call_shape (Γ := [.mono x]) (fun _ => mono_var (v := x) (i := 0) rfl)
        (fun _ => Typing.lit_iff _ _ _ _) _).mpr ⟨a,bound,yes,rowLe_refl _⟩
    · refine ⟨(union_le_iff _ _ _).mpr ⟨upper.1,upper.1⟩,?_⟩
      intro k what
      exact upper.2 k (what.elim id (fun h => h.elim Or.inl Or.inl))

theorem outer_application_has_the_boolean_demand (x out : Computation) :
    Typing [] ([.mono x] : List (Binding s)) (.app (.var 0)
      (.branch (.app (.var 0) (.lit .unit)) (.var 0) (.var 0))) out ↔
      ∃ g value, satisfies (demands (booleanClamp g) value) x ∧
        Comp.le Common.model (evalRows x.2 value) out := by
  rw [Typing.app_iff]
  constructor
  · rintro ⟨dom,output,er,fn,arg,up⟩
    obtain ⟨g,initial,boolean,under⟩ := (guard_argument_model x _).mp arg
    have direct := (mono_var (v := x) (i := 0) rfl).mp fn
    obtain ⟨v,_,call,covered⟩ := (constrain_to_argument x (afterGuard x g) out).mp
      ⟨dom,output,er,direct,under,up⟩
    refine ⟨g,v,?_,le_trans _ _ _ (rows_mono call.2 (comp_refl _)) covered⟩
    intro q mem
    rcases List.mem_cons.mp mem with rfl | other
    · exact subtype_trans initial ((arrow_le _ _ _ _ rowEmpty rowEmpty).mpr
        ⟨comp_refl _,good_guard_can_be_clipped_without_weakening g boolean,rowLe_refl _⟩).1
    · obtain rfl := List.mem_singleton.mp other
      exact call.1
  · rintro ⟨g,value,good,up⟩
    refine ⟨afterGuard x (booleanClamp g),value,x.2,?_,?_,up⟩
    · exact .var rfl (.mono ⟨good _ (List.mem_cons.mpr (.inr List.mem_cons_self)),rowLe_refl _⟩)
    · exact (guard_argument_model x _).mpr
        ⟨booleanClamp g,good _ List.mem_cons_self,clamp_is_boolean g,comp_refl _⟩

theorem computed_guard_exact_declarative_model (out : Computation) :
    Declarative computedGuard out ↔
      ∃ g value raw, let closed := clipped (demands (booleanClamp g) value) raw
        Comp.le Common.model (fnValue closed (evalRows closed.2 value) rowEmpty) out := by
  change Typing [] [] (.lam (.app (.var 0) (.branch (.app (.var 0) (.lit .unit)) (.var 0) (.var 0)))) out ↔ _
  rw [Typing.lam_iff]
  have exact (g value : Computation) :=
    all_covariant_demand_models (demands (booleanClamp g) value) (fun x => evalRows x.2 value)
      (fun h _ => rows_mono h.2 (comp_refl _)) out
  constructor
  · rintro ⟨x,b,inside,up⟩
    obtain ⟨g,v,both,below⟩ := (outer_application_has_the_boolean_demand x b).mp inside
    exact ⟨g,v,(exact g v).mp ⟨x,both,le_trans _ _ _
      ((arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,below,rowLe_refl _⟩) up⟩⟩
  · rintro ⟨g,v,raw,above⟩
    obtain ⟨x,fit,up⟩ := (exact g v).mpr ⟨raw,above⟩
    exact ⟨x,evalRows x.2 v,(outer_application_has_the_boolean_demand x _).mpr ⟨g,v,fit,comp_refl _⟩,up⟩

end Yulang.I146.C701.Joint.Computed
