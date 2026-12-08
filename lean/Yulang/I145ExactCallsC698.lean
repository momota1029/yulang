import Yulang.I145ConstructorRelationC698

/-! Exact readings of general fixed-arrow calls and both projections.
A deferred head or captured polymorphic function is not asserted fixed. -/
namespace Yulang.I145.C698.Relation

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (SemanticSignature)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Arrow (readApp fixed_function)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)

variable {S : List SemanticSignature} {Γ : List (CommonEffectRecursiveSource.Binding s)}
variable {γ : Name n → Computation} {a b : Step n} {e f : CommonEffectRecursiveSource.Expr s}

theorem proj_at (right : Bool) (x y : Ty n) (head : a.code.ty = .pair x y)
    (p : ExactAt S Γ e γ a) :
    ExactAt S Γ (if right then .snd e else .fst e) γ
      ⟨⟨if right then y else x,a.code.row⟩,a.needs,none⟩ := by
  have r : (a.code.eval Common.model γ).1 =
      Common.pair (x.eval Common.model γ) (y.eval Common.model γ) := by
    change a.code.ty.eval Common.model γ = _
    rw [head]
    rfl
  cases right
  · intro out
    change CommonEffectRecursiveSource.Typing S Γ (.fst e) out ↔ _
    rw [CommonEffectRecursiveSource.Typing.fst_iff]
    constructor
    · rintro ⟨u,v,z,inside,upper⟩
      have check := (p _).mp inside
      have ty : Common.Subtype (Common.pair (x.eval Common.model γ) (y.eval Common.model γ))
          (Common.pair u v) := r ▸ check.2.1
      exact ⟨check.1,le_trans _ (u,z) _ ⟨((Common.common_pair_iff _ _ _ _).mp ty).1,check.2.2⟩ upper⟩
    · rintro ⟨ok,bound⟩
      exact ⟨x.eval Common.model γ,y.eval Common.model γ,a.code.row.eval Common.model γ,
        (p _).mpr ⟨ok,⟨r ▸ Common.subtype_refl _,Common.rowLe_refl _⟩⟩,bound⟩
  · intro out
    change CommonEffectRecursiveSource.Typing S Γ (.snd e) out ↔ _
    rw [CommonEffectRecursiveSource.Typing.snd_iff]
    constructor
    · rintro ⟨u,v,z,inside,upper⟩
      have check := (p _).mp inside
      have ty : Common.Subtype (Common.pair (x.eval Common.model γ) (y.eval Common.model γ))
          (Common.pair u v) := r ▸ check.2.1
      exact ⟨check.1,le_trans _ (v,z) _ ⟨((Common.common_pair_iff _ _ _ _).mp ty).2,check.2.2⟩ upper⟩
    · rintro ⟨ok,bound⟩
      exact ⟨x.eval Common.model γ,y.eval Common.model γ,a.code.row.eval Common.model γ,
        (p _).mpr ⟨ok,⟨r ▸ Common.subtype_refl _,Common.rowLe_refl _⟩⟩,bound⟩

theorem fixed_at (d t : Ty n) (p r : Row n) (head : a.code.ty = .arrow d p t r)
    (ha : ExactAt S Γ e γ a) (hb : ExactAt S Γ f γ b) :
    ExactAt S Γ (.app e f) γ
      ⟨⟨t,join a.code.row r⟩,a.needs ++ b.needs ++ [.val b.code.ty d,.eff b.code.row p],none⟩ := by
  intro out
  let dom := (d.eval Common.model γ,p.eval Common.model γ)
  let res := (t.eval Common.model γ,r.eval Common.model γ)
  let eff := a.code.row.eval Common.model γ
  have headEval : a.code.eval Common.model γ = Yulang.I145.C697.Arrow.fnValue dom res eff := by
    change (a.code.ty.eval Common.model γ,_) = _
    rw [head]
    rfl
  have rows := eval_join a.code.row r γ
  constructor
  · intro typed
    obtain ⟨x,y,z,fn,arg,target⟩ := (CommonEffectRecursiveSource.Typing.app_iff _ _ _ _ _).mp typed
    have hf := (ha _).mp fn
    have hx := (hb _).mp arg
    have hfun : Comp.le Common.model (Yulang.I145.C697.Arrow.fnValue dom res eff)
        (Yulang.I145.C697.Arrow.fnValue x y z) := headEval ▸ hf.2
    have rd : readApp (Yulang.I145.C697.Arrow.fnValue dom res eff) (b.code.eval Common.model γ) out :=
      ⟨x,y,z,hfun,hx.2,target⟩
    obtain ⟨fit,result⟩ := (fixed_function dom res _ out eff).mp rd
    refine ⟨(all_append _ _ _).mpr ⟨(all_append _ _ _).mpr ⟨hf.1,hx.1⟩,?_⟩,?_⟩
    · intro k mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · exact fit.1
      · exact fit.2
    · change Comp.le Common.model (res.1,(join a.code.row r).eval Common.model γ) out
      rw [rows]
      exact result
  · rintro ⟨ok,goal⟩
    obtain ⟨kids,extra⟩ := (all_append _ _ _).mp ok
    obtain ⟨fn,arg⟩ := (all_append _ _ _).mp kids
    have fit : Comp.le Common.model (b.code.eval Common.model γ) dom :=
      ⟨extra (.val b.code.ty d) (by simp),extra (.eff b.code.row p) (by simp)⟩
    apply (CommonEffectRecursiveSource.Typing.app_iff _ _ _ _ _).mpr
    refine ⟨dom,res,eff,(ha _).mpr ⟨fn,headEval ▸ comp_refl _⟩,(hb _).mpr ⟨arg,fit⟩,?_⟩
    change Comp.le Common.model (res.1,Common.rowJoin eff res.2) out
    change Comp.le Common.model (res.1,(join a.code.row r).eval Common.model γ) out at goal
    rw [rows] at goal
    exact goal

end Yulang.I145.C698.Relation
