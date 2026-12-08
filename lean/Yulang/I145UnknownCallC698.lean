import Yulang.I145LambdaPublicC698

/-! Every exact ordinary callee and argument can use the same constraint
materialization, without inspecting the callee syntax or choosing a result.
The fresh semantic result does not change either child's already evaluated
scheme or any of its retained obligations. -/
namespace Yulang.I145.C698.Relation

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (SemanticSignature)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.ExactCall (constrain_to_argument materialize materialize_reads materialize_check)
open Yulang.I145.C697.Arrow (readApp fnValue evalRows rows_mono)
open Yulang.I145.C698.Alloc (WC WN)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)

theorem need_at_fresh_slot (γ : Name n → Computation) (next : Nat) (a : Computation)
    (ls : List (Need n)) (below : WN next ls) :
    AllNeeds (changed γ (localName next) a) ls ↔ AllNeeds γ ls :=
  absent_allNeeds γ _ a ls (fun g mem present => (Nat.lt_irrefl next) (below g mem _ present))

theorem app_witness_exact {S : List SemanticSignature} {Γ : List (CommonEffectRecursiveSource.Binding s)}
    {γ : Name n → Computation} {f x : CommonEffectRecursiveSource.Expr s} {a b : Step n}
    (F : ExactAt S Γ f γ a) (X : ExactAt S Γ x γ b) (out : Computation) :
    CommonEffectRecursiveSource.Typing S Γ (.app f x) out ↔
    AllNeeds γ a.needs ∧ AllNeeds γ b.needs ∧ ∃ res : Computation,
      Common.Subtype (a.code.eval Common.model γ).1 (Comp.arrow Common.model (b.code.eval Common.model γ) res) ∧
      Comp.le Common.model (evalRows (a.code.eval Common.model γ).2 res) out := by
  rw [CommonEffectRecursiveSource.Typing.app_iff]
  constructor
  · rintro ⟨dom,ret,row,fn,xx,upper⟩
    obtain ⟨fOK,floor⟩ := (F _).mp fn
    obtain ⟨xOK,fits⟩ := (X _).mp xx
    have app : readApp (a.code.eval Common.model γ) (b.code.eval Common.model γ) out :=
      ⟨dom,ret,row,floor,fits,upper⟩
    obtain ⟨res,immediate,applies,target⟩ := (constrain_to_argument _ _ _).mp app
    exact ⟨fOK,xOK,res,applies.1,le_trans _ _ _ (rows_mono applies.2 (comp_refl _)) target⟩
  · rintro ⟨fOK,xOK,res,arrow,target⟩
    refine ⟨b.code.eval Common.model γ,res,(a.code.eval Common.model γ).2,?_ ,(X _).mpr ⟨xOK,comp_refl _⟩,target⟩
    exact (F _).mpr ⟨fOK,arrow,Common.rowLe_refl _⟩

theorem materialized_call_exact {S : List SemanticSignature} {Γ : List (CommonEffectRecursiveSource.Binding s)}
    {γ : Name n → Computation} {f x : CommonEffectRecursiveSource.Expr s} {a b : Step n}
    (F : ExactAt S Γ f γ a) (X : ExactAt S Γ x γ b)
    (next : Nat) (safeA : WC next a.code ∧ WN next a.needs)
    (safeB : WC next b.code ∧ WN next b.needs) (out : Computation) :
    CommonEffectRecursiveSource.Typing S Γ (.app f x) out ↔
    ∃ res, Lower (changed γ (localName next) res) (materialize a b next).1 out := by
  rw [app_witness_exact F X]
  have check (res : Computation) :
      AllNeeds (changed γ (localName next) res) (materialize a b next).1.needs ↔
        AllNeeds γ a.needs ∧ AllNeeds γ b.needs ∧
        Common.Subtype (a.code.eval Common.model γ).1 (Comp.arrow Common.model (b.code.eval Common.model γ) res) := by
    refine (materialize_check a b next (changed γ (localName next) res)).trans ?_
    change AllNeeds (changed γ (localName next) res) a.needs ∧
      AllNeeds (changed γ (localName next) res) b.needs ∧
      Common.Subtype (a.code.eval Common.model (changed γ (localName next) res)).1
        (Comp.arrow Common.model (b.code.eval Common.model (changed γ (localName next) res))
          (changed γ (localName next) res (localName next))) ↔ _
    rw [need_at_fresh_slot γ next res _ safeA.2,need_at_fresh_slot γ next res _ safeB.2,
      captures_unchanged γ res next a.code safeA.1,captures_unchanged γ res next b.code safeB.1,changed_at]
  have eval (res : Computation) :
      (materialize a b next).1.code.eval Common.model (changed γ (localName next) res) =
        evalRows (a.code.eval Common.model γ).2 res := by
    rw [materialize_reads]
    change evalRows (a.code.eval Common.model (changed γ (localName next) res)).2
      (changed γ (localName next) res (localName next)) = _
    rw [captures_unchanged γ res next a.code safeA.1,changed_at]
  constructor
  · rintro ⟨fOK,xOK,res,applies,result⟩
    refine ⟨res,(check res).mpr ⟨fOK,xOK,applies⟩,?_⟩
    rw [eval]
    exact result
  · rintro ⟨res,ok,upper⟩
    obtain ⟨fOK,xOK,app⟩ := (check res).mp ok
    refine ⟨fOK,xOK,res,app,?_⟩
    rw [← eval]
    exact upper

end Yulang.I145.C698.Relation
