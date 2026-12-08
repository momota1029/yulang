import Yulang.I145LexicalDataVisitC698
import Yulang.I145FrameApplicationC697
import Yulang.I145LedgerEliminateC697

/-! Relate lexical binder models and real lambda frames before fixing a
public entry. The same relation justifies both escape as an ordinary
quantified arrow and specialized application to an actual argument. -/
namespace Yulang.I145.C698.Relation

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (SemanticSignature)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FrameSemantics (fits localCode actual_applyFrame_exact)
open Yulang.I145.C697.Arrow (fnValue readApp)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)

def FrameAt (S : List SemanticSignature) (Γ : List (CommonEffectRecursiveSource.Binding s))
    (e : CommonEffectRecursiveSource.Expr s) (γ : Name n → Computation)
    (q : Step n) (frame : Frame n) : Prop :=
  ∀ out, CommonEffectRecursiveSource.Typing S Γ e out ↔
    AllNeeds γ q.needs ∧ ∃ a, fits frame γ a ∧
      Comp.le Common.model (fnValue a (localCode frame γ a) (q.code.row.eval Common.model γ)) out

variable {S : List SemanticSignature} {Γ : List (CommonEffectRecursiveSource.Binding s)}
variable {γ : Name n → Computation} {k : Name n} {body : CommonEffectRecursiveSource.Expr s}
variable {inside closure : Step n}

theorem source_lambda_reads_raw
    (bodyRule : ∀ a, ExactAt S (.mono a :: Γ) body (changed γ k a) inside) (out : Computation) :
    CommonEffectRecursiveSource.Typing S Γ (.lam body) out ↔
      ∃ a, AllNeeds (changed γ k a) inside.needs ∧
        Comp.le Common.model (LambdaModel γ k inside.code a) out :=
  Yulang.I144.C690.BindingConstructors.lambda_scheme S Γ body
    (fun a => AllNeeds (changed γ k a) inside.needs)
    (fun a => inside.code.eval Common.model (changed γ k a)) bodyRule out

theorem ordinary_quantified_lambda_at
    (bodyRule : ∀ a, ExactAt S (.mono a :: Γ) body (changed γ k a) inside)
    (made : makeLambda k inside = some closure) (vis : Existing inside.code.ty) (out : Computation) :
    CommonEffectRecursiveSource.Typing S Γ (.lam body) out ↔
    AllNeeds γ closure.needs ∧
      ∃ x, Comp.le Common.model (closure.code.eval Common.model (changed γ k x)) out :=
  (source_lambda_reads_raw bodyRule out).trans (actual_lambda_eliminates_local k inside closure made vis γ out)

theorem frame_at {f : Frame n}
    (bodyRule : ∀ a, ExactAt S (.mono a :: Γ) body (changed γ k a) inside)
    (made : makeLambda k inside = some closure) (isFrame : closure.frame = some f) :
    FrameAt S Γ (.lam body) γ closure f := by
  cases goals : inside.needs.foldlM (collect k) {} with
  | none => simp [makeLambda,goals] at made
  | some b =>
    simp only [makeLambda,goals] at made
    obtain rfl := Option.some.inj made.symm
    obtain rfl := Option.some.inj isFrame.symm
    intro out
    rw [source_lambda_reads_raw bodyRule out]
    constructor
    · rintro ⟨a,all,le⟩
      have valid := (collected_exact k γ a inside.needs b goals).mpr all
      exact ⟨valid.2.2,a,⟨valid.1,valid.2.1⟩,le⟩
    · rintro ⟨pass,a,fit,le⟩
      exact ⟨a,(collected_exact k γ a inside.needs b goals).mp ⟨fit.1,fit.2,pass⟩,le⟩

theorem applied_frame_at {callee arg : CommonEffectRecursiveSource.Expr s} {f : Frame n} {a b q : Step n}
    (F : FrameAt S Γ callee γ a f) (X : ExactAt S Γ arg γ b)
    (ran : applyFrame f a b = some q) :
    ExactAt S Γ (.app callee arg) γ q := by
  intro out
  refine Iff.trans ?_ (actual_applyFrame_exact f a b q ran γ out)
  rw [CommonEffectRecursiveSource.Typing.app_iff]
  constructor
  · rintro ⟨dom,ret,row,fn,x,result⟩
    obtain ⟨needs,aFits,fit,sub⟩ := (F _).mp fn
    have argFloor := (X _).mp x
    exact ⟨needs,argFloor.1,aFits,fit,dom,ret,row,sub,argFloor.2,result⟩
  · rintro ⟨fnNeeds,argNeeds,aFits,fit,dom,ret,row,sub,bound,result⟩
    exact ⟨dom,ret,row,(F _).mpr ⟨fnNeeds,aFits,fit,sub⟩,(X _).mpr ⟨argNeeds,bound⟩,result⟩

end Yulang.I145.C698.Relation
