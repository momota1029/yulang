import Yulang.I144PolyWitnessCompileC692

/-! The generalization boundary can also export non-minimum values.
Only the lambda right-hand side's existence is discharged at bottom;
values returned by the body keep all actual local witnesses. -/
namespace Yulang.I144.C692.PolyReturn
open C691
open C691.ScopeSupport (bounded)
open C691.GeneralizedCapture (witness)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure)

inductive Code (n : Nat) : Nat → Type where
  | minimum : PolyLet.Code n k → Code n k
  | generalized : OpenBody.Code n (k+1) → PolyWitness.Code n (k+1) → Code n k

def Code.Params : Code n k → Type
  | .minimum _ => Unit
  | .generalized _ body => body.Params

def Code.read (v : Fin n → Common.Ty) (env : Fin k → Computation) :
    (z : Code n k) → z.Params → Computation
  | .minimum z, _ => z.read v env
  | .generalized rhs body, p => body.read rhs v env (PolyLet.useEnvironment env) p

def Code.Holds (v : Fin n → Common.Ty) (env : Fin k → Computation) :
    (z : Code n k) → z.Params → Prop
  | .minimum z, _ => z.Holds v env
  | .generalized rhs body, p =>
    rhs.Holds v (argumentEnv leastComputation env) ∧ body.Holds rhs v env (PolyLet.useEnvironment env) p

structure Packet (table : List (SymbolicCenter.Ref n)) (k : Nat) (t : Resolved 1) where
  code : Code n k
  scope_ok : bounded k t = true
  exact : ∀ v env out, Typing (SymbolicTyping.semantics table v) (OpenBody.bindings env) t.embed out ↔
    ∃ p : code.Params, code.Holds v env p ∧ Comp.le Common.model (code.read v env p) out

variable {table : List (SymbolicCenter.Ref n)} {e t body : Resolved 1}

def minimum (p : PolyLet.Packet table k t) : Packet table k t :=
  ⟨.minimum p.code,p.scope_ok,fun v env out =>
    (p.exact v env out).trans ⟨fun h => ⟨(),h⟩,fun ⟨_,h⟩ => h⟩⟩

def generalized (rhs : OpenBody.Packet table (k+1) e)
    (bodyPacket : PolyWitness.Packet rhs (PolyLet.generalizedMask (k := k)) body) :
    Packet table k (.letE (.lam e) body) :=
  ⟨.generalized rhs.code bodyPacket.code,Bool.and_eq_true_iff.mpr ⟨rhs.scope_ok,bodyPacket.scope_ok⟩,by
    intro v cap out
    let S := SymbolicTyping.semantics table v
    let Γ := OpenBody.bindings cap
    let lam : CommonEffectRecursiveSource.Expr 1 := .lam e.embed
    change Typing S Γ (.letE lam body.embed) out ↔ _
    have reduction := C691.ValueLet.pureable_value_has_only_one_semantic_branch S Γ lam body.embed
      rfl (C690.LetComposition.lambda_purifies S Γ e.embed) out
    have rhsModel := (PolyLet.rhs_pure_iff rhs v cap).trans (creation_at_least rhs v cap)
    have bodyModel := bodyPacket.exact v cap (PolyLet.useEnvironment cap) out
    rw [PolyLet.head_uses_capture] at bodyModel
    exact reduction.trans ((and_congr rhsModel bodyModel).trans ⟨
      fun ⟨h,p,hb,lo⟩ => ⟨p,⟨h,hb⟩,lo⟩,fun ⟨p,⟨h,hb⟩,lo⟩ => ⟨h,p,hb,lo⟩⟩)⟩

def compile (table : List (SymbolicCenter.Ref n)) (k : Nat) : (t : Resolved 1) → Option (Packet table k t)
  | .letE (.lam e) b =>
    ((PolyLet.compile table k (.letE (.lam e) b)).map minimum).orElse fun _ => do
      let rhs ← OpenBody.compile table (k+1) e
      let body ← PolyWitness.compile rhs (PolyLet.generalizedMask (k := k)) b
      return generalized rhs body
  | t => (PolyLet.compile table k t).map minimum

end Yulang.I144.C692.PolyReturn
