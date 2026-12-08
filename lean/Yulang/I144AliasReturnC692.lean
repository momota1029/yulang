import Yulang.I144AliasWitnessC692

/-! Root packet for the separately compiled forwarding-alias extension. -/
namespace Yulang.I144.C692.AliasReturn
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
  | previous : PolyReturn.Code n k → Code n k
  | generalized : OpenBody.Code n (k+1) → AliasWitness.Code n (k+1) → Code n k

def Code.Params : Code n k → Type
  | .previous p => p.Params
  | .generalized _ body => body.Params

def Code.read (v : Fin n → Common.Ty) (env : Fin k → Computation) :
    (z : Code n k) → z.Params → Computation
  | .previous z, p => z.read v env p
  | .generalized rhs body, p => body.read rhs v env (PolyLet.useEnvironment env) p

def Code.Holds (v : Fin n → Common.Ty) (env : Fin k → Computation) :
    (z : Code n k) → z.Params → Prop
  | .previous z, p => z.Holds v env p
  | .generalized rhs body, p =>
    rhs.Holds v (argumentEnv leastComputation env) ∧ body.Holds rhs v env (PolyLet.useEnvironment env) p

structure Packet (table : List (SymbolicCenter.Ref n)) (k : Nat) (t : Resolved 1) where
  code : Code n k
  scope_ok : bounded k t = true
  exact : ∀ v env out, Typing (SymbolicTyping.semantics table v) (OpenBody.bindings env) t.embed out ↔
    ∃ p : code.Params, code.Holds v env p ∧ Comp.le Common.model (code.read v env p) out

variable {table : List (SymbolicCenter.Ref n)} {e t body : Resolved 1}

def previous (p : PolyReturn.Packet table k t) : Packet table k t :=
  ⟨.previous p.code,p.scope_ok,p.exact⟩

def generalized (rhs : OpenBody.Packet table (k+1) e)
    (bodyPacket : AliasWitness.Packet rhs (PolyLet.generalizedMask (k := k)) body) :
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
    ((PolyReturn.compile table k (.letE (.lam e) b)).map previous).orElse fun _ => do
      let rhs ← OpenBody.compile table (k+1) e
      let body ← AliasWitness.compile rhs (PolyLet.generalizedMask (k := k)) b
      return generalized rhs body
  | t => (PolyReturn.compile table k t).map previous

end Yulang.I144.C692.AliasReturn
