import Yulang.I144PolyCompileC692
import Yulang.I144FormationC692

/-! An ordinary monomorphic environment captures a lambda once. The
generalized body binds its head slot to that closure; every application
has its own argument witness. Pureability and least computation are
separate: the closure does not need a globally least result. -/
namespace Yulang.I144.C692.PolyLet
open C691
open C691.GeneralizedCapture (witness lambda_exact)
open C691.ScopeSupport (bounded)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)

def generalizedMask : Fin (k+1) → Bool := Fin.cases true (fun _ : Fin k => false)
def useEnvironment (cap : Fin k → Computation) : Fin (k+1) → Computation :=
  argumentEnv (pure .bottom) cap

theorem head_uses_capture (e : Resolved 1) (cap : Fin k → Computation) :
    PolyBody.binds e cap generalizedMask (useEnvironment cap) =
      .poly (.lam e.embed) (OpenBody.bindings cap) :: OpenBody.bindings cap := by
  simp [PolyBody.binds,OpenBody.bindings,generalizedMask,useEnvironment,argumentEnv,List.ofFn_succ]

inductive Code (n : Nat) : Nat → Type where
  | ordinary : OpenBody.Code n k → Code n k
  | generalized : OpenBody.Code n (k+1) → PolyBody.Code n (k+1) → Code n k

def Code.read (v : Fin n → Common.Ty) (env : Fin k → Computation) : Code n k → Computation
  | .ordinary p => p.read v env
  | .generalized rhs body => body.read rhs v env (useEnvironment env)

def Code.Holds (v : Fin n → Common.Ty) (env : Fin k → Computation) : Code n k → Prop
  | .ordinary p => p.Holds v env
  | .generalized rhs body =>
    (∃ arg, rhs.Holds v (argumentEnv arg env)) ∧ body.Holds rhs v env (useEnvironment env)

/-- Evidence is carried by the generated plan, not supplied by a caller.
It justifies deciding creation at bottom without re-running compilation. -/
def Code.Formation : Code n k → Prop
  | .ordinary _ => True
  | .generalized rhs _ =>
    ∀ (v : Fin n → Common.Ty) (cap : Fin k → Computation),
      (∃ arg, rhs.Holds v (argumentEnv arg cap)) ↔ rhs.Holds v (argumentEnv leastComputation cap)

structure Packet (table : List (SymbolicCenter.Ref n)) (k : Nat) (t : Resolved 1) where
  code : Code n k
  scope_ok : bounded k t = true
  formation : code.Formation
  exact : ∀ v env out, Typing (SymbolicTyping.semantics table v) (OpenBody.bindings env) t.embed out ↔
    code.Holds v env ∧ Comp.le Common.model (code.read v env) out

variable {table : List (SymbolicCenter.Ref n)} {e body t : Resolved 1}

def ordinary (p : OpenBody.Packet table k t) : Packet table k t :=
  ⟨.ordinary p.code,p.scope_ok,trivial,p.exact⟩

theorem rhs_pure_iff (rhs : OpenBody.Packet table (k+1) e) (v : Fin n → Common.Ty)
    (cap : Fin k → Computation) :
    (∃ value, Typing (SymbolicTyping.semantics table v) (OpenBody.bindings cap) (.lam e.embed) (pure value)) ↔
      ∃ arg, witness rhs v cap arg := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨arg,valid,_⟩ := (lambda_exact rhs v cap _).mp h
    exact ⟨arg,valid⟩
  · rintro ⟨arg,valid⟩
    exact ⟨_,(lambda_exact rhs v cap _).mpr ⟨arg,valid,comp_refl _⟩⟩

def generalized (rhs : OpenBody.Packet table (k+1) e)
    (bodyPacket : PolyBody.Packet rhs (generalizedMask (k := k)) body) :
    Packet table k (.letE (.lam e) body) :=
  ⟨.generalized rhs.code bodyPacket.code,
    Bool.and_eq_true_iff.mpr ⟨rhs.scope_ok,bodyPacket.scope_ok⟩,creation_at_least rhs,by
    intro v cap out
    let S := SymbolicTyping.semantics table v
    let Γ := OpenBody.bindings cap
    let lam : CommonEffectRecursiveSource.Expr 1 := .lam e.embed
    change Typing S Γ (.letE lam body.embed) out ↔ _
    have reduction := C691.ValueLet.pureable_value_has_only_one_semantic_branch S Γ lam body.embed
      rfl (C690.LetComposition.lambda_purifies S Γ e.embed) out
    have rhsModel := rhs_pure_iff rhs v cap
    have bodyModel := bodyPacket.exact v cap (useEnvironment cap) out
    rw [head_uses_capture] at bodyModel
    refine reduction.trans ?_
    exact (and_congr rhsModel bodyModel).trans and_assoc.symm⟩

/-- The choice is based only on constructor rules and source scopes.
If the generalized body cannot be compiled, the ordinary proven path
may still apply; neither failure is converted into a negative result. -/
def compile (table : List (SymbolicCenter.Ref n)) (k : Nat) :
    (t : Resolved 1) → Option (Packet table k t)
  | .letE (.lam e) body =>
    let tryGeneral := do
      let p ← OpenBody.compile table (k+1) e
      let q ← PolyBody.compile p (generalizedMask (k := k)) body
      some (generalized p q)
    tryGeneral.orElse (fun _ => (OpenBody.compile table k (.letE (.lam e) body)).map ordinary)
  | t => (OpenBody.compile table k t).map ordinary

end Yulang.I144.C692.PolyLet
