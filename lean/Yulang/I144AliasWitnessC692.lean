import Yulang.I144PolyEtaC692

/-! A generated chain of lexical forwarding aliases, not a list of fixtures.
The original RHS packet and saved capture are shared. An alias introduces
a new binder, but no new choice shared between different occurrences.
Only forwarding a locally generalized slot is recognized. -/
namespace Yulang.I144.C692.AliasWitness
open C691
open C691.ScopeSupport (bounded Agree transport)
open CommonEffectRecursiveSource (Typing Binding)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure)

def forward (s slot : Nat) : Resolved s := .lam (.app (.var (slot+1)) (.var 0))

def aliasMask (mask : Fin k → Bool) : Fin (k+1) → Bool := Fin.cases true mask

inductive Code (n : Nat) : Nat → Type where
  | ordinary : PolyWitness.Code n k → Code n k
  | alias : Code n (k+1) → Code n k

def Code.Params : Code n k → Type
  | .ordinary g => g.Params
  | .alias g => g.Params

def Code.read (rhs : OpenBody.Code n (m+1)) (v : Fin n → Common.Ty) (cap : Fin m → Computation) :
    (g : Code n k) → (env : Fin k → Computation) → g.Params → Computation
  | .ordinary g, env, p => g.read rhs v cap env p
  | .alias g, env, p => g.read rhs v cap (argumentEnv leastComputation env) p

def Code.Holds (rhs : OpenBody.Code n (m+1)) (v : Fin n → Common.Ty) (cap : Fin m → Computation) :
    (g : Code n k) → (env : Fin k → Computation) → g.Params → Prop
  | .ordinary g, env, p => g.Holds rhs v cap env p
  | .alias g, env, p => rhs.Holds v (argumentEnv leastComputation cap) ∧
      g.Holds rhs v cap (argumentEnv leastComputation env) p

structure Packet {table : List (SymbolicCenter.Ref n)} {e : Resolved 1}
    (rhs : OpenBody.Packet table (m+1) e) (mask : Fin k → Bool) (term : Resolved 1) where
  code : Code n k
  scope_ok : bounded k term = true
  exact : ∀ v cap env out, Typing (SymbolicTyping.semantics table v) (PolyBody.binds e cap mask env) term.embed out ↔
    ∃ p : code.Params, code.Holds rhs.code v cap env p ∧ Comp.le Common.model (code.read rhs.code v cap env p) out

variable {table : List (SymbolicCenter.Ref n)} {e t : Resolved 1}
variable {rhs : OpenBody.Packet table (m+1) e} {mask : Fin k → Bool}

def ordinary (p : PolyWitness.Packet rhs mask t) : Packet rhs mask t :=
  ⟨.ordinary p.code,p.scope_ok,p.exact⟩

theorem alias_binds (e : Resolved 1) (cap : Fin m → Computation) (mask : Fin k → Bool)
    (env : Fin k → Computation) :
    PolyBody.binds e cap (aliasMask mask) (argumentEnv leastComputation env) =
      .poly (.lam e.embed) (OpenBody.bindings cap) :: PolyBody.binds e cap mask env := by
  simp [PolyBody.binds,aliasMask,argumentEnv,List.ofFn_succ]
  rfl

def aliasStep (slot : Fin k) (known : mask slot = true) (childPacket : Packet rhs (aliasMask mask) t) :
    Packet rhs mask (.letE (forward 1 slot.val) t) :=
  ⟨.alias childPacket.code, by
    have slotSafe : slot.val+1 < k+1 := Nat.succ_lt_succ slot.isLt
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true slotSafe,decide_eq_true (Nat.zero_lt_succ k)⟩,childPacket.scope_ok⟩,
  by
    intro v cap env out
    let S := SymbolicTyping.semantics table v
    let Γ := PolyBody.binds e cap mask env
    let saved := OpenBody.bindings cap
    let lhs := PolyEta.forward 1 slot.val
    let source : CommonEffectRecursiveSource.Expr 1 := .lam e.embed
    change Typing S Γ (.letE lhs t.embed) out ↔ _
    have hit : Γ[slot.val]? = some (.poly source saved) := PolyBody.poly_lookup e cap mask env slot known
    have existence : (∃ a, Typing S Γ lhs (pure a)) ↔ rhs.code.Holds v (argumentEnv leastComputation cap) := by
      refine (exists_congr fun a => PolyEta.all_typings S saved Γ e.embed slot.val hit (pure a)).trans ?_
      exact (PolyLet.rhs_pure_iff rhs v cap).trans (creation_at_least rhs v cap)
    have envAgree : Agree S k Γ Γ := fun _ _ _ => Iff.rfl
    have transportBody := transport S t (.poly lhs Γ :: Γ) (.poly source saved :: Γ)
      (k+1) childPacket.scope_ok (envAgree.push _ _ (PolyEta.binding_typings S saved Γ e.embed slot.val hit)) out
    have reduced := ValueLet.pureable_value_has_only_one_semantic_branch S Γ lhs t.embed
      rfl (C690.LetComposition.lambda_purifies S Γ _) out
    have child := childPacket.exact v cap (argumentEnv leastComputation env) out
    rw [alias_binds] at child
    exact reduced.trans ((and_congr existence (transportBody.trans child)).trans
      ⟨fun ⟨h,p,ok,le⟩ => ⟨p,⟨h,ok⟩,le⟩,fun ⟨p,⟨h,ok⟩,le⟩ => ⟨h,p,ok,le⟩⟩)⟩

def compile (rhs : OpenBody.Packet table (m+1) e) :
    {k : Nat} → (mask : Fin k → Bool) → (t : Resolved 1) → Option (Packet rhs mask t)
  | k, mask, .letE (.lam (.app (.var (slot+1)) (.var 0))) t =>
    if h : slot < k then
      if known : mask ⟨slot,h⟩ = true then (compile rhs (aliasMask mask) t).map (aliasStep ⟨slot,h⟩ known)
      else (PolyWitness.compile rhs mask (.letE (forward 1 slot) t)).map ordinary
    else (PolyWitness.compile rhs mask (.letE (forward 1 slot) t)).map ordinary
  | _, mask, t => (PolyWitness.compile rhs mask t).map ordinary
termination_by structural _ _ t => t

end Yulang.I144.C692.AliasWitness
