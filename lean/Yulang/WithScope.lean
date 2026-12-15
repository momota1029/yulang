import Yulang.QualifiedExecution

/-! §3.5. Check a proposed order for a nonrecursive group, resolve
lexical references, and pass the resulting block to §6. A name is an
interned natural number. Inside a term the first depth indices remain
de Bruijn binders, the remaining indices encode free names. -/
namespace Yulang.UnifiedInference.QualifiedExecution.WithScope

open FieldInference (Term Layout shapes)
open DictionaryParameters
open OperationalTyping (Env)
open PartialEvaluation (Result)
open InfiniteOperationalCorrespondence (CoreComp)

variable {n : Nat} {Key Atom α : Type}

abbrev Scope := Nat → Option Nat

def push (s : Scope) (name : Nat) (visible : Bool) : Scope :=
  fun x => if visible && x == name then some 0 else (s x).map Nat.succ

theorem private_slot (s : Scope) (name x : Nat) :
    push s name false x = (s x).map Nat.succ := by simp [push]

theorem public_slot (s : Scope) (name : Nat) :
    push s name true name = some 0 := by simp [push]

def resolve (s : Scope) (depth : Nat) : Term n Key Atom → Option (Term n Key Atom)
  | .var i => if i < depth then some (.var i)
      else (s (i - depth)).map fun j => .var (depth + j)
  | .head i => some (.head i)
  | .lit x => some (.lit x)
  | .pair a b => return .pair (← resolve s depth a) (← resolve s depth b)
  | .record o f => return .record o (← resolve s depth f)
  | .field t i => return .field (← resolve s depth t) i
  | .letE x y => return .letE (← resolve s depth x) (← resolve s (depth+1) y)
  | .lam a t => return .lam a (← resolve s (depth+1) t)
  | .app f a => return .app (← resolve s depth f) (← resolve s depth a)
  | .request k a => return .request k (← resolve s depth a)
  | .boundary b a => return .boundary b (← resolve s depth a)
  | .handler k a r op =>
    return .handler k (← resolve s depth a)
      (← resolve s (depth+1) r) (← resolve s (depth+2) op)

theorem free_at (s : Scope) (depth name : Nat) :
    resolve (n := n) (Key := Key) (Atom := Atom) s depth (.var (depth + name)) =
      (s name).map (fun j => .var (depth + j)) := by
  simp [resolve, show ¬ depth + name < depth by omega]

structure Binding (n : Nat) (Key Atom : Type) where
  name : Nat
  exported : Bool
  rhs : Term n Key Atom

def stored : Term n Key Atom → Bool
  | .lit .. | .lam .. => true
  | .pair a b => stored a && stored b
  | .record _ f => stored f
  | _ => false

theorem stored_sound (t : Term n Key Atom) (h : stored t = true) : FieldInference.Stored t := by
  induction t <;> simp [stored] at h
  · exact .lit
  · exact .pair (by apply_assumption; exact h.1) (by apply_assumption; exact h.2)
  · exact .record (by solve_by_elim)
  · exact .lam

/-- Reordering a stored declaration never moves an effect out of a
lambda. The witness applies to the actual resolved right hand side. -/
theorem resolve_stored (s : Scope) (depth : Nat) (t u : Term n Key Atom)
    (value : stored t = true) (found : resolve s depth t = some u) :
    FieldInference.Stored u := by
  induction stored_sound t value generalizing u with
  | lit => simp [resolve] at found; subst u; exact .lit
  | lam =>
    simp [resolve, Option.bind_eq_some_iff] at found
    obtain ⟨_, _, rfl⟩ := found
    exact .lam
  | pair _ _ left right =>
    simp [resolve, Option.bind_eq_some_iff] at found
    simp [stored] at value
    obtain ⟨_, a, _, b, rfl⟩ := found
    exact .pair (left _ value.1 a) (right _ value.2 b)
  | record _ ih =>
    simp [resolve, Option.bind_eq_some_iff] at found
    obtain ⟨_, a, rfl⟩ := found
    exact .record (ih _ value a)

variable (ds : List (Binding n Key Atom))

def strict (i : Fin ds.length) := !stored (ds.get i).rhs

def Ordered (order : List (Fin ds.length)) : Prop :=
  order.Perm (List.finRange ds.length) ∧
  order.filter (strict ds) = (List.finRange ds.length).filter (strict ds)

instance (order : List (Fin ds.length)) : Decidable (Ordered ds order) := by
  unfold Ordered
  infer_instance

def emit (target : Term n Key Atom) (inner outer : Scope) :
    List (Binding n Key Atom) → Option (FieldInference.Program n Key Atom)
  | [] => return .last (← resolve outer 0 target)
  | d :: more =>
    return .bind (← resolve inner 0 d.rhs)
      (← emit target (push inner d.name true) (push outer d.name d.exported) more)

-- Uninitialized locals shadow outer names inside the group only.
def mask (s : Scope) : Scope :=
  fun x => if x ∈ ds.map Binding.name then none else s x

theorem unavailable (s : Scope) (d : Binding n Key Atom) (h : d ∈ ds) :
    mask ds s d.name = none := by
  simp [mask, List.mem_map_of_mem (f := Binding.name) h]

variable (order : List (Fin ds.length)) (outer : Scope) (target : Term n Key Atom)
  (requires : List Roles.Goal)

def lower : Option (Source n Key Atom) := do
  if ¬ Ordered ds order then failure
  let body ← emit target (mask ds outer) outer (order.map ds.get)
  return ⟨requires, .finish body⟩

variable [DecidableEq Key] (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
  (Γ : List Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))

def infer : Option (Artifact δ Γ α) :=
  (lower ds order outer target requires).bind fun src => QualifiedExecution.infer δ p Γ ctx src

theorem sound (out : Artifact δ Γ α) (σ : Assignment n Key α) (c : CoreComp n Key)
    (env : Env (Result n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : ValidDecls δ) (ok : infer ds order outer target requires δ p Γ ctx = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    Ordered ds order ∧ SafePrefix δ p Γ out σ c env depth ∧
    (∀ g, Reachable δ σ requires g → Resolved δ σ g) ∧ RecursiveExecution.LinkedDecls δ.core := by
  obtain ⟨src, found, checked⟩ := Option.bind_eq_some_iff.mp ok
  unfold lower at found
  by_cases h : Ordered ds order
  · simp [h] at found
    obtain ⟨body, _, heq⟩ := Option.bind_eq_some_iff.mp found
    cases Option.some.inj heq
    exact ⟨h, QualifiedExecution.sound δ p Γ ctx _ out σ c env depth valid checked typed inputs⟩
  · simp [h, failure] at found

end Yulang.UnifiedInference.QualifiedExecution.WithScope
