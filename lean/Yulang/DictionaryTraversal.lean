import Yulang.QualifiedExecution

/-! §6. A strict binary method may use two distinct direct prerequisites.
Keep the unvisited right operand, then the actual left value. No associativity,
commutativity or common representation of dictionary inputs is needed. -/
namespace Yulang.UnifiedInference.QualifiedExecution.Traversal

open Roles (Goal)
open DictionaryParameters

variable {V : Type}

inductive Plan (V : Type) where
  | leaf (goal : Goal) (value : V)
  | delegate (goal : Goal) (child : Plan V)
  | pair (goal : Goal) (op : V → V → V) (left right : Plan V)

def Plan.head : Plan V → Goal
  | .leaf g _ | .delegate g _ | .pair g .. => g

def eval : Plan V → V
  | .leaf _ v => v
  | .delegate _ c => eval c
  | .pair _ op l r => op (eval l) (eval r)

inductive Frame (V : Type) where
  | right (op : V → V → V) (r : Plan V)
  | apply (op : V → V → V) (l : V)

abbrev State (V : Type) := (Plan V ⊕ V) × List (Frame V)

def step : State V → State V
  | (.inl (.leaf _ v), s) => (.inr v, s)
  | (.inl (.delegate _ c), s) => (.inl c, s)
  | (.inl (.pair _ op l r), s) => (.inl l, .right op r :: s)
  | (.inr l, .right op r :: s) => (.inl r, .apply op l :: s)
  | (.inr r, .apply op l :: s) => (.inr (op l r), s)
  | (.inr v, []) => (.inr v, [])

def advance : Nat → State V → State V
  | 0, s => s
  | k+1, s => advance k (step s)

def pairs : Plan V → Nat
  | .leaf .. => 0
  | .delegate _ c => pairs c
  | .pair _ _ l r => pairs l + pairs r + 1

def forwards : Plan V → Nat
  | .leaf .. => 0
  | .delegate _ c => forwards c + 1
  | .pair _ _ l r => forwards l + forwards r

def cost (t : Plan V) := 4 * pairs t + forwards t + 1

private theorem append (i j : Nat) (s : State V) :
    advance (i+j) s = advance j (advance i s) := by
  induction i generalizing s with
  | zero => simp [advance]
  | succ i ih => rw [Nat.succ_add, advance, ih]; rfl

theorem exact_steps (t : Plan V) (s : List (Frame V)) :
    advance (cost t) (.inl t, s) = (.inr (eval t), s) := by
  induction t generalizing s with
  | leaf => rfl
  | delegate g c ih =>
    rw [show cost (.delegate g c) = cost c + 1 by simp [cost, pairs, forwards, Nat.add_assoc]]
    rw [advance, step, ih, eval]
  | pair g op l r il ir =>
    rw [show cost (.pair g op l r) = (cost l + (cost r + 1 + 1)) + 1 by
      simp only [cost, pairs, forwards]; omega]
    rw [advance, step, append, il, advance, step, append (cost r) 1, ir]
    rfl


variable {n : Nat} {Key Atom α : Type}
variable (δ : Decls n Key Atom) (σ : Assignment n Key α)

def Checked : Plan V → Prop
  | .leaf .. => True
  | .delegate g c => c.head ∈ children δ σ g ∧ Checked c
  | .pair g _ l r => l.head ∈ children δ σ g ∧ r.head ∈ children δ σ g ∧
      Checked l ∧ Checked r

def All (p : Goal → Prop) : Plan V → Prop
  | .leaf g _ => p g
  | .delegate g c => p g ∧ All p c
  | .pair g _ l r => p g ∧ All p l ∧ All p r

/-- Only the root requires a fresh query. The guards identify actual
edges in the selected declaration, even for repeated or projected goals. -/
theorem sound [DecidableEq Key] (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α)
    (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c)
    (t : Plan V) (links : Checked δ σ t) (root : Reachable δ σ src.requires t.head) :
    All (Resolved δ σ) t ∧
      advance (cost t) (.inl t, []) = (.inr (eval t), []) := by
  refine ⟨?_, exact_steps t []⟩
  have ready := resolved_at δ p Γ ctx src out σ c valid ok typed
  induction t with
  | leaf g _ => exact ready g root
  | delegate g c ih => exact ⟨ready g root, ih links.2 (.child root links.1)⟩
  | pair g _ l r il ir =>
    obtain ⟨a, b, x, y⟩ := links
    exact ⟨ready g root, il x (.child root a), ir y (.child root b)⟩

end Yulang.UnifiedInference.QualifiedExecution.Traversal
