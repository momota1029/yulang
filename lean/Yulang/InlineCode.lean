import Yulang.Incremental
import Yulang.InlineTree

/-! Reuse append instructions, never rendered strings. A local denotes a
positive cell number relative to the start of the subtree, including its
children. The embedding and the final client remain current. -/
namespace Yulang.UnifiedInference.QualifiedExecution.InlineTree.Code

abbrev Arg := String ⊕ Nat
abbrev Chunk := List (Arg × Arg) × Arg

def rename (f : Nat → Nat) (c : Chunk) : Chunk :=
  let arg := Sum.map (id : String → String) f
  (c.1.map (Prod.map arg arg), arg c.2)

def emit (base : Nat) := rename (base + ·)
def save (base : Nat) := rename (· - base)

theorem relocate (old new : Nat) (c : Chunk) :
    emit new (save old (emit old c)) = emit new c := by
  have arg (x : Arg) :
      Sum.map (id : String → String) (· - old)
        (Sum.map (id : String → String) (old + ·) x) = x := by
    cases x <;> simp
  have back : save old (emit old c) = c := by
    obtain ⟨cells, out⟩ := c
    change (_, _) = (_, _)
    apply Prod.ext
    · change List.map _ (List.map _ cells) = cells
      induction cells with
      | nil => rfl
      | cons h t ih =>
        obtain ⟨l, r⟩ := h
        simp only [List.map_cons, Prod.map, arg, ih]
    · exact arg out
  rw [back]

variable {K A : Type} [DecidableEq K] (lower : K → Option Chunk)

structure Saved where
  entry : Incremental.Entry lower
  base : Nat

def replay (old : Option (Saved lower)) (k : K) (atCell : Nat) : Option Chunk :=
  match old with
  | some prev =>
    if prev.entry.key = k then
      some (emit atCell (save prev.base (emit prev.base prev.entry.value)))
    else (lower k).map (emit atCell)
  | none => (lower k).map (emit atCell)

theorem replay_exact (old : Option (Saved lower)) (k : K) (atCell : Nat) :
    replay lower old k atCell = (lower k).map (emit atCell) := by
  cases old with
  | none => rfl
  | some prev =>
    simp only [replay]
    split
    · subst k; rw [prev.entry.valid, relocate]; rfl
    · rfl

/- The current traversal supplies the key and base, including the layout
of both child results for a join. A miss can fall back to ordinary lowering.
The proof uses no commutation or idempotence of rendering. -/
variable (current : A → Nat → K × Nat) (cache : A → Option (Saved lower))

def build (step : A → K → Nat → Option Chunk) : List A → Nat → Option (List Chunk)
  | [], _ => some []
  | a :: rest, next => do
    let (k, base) := current a next
    let c ← step a k base
    return c :: (← build step rest (next + c.1.length))

theorem image_exact (t : Tree A) (join : A) (start : Nat) :
    build current (fun a => replay lower (cache a)) (leaves (plan join t)) start =
    build current (fun _ k b => (lower k).map (emit b)) (leaves (plan join t)) start := by
  have eq : (fun a => replay lower (cache a)) =
      (fun (_ : A) k b => (lower k).map (emit b)) :=
    funext fun a => funext fun k => funext fun b => replay_exact lower (cache a) k b
  rw [eq]

open DictionaryParameters

theorem sound {n : Nat} {Key Atom α : Type} [DecidableEq Key]
    (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (t : Tree A) (join : A) (start : Nat)
    (client : List Chunk → Source n Key Atom)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (out : Artifact δ Γ α) (σ : Assignment n Key α) (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ)
    (ok : (build current (fun a => replay lower (cache a)) (leaves (plan join t)) start).bind
      (fun bs => infer δ p Γ ctx (client bs)) = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    ∃ bs, build current (fun _ k b => (lower k).map (emit b)) (leaves (plan join t)) start = some bs ∧
      infer δ p Γ ctx (client bs) = some out ∧
      ∀ g, Reachable δ σ (client bs).requires g → Resolved δ σ g := by
  rw [image_exact] at ok
  obtain ⟨bs, hb, h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨safe, resolved, _⟩ := QualifiedExecution.sound δ p Γ ctx _ out σ c env depth valid h typed inputs
  exact ⟨safe, bs, hb, h, resolved⟩

end Yulang.UnifiedInference.QualifiedExecution.InlineTree.Code
