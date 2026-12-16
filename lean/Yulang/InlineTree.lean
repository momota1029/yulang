import Yulang.ReceiverOutputs
import Yulang.ListView

/-! Balanced inline rendering. The input tree and the postorder
schedule are distinct. Each join receives both rendered children. -/
namespace Yulang.UnifiedInference.QualifiedExecution.InlineTree

open DictionaryParameters
open Roles (Term Goal)

inductive Tree (A : Type) where
  | empty
  | leaf (item : A)
  | branch (left right : Tree A)

variable {A B : Type}

def leaves : Tree A → List A
  | .empty => []
  | .leaf x => [x]
  | .branch l r => leaves l ++ leaves r

def balance (xs : List A) : Tree A :=
  match xs with
  | [] => .empty
  | [x] => .leaf x
  | a :: b :: rest =>
    let xs := a :: b :: rest
    let half := ListView.half.cut xs.length
    .branch (balance (xs.take half)) (balance (xs.drop half))
termination_by xs.length
decreasing_by all_goals simp [ListView.half] <;> omega

theorem leaves_balance (xs : List A) : leaves (balance xs) = xs := by
  induction xs using balance.induct with
  | case1 | case2 => rw [balance]; rfl
  | case3 a b xs _ _ l r =>
    rw [balance, leaves, l, r, List.take_append_drop]

def branches : Tree A → Nat
  | .empty | .leaf _ => 0
  | .branch l r => branches l + branches r + 1

theorem branches_balance (xs : List A) :
    branches (balance xs) = xs.length - 1 := by
  induction xs using balance.induct with
  | case1 | case2 => rw [balance]; rfl
  | case3 a b xs ys half l r =>
    rw [balance, branches, l, r]
    simp [half, ys, ListView.half]
    omega

/-- Name each branch operation after both subplans. An authored element
is still a single leaf, even if its payload contains a document. -/
def plan (join : A) : Tree A → Tree A
  | .empty => .empty
  | .leaf x => .leaf x
  | .branch l r => .branch (.branch (plan join l) (plan join r)) (.leaf join)

theorem plan_length (join : A) (t : Tree A) :
    (leaves (plan join t)).length = (leaves t).length + branches t := by
  induction t with
  | empty | leaf => rfl
  | branch l r hl hr =>
    simp only [plan, leaves, List.length_append, List.length_singleton, hl, hr, branches]
    omega

theorem plan_mem (join x : A) (t : Tree A) :
    x ∈ leaves (plan join t) ↔ x ∈ leaves t ∨ (x = join ∧ branches t > 0) := by
  induction t with
  | empty | leaf => simp [plan, leaves, branches]
  | branch l r hl hr =>
    simp only [plan, leaves, List.mem_append, List.mem_singleton, hl, hr, branches]
    grind

/-- Left and right outputs are values by the time combine runs.
The caller supplies the empty case separately. -/
def fold {m : Type → Type} [Monad m] (empty : m B) (one : A → m B)
    (combine : B → B → m B) : Tree A → m B
  | .empty => empty
  | .leaf x => one x
  | .branch l r => do
    let a ← fold empty one combine l
    let b ← fold empty one combine r
    combine a b

/-- Keep at most the first d binary levels in a group. Each slot
suspends the entire subtree below it, including an early leaf. -/
def groupTop : Nat → Tree A → Tree (Tree A)
  | 0, t => .leaf t
  | d + 1, .branch l r => .branch (groupTop d l) (groupTop d r)
  | _ + 1, t => .leaf t

theorem group_slots (d : Nat) (t : Tree A) :
    (leaves (groupTop d t)).length ≤ 2 ^ d := by
  induction d generalizing t with
  | zero => simp [groupTop, leaves]
  | succ d ih =>
    cases t with
    | branch l r =>
      simp only [groupTop, leaves, List.length_append, Nat.pow_succ]
      have := ih l
      have := ih r
      omega
    | empty | leaf =>
      simp only [groupTop, leaves, List.length_singleton]
      exact Nat.one_le_pow _ _ (by decide)

/-- Execute a slot when reached. In particular a join in the left child
can run or abort before the first slot on the right is entered. -/
def groupedFold {m : Type → Type} [Monad m] (empty : m B) (one : A → m B)
    (combine : B → B → m B) : List Nat → Tree A → m B
  | [], t => fold empty one combine t
  | d :: ds, t =>
    fold empty (groupedFold empty one combine ds) combine (groupTop d t)

theorem groupedFold_exact {m : Type → Type} [Monad m] (empty : m B) (one : A → m B)
    (combine : B → B → m B) (levels : List Nat) (t : Tree A) :
    groupedFold empty one combine levels t = fold empty one combine t := by
  induction levels generalizing t with
  | nil => rfl
  | cons d ds ih =>
    rw [groupedFold, funext ih]
    induction d generalizing t with
    | zero => rfl
    | succ d step =>
      cases t with
      | empty | leaf => rfl
      | branch l r => simp only [groupTop, fold, step]

section
variable {m : Type → Type} [Monad m] (make : A → m B) (draw : B → m Unit)

/-- Make and draw one leaf before entering the next. The observer may
accumulate output or interrupt evaluation. -/
def visit : Tree A → m Unit
  | .empty => pure ()
  | .leaf x => make x >>= draw
  | .branch l r => visit l >>= fun _ => visit r

def sequence (xs : List A) : m Unit :=
  xs.foldr (fun x rest => (make x >>= draw) >>= fun _ => rest) (pure ())

variable [LawfulMonad m]

private theorem sequence_append (xs ys : List A) :
    sequence make draw (xs ++ ys) =
      (sequence make draw xs >>= fun _ => sequence make draw ys) := by
  induction xs with
  | nil => simp [sequence]
  | cons x xs ih =>
    unfold sequence at *
    simp only [List.cons_append, List.foldr_cons, ih]
    simp only [bind_assoc]

theorem visit_leaves (t : Tree A) : visit make draw t = sequence make draw (leaves t) := by
  induction t with
  | empty => rfl
  | leaf x => simp [visit, sequence, leaves]
  | branch l r hl hr => rw [leaves, sequence_append, visit, hl, hr]

/-- Joining is observable, so only compare the traversal with its
postorder schedule, never with a reassociated tree. -/
def render (join : A) :=
  fold (pure ()) (fun x => make x >>= draw) (fun _ _ => make join >>= draw)

theorem render_order (join : A) (t : Tree A) :
    render make draw join t = sequence make draw (leaves (plan join t)) := by
  rw [← visit_leaves]
  induction t with
  | empty | leaf => rfl
  | branch l r hl hr =>
    unfold render at *
    simp only [fold, hl, hr, plan, visit, bind_assoc]
end

variable {n : Nat} {Key Atom α : Type}

open RowInference (RowExpr)
open RecursiveRows (algebra)

structure Item (n : Nat) (Key α : Type) where
  role : Nat
  element : Term
  embedding : RowExpr Key (Fin n) α

variable (format : Term) (σ : Assignment n Key α)

def request (x : Item n Key α) : Goal := ⟨x.role, [format, x.element]⟩

/-- Generate before instantiation. Method slots are keyed by the open
goal. The outer slots retain the embedding's protections and handlers. -/
def row : Tree (Item n Key α) → RowExpr Key (Fin n) (Goal ⊕ α)
  | .empty => .empty
  | .leaf x => .union (x.embedding.subst fun v => .var (.inr v))
      (.var (.inl (request format x)))
  | .branch l r => .union (row l) (row r)

def rows : Goal ⊕ α → (algebra n Key).Row
  | .inl g => σ.row (g.subst σ.nominal)
  | .inr v => (σ.outer v).2

theorem row_exact (t : Tree (Item n Key α)) (o : Directed.Occurrence n Key) :
    (row format t).eval (algebra n Key) (rows σ) o ↔ ∃ x ∈ leaves t,
      x.embedding.eval (algebra n Key) (fun v => (σ.outer v).2) o ∨
      σ.row ((request format x).subst σ.nominal) o := by
  induction t with
  | empty => simp [row, leaves, RowExpr.eval, algebra]
  | leaf x =>
    simp only [row, leaves, RowExpr.eval, List.mem_singleton, exists_eq_left]
    rw [RowExpr.eval_subst]
    rfl
  | branch l r hl hr =>
    change (_ ∨ _) ↔ _
    simp only [hl, hr, leaves, List.mem_append]
    grind

def source (xs : List (Item n Key α)) (body : RecursiveExecution.Program n Key Atom) :
    Source n Key Atom := ⟨xs.map (request format), body⟩

variable (r : ReceiverOutputs.Registry) (δ : Decls n Key Atom)
    (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (xs : List (Item n Key α)) (body : RecursiveExecution.Program n Key Atom)

/-- In this encoding a join receives a nominal pair of outputs and
has no embedding to evaluate. A singleton never requires the join. -/
def joinItem (op : Nat) (pair : Term) : Item n Key α := ⟨op, pair, .empty⟩

def schedule (join : Item n Key α) (xs : List (Item n Key α)) :=
  leaves (plan join (balance xs))

theorem schedule_mem (join x : Item n Key α) :
    x ∈ schedule join xs ↔ x ∈ xs ∨ (x = join ∧ 1 < xs.length) := by
  unfold schedule
  rw [plan_mem, leaves_balance, branches_balance, show xs.length - 1 > 0 ↔ 1 < xs.length by omega]

theorem schedule_size (join : Item n Key α) :
    (schedule join xs).length = xs.length + (xs.length - 1) := by
  unfold schedule
  rw [plan_length, leaves_balance, branches_balance]

theorem row_plan (op : Nat) (pair : Term) (o : Directed.Occurrence n Key) :
    (row format (plan (joinItem op pair) (balance xs))).eval (algebra n Key) (rows σ) o ↔
      ((row format (balance xs)).eval (algebra n Key) (rows σ) o ∨
        (1 < xs.length ∧ σ.row ((request format (joinItem (n := n) (Key := Key)
          (α := α) op pair)).subst σ.nominal) o)) := by
  rw [row_exact, row_exact, leaves_balance]
  simp only [plan_mem, leaves_balance, branches_balance]
  constructor
  · rintro ⟨x, mem | ⟨rfl, h⟩, row⟩
    · exact .inl ⟨x, mem, row⟩
    · exact .inr ⟨by omega, row.resolve_left (by simp [joinItem, RowExpr.eval, algebra])⟩
  · rintro (⟨x, mem, row⟩ | ⟨h, row⟩)
    · exact ⟨x, .inl mem, row⟩
    · exact ⟨_, .inr ⟨rfl, by omega⟩, .inr row⟩

/-- The recursive client is supplied separately. The row here describes
the sequence before any enclosing handler, not an arbitrary client body. -/
theorem sound [DecidableEq Key] (op : Nat) (pair : Term)
    (a : ReceiverOutputs.Projection)
    (proj : ∀ x ∈ schedule (joinItem op pair) xs, r.projection x.role = some a)
    (out : Artifact δ Γ α) (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ)
    (ok : ReceiverOutputs.infer r δ p Γ ctx
      (source format (schedule (joinItem op pair) xs) body) = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ x ∈ schedule (joinItem op pair) xs, let g := (request format x).subst σ.nominal
      ReceiverOutputs.lookup r δ a (format.subst σ.nominal) = some (σ.output g) ∧
      ∃ i, Roles.candidates (scope δ σ).cores g = [i] ∧ effects δ σ i g = σ.row g) ∧
    ∀ o, (row format (plan (joinItem op pair) (balance xs))).eval (algebra n Key) (rows σ) o ↔
      ∃ x ∈ schedule (joinItem op pair) xs,
      x.embedding.eval (algebra n Key) (fun v => (σ.outer v).2) o ∨
      σ.row ((request format x).subst σ.nominal) o := by
  obtain ⟨safe, _, projections⟩ :=
    ReceiverOutputs.sound r δ p Γ ctx _ out σ c env depth valid ok typed inputs
  refine ⟨safe, ?_, fun o => row_exact _ _ _ o⟩
  intro x mem
  have root : Reachable δ σ (source format (schedule (joinItem op pair) xs) body).requires
      ((request format x).subst σ.nominal) :=
    .root _ (List.mem_map_of_mem mem)
  obtain ⟨f, _, args, _, eq⟩ := projections _ root a (proj x mem)
  constructor
  · simp [request, Roles.Goal.subst, Roles.substArgs] at args
    rw [args.1]
    exact eq
  · unfold ReceiverOutputs.infer at ok
    split at ok
    · exact (resolved_at δ p Γ ctx _ out σ c valid ok typed _ root).2.2.2
    · contradiction

end Yulang.UnifiedInference.QualifiedExecution.InlineTree
