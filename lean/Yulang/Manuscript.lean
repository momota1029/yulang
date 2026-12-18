import Yulang.InlineTree

/-! A script can request the same suspended manuscript repeatedly. Only
rendering contributes traversal steps. The tree is the elaborated schedule
(including joins and block conversions), not the source paragraph tree. -/
namespace Yulang.UnifiedInference.QualifiedExecution.Manuscript
open InlineTree DictionaryParameters
open Roles (Term)
open RecursiveRows (algebra)

inductive Action where
  | get
  | draw (format : Term)

def formats (actions : List Action) : List Term :=
  actions.filterMap fun
    | .get => none
    | .draw f => some f

variable {A : Type} {n : Nat} {Key Atom α : Type}

def trace (doc : Tree A) (actions : List Action) : List (Term × A) :=
  (formats actions).flatMap fun f => (leaves doc).map (Prod.mk f)

/-- The handler substitutes the suspended child schedule at each use.
No shared result is introduced when two uses name the same child. -/
def embed {ι : Type} (child : ι → Tree A) : Tree (A ⊕ ι) → Tree A
  | .empty => .empty
  | .leaf (.inl x) => .leaf x
  | .leaf (.inr i) => child i
  | .branch l r => .branch (embed child l) (embed child r)

theorem embed_order {ι : Type} (child : ι → Tree A) (book : Tree (A ⊕ ι)) :
    leaves (embed child book) =
      (leaves book).flatMap (Sum.elim (fun x => [x]) (fun i => leaves (child i))) := by
  induction book with
  | empty => rfl
  | leaf x => cases x <;> simp [leaves, embed]
  | branch l r left right => simp [leaves, embed, left, right]

theorem embed_trace {ι : Type} (child : ι → Tree A) (book : Tree (A ⊕ ι))
    (actions : List Action) :
    trace (embed child book) actions =
      (formats actions).flatMap fun f =>
        (leaves book).flatMap (Sum.elim (fun x => [(f, x)])
          (fun i => (leaves (child i)).map (Prod.mk f))) := by
  simp only [trace, embed_order, List.map_flatMap]
  apply congrArg (List.flatMap · (formats actions))
  funext f
  apply congrArg (List.flatMap · (leaves book))
  funext x
  cases x <;> rfl

theorem get (doc : Tree A) (rest : List Action) :
    trace doc (.get :: rest) = trace doc rest := rfl

theorem draw (doc : Tree A) (f : Term) (rest : List Action) :
    trace doc (.draw f :: rest) = (leaves doc).map (Prod.mk f) ++ trace doc rest := rfl

theorem occurs (doc : Tree A) (actions : List Action) (f : Term) (x : A) :
    (f, x) ∈ trace doc actions ↔ .draw f ∈ actions ∧ x ∈ leaves doc := by
  induction actions with
  | nil => simp [trace, formats]
  | cons a rest ih =>
    cases a with
    | get => simp [get, ih]
    | draw g => simp [draw, ih, or_and_right]; grind

variable (doc : Tree (Item n Key α)) (actions : List Action)

def client (body : RecursiveExecution.Program n Key Atom) : Source n Key Atom :=
  ⟨(trace doc actions).map fun step => request step.1 step.2, body⟩

/-- Rows before enclosing handlers, indexed by format. The recursive
program is supplied separately. No Rust elaboration theorem is assumed. -/
theorem sound [DecidableEq Key] (δ : Decls n Key Atom)
    (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (body : RecursiveExecution.Program n Key Atom) (out : Artifact δ Γ α)
    (σ : Assignment n Key α) (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ)
    (ok : infer δ p Γ ctx (client doc actions body) = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ f x, (f, x) ∈ trace doc actions → Resolved δ σ ((request f x).subst σ.nominal)) ∧
    ∀ f o, (.draw f ∈ actions ∧ (row f doc).eval (algebra n Key) (rows σ) o) ↔
      ∃ x, (f, x) ∈ trace doc actions ∧
        (x.embedding.eval (algebra n Key) (fun v => (σ.outer v).2) o ∨
          σ.row ((request f x).subst σ.nominal) o) := by
  obtain ⟨safe, resolved, _⟩ :=
    QualifiedExecution.sound δ p Γ ctx _ out σ c env depth valid ok typed inputs
  refine ⟨safe, ?_, ?_⟩
  · intro f x mem
    apply resolved
    exact .root _ (List.mem_map.mpr ⟨(f, x), mem, rfl⟩)
  · intro f o
    simp only [row_exact, occurs, and_assoc]
    exact ⟨fun ⟨h, x, hx⟩ => ⟨x, h, hx⟩, fun ⟨x, h, hx⟩ => ⟨h, x, hx⟩⟩

end Yulang.UnifiedInference.QualifiedExecution.Manuscript
