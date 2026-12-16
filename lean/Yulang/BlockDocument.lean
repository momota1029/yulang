import Yulang.InlineTree

/-! A block quotation uses the format's block projection even when there
is no paragraph from which to learn the element type. The collector
receives the entire ordered list, never the individual computations. -/
namespace Yulang.UnifiedInference.QualifiedExecution.InlineTree.BlockDocument

open DictionaryParameters
open Roles (Goal Term)
open ReceiverOutputs (Registry Projection lookup)

variable {n : Nat} {Key Atom α : Type} {A B : Type}

def draw [Monad m] (paragraph : A → m B) (collect : List B → m B)
    (xs : List A) : m B := do
  match xs with
  | [x] => paragraph x
  | _ => collect (← xs.mapM paragraph)

theorem ordered (paragraph : A → B) (collect : List B → B) (xs : List A) :
    draw (m := Id) paragraph collect xs =
      match xs with
      | [x] => paragraph x
      | _ => collect (xs.map paragraph) := by
  unfold draw
  split
  · rfl
  · change collect (Id.run (xs.mapM (m := Id) paragraph)) = _
    simp
    rfl

/-- Any split of a non-singleton document preserves the sequencing of
paragraph effects. Neither half runs the final collector on its own. -/
theorem draw_split [Monad m] [LawfulMonad m] (paragraph : A → m B)
    (collect : List B → m B) (left right : List A) (h : (left ++ right).length ≠ 1) :
    draw paragraph collect (left ++ right) = (do
      let l ← left.mapM paragraph
      let r ← right.mapM paragraph
      collect (l ++ r)) := by
  unfold draw
  split
  · rename_i _ eq
    exact False.elim (h (by rw [eq]; rfl))
  · simp [bind_assoc]

structure Format where
  receiver : Term
  role : Nat
  projection : Projection
  blocks : Nat

variable (f : Format) (block : Term)

def collector : Goal := ⟨f.role, [f.receiver, .app f.blocks [block]]⟩

theorem collector_injective (other : Term) :
    collector f block = collector f other ↔ block = other := by simp [collector]

/-- Each paragraph contains its own inline requirements, if any,
followed by its final block request. Keep occurrence order. -/
structure Paragraph where
  before : List Goal
  input : Term

def requirements (xs : List Paragraph) : List Goal :=
  xs.flatMap (fun x => x.before ++ [⟨f.role,[f.receiver,x.input]⟩]) ++
    if xs.length = 1 then [] else [collector f block]

theorem requirements_exact (xs : List Paragraph) (g : Goal) :
    g ∈ requirements f block xs ↔
      (∃ x ∈ xs, g ∈ x.before ∨ g = ⟨f.role,[f.receiver,x.input]⟩) ∨
      (xs.length ≠ 1 ∧ g = collector f block) := by
  by_cases h : xs.length = 1 <;> simp [requirements,h]

variable (r : Registry) (δ : Decls n Key Atom) [DecidableEq Key]
    (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (xs : List Paragraph) (body : RecursiveExecution.Program n Key Atom)

def infer : Option (Artifact δ Γ α) :=
  match lookup r δ f.projection f.receiver with
  | none => none
  | some output => QualifiedExecution.infer δ p Γ ctx ⟨requirements f output xs, body⟩

theorem sound (out : Artifact δ Γ α) (σ : Assignment n Key α)
    (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ) (ok : infer f r δ p Γ ctx xs body = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    ∃ output, lookup r δ f.projection f.receiver = some output ∧
      (∀ x ∈ xs, Resolved δ σ ((Roles.Goal.mk f.role [f.receiver,x.input]).subst σ.nominal)) ∧
      (xs.length ≠ 1 → Resolved δ σ ((collector f output).subst σ.nominal)) := by
  unfold infer at ok
  cases found : lookup r δ f.projection f.receiver with
  | none => simp [found] at ok
  | some output =>
    rw [found] at ok
    obtain ⟨safe,solved,_⟩ := QualifiedExecution.sound δ p Γ ctx
      ⟨requirements f output xs, body⟩ out σ c env depth valid ok typed inputs
    refine ⟨safe,output,rfl,fun x h => solved _ (.root _
      ((requirements_exact f output xs _).mpr (.inl ⟨x,h,.inr rfl⟩))), ?_⟩
    exact fun h => solved _ (.root _ ((requirements_exact f output xs _).mpr (.inr ⟨h,rfl⟩)))

end Yulang.UnifiedInference.QualifiedExecution.InlineTree.BlockDocument
