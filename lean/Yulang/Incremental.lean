import Yulang.PreparedDeclarations

/-! Reuse after partitioning. A step consumes only the interfaces of
its predecessors. Its key must include the definition environment,
the component and those inputs. Code generation is a separate client. -/
namespace Yulang.UnifiedInference.QualifiedExecution.Incremental

variable {K V D : Type} (solve : K → Option V)

/-- No successful entry can contain a rejected inference or a guessed value. -/
structure Entry where
  key : K
  value : V
  valid : solve key = some value

variable [DecidableEq K]

def reuse (old : Option (Entry solve)) (key : K) : Option V :=
  match old with
  | some e => if e.key = key then some e.value else solve key
  | none => solve key

theorem exact (old : Option (Entry solve)) (key : K) :
    reuse solve old key = solve key := by
  cases old with
  | none => rfl
  | some e =>
    simp only [reuse]
    split
    · subst key; exact e.valid.symm
    · rfl

variable (keyOf : D → List V → K)

def batch : List D → List V → Option (List V)
  | [], acc => some acc
  | d :: ds, acc => do
    let v ← solve (keyOf d acc)
    batch ds (v :: acc)

def update (old : D → Option (Entry solve)) : List D → List V → Option (List V)
  | [], acc => some acc
  | d :: ds, acc => do
    let v ← reuse solve (old d) (keyOf d acc)
    update old ds (v :: acc)

theorem update_exact (old : D → Option (Entry solve)) (ds : List D) (acc : List V) :
    update solve keyOf old ds acc = batch solve keyOf ds acc := by
  induction ds generalizing acc with
  | nil => rfl
  | cons d ds ih =>
    simp only [update, batch, exact]
    cases solve (keyOf d acc) <;> simp [ih]

/-- With the same interface, a changed producer does not invalidate
the remaining consumers. This says nothing about the producer's code. -/
theorem cut (old : D → Option (Entry solve)) (x y : D) (ds : List D) (acc : List V)
    (same : solve (keyOf x acc) = solve (keyOf y acc)) :
    update solve keyOf old (x :: ds) acc = batch solve keyOf (y :: ds) acc := by
  rw [update_exact, batch, batch, same]

open DictionaryParameters
open FieldInference (Layout shapes)
open OperationalTyping (Env)
open RecursiveExecution (Ctx)
open OperationPackets (Protocol)
open PartialEvaluation (Result)
open InfiniteOperationalCorrespondence (CoreComp)

variable {n : Nat} {Key Atom α : Type}
    (δ : Decls n Key Atom) (p : Protocol Key Atom α) [DecidableEq Key]

/-- Generate the client afresh even on a cache hit. The source projection
is a parameter. Its correspondence to the Rust lowering is not assumed. -/
theorem sound (old : D → Option (Entry solve)) (ds : List D)
    (client : List V → Source n Key Atom) (Γ : List Layout) (ctx : Ctx n Key (Nat ⊕ α))
    (out : Artifact δ Γ α) (σ : Assignment n Key α) (c : CoreComp n Key)
    (env : Env (Result n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : ValidDecls δ)
    (ok : (update solve keyOf old ds []).bind (fun vs => infer δ p Γ ctx (client vs)) = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    ∃ vs, batch solve keyOf ds [] = some vs ∧ infer δ p Γ ctx (client vs) = some out ∧
      ∀ g, Reachable δ σ (client vs).requires g → Resolved δ σ g := by
  rw [update_exact] at ok
  obtain ⟨vs, h, accepted⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨safe, resolved, _⟩ := QualifiedExecution.sound δ p Γ ctx _ out σ c env depth valid accepted typed inputs
  exact ⟨safe, vs, h, accepted, resolved⟩

end Yulang.UnifiedInference.QualifiedExecution.Incremental
