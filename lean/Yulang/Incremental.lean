import Yulang.PreparedDeclarations

/-! Reuse after partitioning. A step consumes only the interfaces of
its predecessors. Its key must include the definition environment,
the component and those inputs. Code generation is a separate client. -/
namespace Yulang.UnifiedInference.QualifiedExecution.Incremental

variable {K V D : Type} (solve : K → Option V)

/-- A file scope uses the ordered binding headers, including empty slots.
The lookup can depend on the lexical position and prebound names. -/
theorem lookup_body_edit {H B Q A : Type}
    (resolve : List H → Q → A) (q : Q) (before after : List (H × B))
    (header : H) (x y : B) :
    resolve ((before ++ (header, x) :: after).map Prod.fst) q =
      resolve ((before ++ (header, y) :: after).map Prod.fst) q := by
  simp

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

/-! Two code generation passes. Symbolic objects can survive changes to
the set of reachable roots. Resolve addresses and demands in the current
revision before consulting the cache of specialized bodies. -/
namespace Code

variable {S L P B : Type} [DecidableEq S] [DecidableEq P]
    (lower : S → Option L) (link : List L → Option (List P))
    (emit : P → Option B)
    (objects : S → Option (Entry lower)) (bodies : P → Option (Entry emit))

def build (source : List S) : Option (List B) := do
  let ir ← source.mapM lower
  let relocated ← link ir
  relocated.mapM emit

def edit (source : List S) : Option (List B) := do
  let ir ← source.mapM (fun s => reuse lower (objects s) s)
  let relocated ← link ir
  relocated.mapM (fun p => reuse emit (bodies p) p)

theorem image_exact (source : List S) :
    edit lower link emit objects bodies source = build lower link emit source := by
  have h₁ : (fun s => reuse lower (objects s) s) = lower :=
    funext (fun s => Incremental.exact lower (objects s) s)
  have h₂ : (fun p => reuse emit (bodies p) p) = emit :=
    funext (fun p => Incremental.exact emit (bodies p) p)
  unfold edit build
  rw [h₁, h₂]

/-- Combine the two passes with the previous incremental inference
result. The client consumes this revision's image. No equivalence
between the VM and the core interpreter is postulated. -/
theorem sound (old : D → Option (Entry solve)) (ds : List D)
    (source : List V → List S) (client : List V → List B → Source n Key Atom)
    (Γ : List Layout) (ctx : Ctx n Key (Nat ⊕ α))
    (out : Artifact δ Γ α) (σ : Assignment n Key α) (c : CoreComp n Key)
    (env : Env (Result n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : ValidDecls δ)
    (ok : (update solve keyOf old ds []).bind (fun vs =>
      (edit lower link emit objects bodies (source vs)).bind (fun bs =>
        infer δ p Γ ctx (client vs bs))) = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    ∃ vs bs, batch solve keyOf ds [] = some vs ∧
      build lower link emit (source vs) = some bs ∧
      infer δ p Γ ctx (client vs bs) = some out ∧
      ∀ g, Reachable δ σ (client vs bs).requires g → Resolved δ σ g := by
  rw [update_exact] at ok
  obtain ⟨vs, hv, accepted⟩ := Option.bind_eq_some_iff.mp ok
  rw [image_exact] at accepted
  obtain ⟨bs, hb, h⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨safe, resolved, _⟩ := QualifiedExecution.sound δ p Γ ctx _ out σ c env depth valid h typed inputs
  exact ⟨safe, vs, bs, hv, hb, h, resolved⟩

end Code

end Yulang.UnifiedInference.QualifiedExecution.Incremental
