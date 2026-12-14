import Fresh.ScriptRows

/-! §4.1, §4.3, §5.4. A product projection relates corresponding
    latent row ports. Keys may be positions, names or paths. The demand
    contains only the requested fields. The receiver's immediate
    computation is separate from its latent rows. -/
namespace Fresh.Effect.ScriptRows.Products
variable {n : Nat} {κ : Type} [DecidableEq κ]

abbrev Layout (κ : Type) := List (κ × Nat)

def field (key : κ) : Layout κ → Option Nat
  | [] => none
  | (k,i)::rest => if k = key then some i else field key rest

theorem first (k : κ) (i : Nat) (rest : Layout κ) :
    field k ((k,i)::rest) = some i := by simp [field]

variable (src need : Layout κ)

def accepts : Bool := need.all fun item => (field item.1 src).isSome

theorem width :
    accepts src need = true ↔ ∀ k j, (k,j) ∈ need → ∃ i, field k src = some i := by
  simp [accepts, List.all_eq_true, Option.isSome_iff_exists]

def links : List (Nat × Nat) :=
  need.filterMap fun item => (field item.1 src).map fun i => (i,item.2)

theorem linked (i j : Nat) :
    (i,j) ∈ links src need ↔ ∃ k, (k,j) ∈ need ∧ field k src = some i := by
  constructor
  · intro h
    obtain ⟨⟨k,t⟩,mem,e⟩ := List.mem_filterMap.mp h
    obtain ⟨v,eq,pair⟩ := Option.map_eq_some_iff.mp e
    cases pair
    exact ⟨k,mem,eq⟩
  · rintro ⟨k,mem,eq⟩
    exact List.mem_filterMap.mpr ⟨(k,j),mem,by simp [eq]⟩

def connect (g : Graph) : Graph := { g with edges := g.edges ++ links src need }

def Respects (r : Nat → Row n) : Prop :=
  ∀ k i j, field k src = some i → (k,j) ∈ need → ∀ x, r i x → r j x

theorem models (g : Graph) (ρ : Atom → Row n) (r : Nat → Row n) :
    (connect src need g).Model ρ r ↔ g.Model ρ r ∧ Respects src need r := by
  constructor
  · rintro ⟨seeds,edges⟩
    exact ⟨⟨seeds,fun i j h => edges i j (List.mem_append.mpr (.inl h))⟩,
      fun k i j found req => edges i j (List.mem_append.mpr
        (.inr ((linked src need i j).mpr ⟨k,req,found⟩)))⟩
  · rintro ⟨⟨seeds,edges⟩,ok⟩
    refine ⟨seeds,?_⟩
    intro i j edge
    rcases List.mem_append.mp edge with h | h
    · exact edges i j h
    · obtain ⟨k,req,found⟩ := (linked src need i j).mp h
      exact ok k i j found req

/-- Rejection on a missing field. Otherwise membership is forced in
    every solution, including when the surrounding graph is recursive. -/
theorem exact (g : Graph) (input shared : Nat → Row n) (i : Nat) (x : Mark n) :
    (accepts src need = true ∧
      (connect src need g).result (Atom.eval input shared) i x) ↔
      (∀ k j, (k,j) ∈ need → ∃ p, field k src = some p) ∧
      (∀ r, g.Model (Atom.eval input shared) r → Respects src need r → r i x) := by
  rw [width, Graph.exact]
  simp only [models, and_imp]

/-- Evaluating a product can cause effects from any field. Calling
    a projection needs the latent bound of just the selected function. -/
theorem call {α β γ : Type} {P : α → Prop} {Q : β → Prop}
    (select : γ → α → Trace n β)
    {product : Trace n γ} {arg : Trace n α} {now actual later : Row n}
    (formed : product.Fits now (fun v => ∀ a, P a → (select v a).Fits later Q))
    (value : arg.Fits actual P) :
    (product.bind fun v => arg.bind (select v)).Fits (join (join later actual) now) Q :=
  formed.bind fun _ h => value.bind h

end Fresh.Effect.ScriptRows.Products
