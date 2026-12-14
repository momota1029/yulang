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

/-- For one key, seed every producer which cannot promise that field.
    A formal parameter promises only the fields demanded at its boundary.
    At a join the guarantee has to hold on every incoming path. -/
def Guaranteed (g : Graph) (missing : List Nat) (p : Nat → Prop) : Prop :=
  (∀ i, p i → i ∉ missing) ∧ (∀ i j, (i,j) ∈ g.edges → p j → p i)

theorem guaranteed (g : Graph) (missing : List Nat) (i : Nat) :
    i ∉ Horn.close g.rules missing ↔ ∃ p, Guaranteed g missing p ∧ p i := by
  constructor
  · intro ok
    refine ⟨fun j => j ∉ Horn.close g.rules missing, ⟨?_,?_⟩, ok⟩
    · exact fun j absent h => absent (Horn.keep _ _ h)
    · intro a b edge absent here
      apply absent
      apply Horn.closed _ _ ⟨b,[a]⟩ (List.mem_map.mpr ⟨_,edge,rfl⟩)
      simpa [Graph.rules] using here
  · rintro ⟨p,⟨seed,step⟩,h⟩ here
    refine Horn.least (P := fun j => ¬ p j) ?_ ?_ i here h
    · intro c hit premise
      obtain ⟨⟨u,v⟩,e,rfl⟩ := List.mem_map.mp hit
      exact fun hv => premise u (.head _) (step u v e hv)
    · exact fun j mem hj => seed j hj mem

/-- After condensing inclusion cycles, an intermediate row with no
    seed is just the union of its predecessors. In particular zero
    predecessors give the empty row and one gives an alias. -/
theorem unseeded (g : Graph) (ρ : Atom → Row n) (i : Nat)
    (empty : ∀ a, (i,a) ∉ g.seeds) (x : Mark n) :
    g.result ρ i x ↔ ∃ j, (j,i) ∈ g.edges ∧ g.result ρ j x := by
  let p : Nat → Row n := fun j y =>
    g.result ρ j y ∧ (j = i → ∃ k, (k,i) ∈ g.edges ∧ g.result ρ k y)
  have model : g.Model ρ p := by
    constructor
    · rintro j a seed y h
      refine ⟨(g.closed ρ).1 j a seed y h, ?_⟩
      rintro rfl
      exact absurd seed (empty a)
    · rintro j k edge y ⟨h,_⟩
      refine ⟨(g.closed ρ).2 j k edge y h, ?_⟩
      rintro rfl
      exact ⟨j,edge,h⟩
  constructor
  · exact fun h => (g.least model i x h).2 rfl
  · rintro ⟨j,edge,h⟩
    exact (g.closed ρ).2 j i edge x h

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
