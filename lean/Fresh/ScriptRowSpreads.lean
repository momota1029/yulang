import Fresh.ScriptRowProducts

/-! §4.3. A spread keeps only the first occurrence of each field,
    while every fragment has an immediate row, even one whose fields
    are all shadowed. -/
namespace Fresh.Effect.ScriptRows.Spreads
open Products
variable {κ : Type} [DecidableEq κ] {n : Nat}

theorem lookup (k : κ) (a b : Products.Layout κ) :
    field k (a ++ b) = (field k a).or (field k b) := by
  induction a with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨l,i⟩ := item
    by_cases e : l = k <;> simp [field,e,ih]

variable (a b need : Products.Layout κ)

/-- Only the remaining demand reaches the tail. -/
def remaining := need.filter fun p => (field p.1 a).isNone

theorem accepts_tail :
    Products.accepts (a ++ b) need = Products.accepts b (remaining a need) := by
  apply Bool.eq_iff_iff.mpr
  rw [width,width]
  simp only [remaining,List.mem_filter,Option.isNone_iff_eq_none]
  constructor
  · rintro h k j ⟨mem,miss⟩
    simpa [lookup,miss] using h k j mem
  · intro h k j mem
    rw [lookup]
    cases e : field k a with
    | none => exact h k j ⟨mem,e⟩
    | some p => exact ⟨p,rfl⟩

theorem split (r : Nat → Row n) :
    Respects (a ++ b) need r ↔ Respects a need r ∧ Respects b (remaining a need) r := by
  constructor
  · intro h
    constructor
    · intro k i j hit mem
      exact h k i j (by simp [lookup,hit]) mem
    · intro k i j hit mem
      obtain ⟨inNeed,miss⟩ := List.mem_filter.mp mem
      exact h k i j (by simp [lookup,Option.isNone_iff_eq_none.mp miss,hit]) inNeed
  · rintro ⟨front,back⟩ k i j found mem
    rw [lookup] at found
    cases e : field k a with
    | none =>
      exact back k i j (by simpa [e] using found)
        (List.mem_filter.mpr ⟨mem,by simp [e]⟩)
    | some p => exact front k i j (by simpa [e] using found) mem

def strict (g : Graph) (parts : List Nat) (now : Nat) : Graph :=
  { g with edges := g.edges ++ parts.map fun i => (i,now) }

theorem strict_model (g : Graph) (parts : List Nat) (now : Nat)
    (ρ : Atom → Row n) (r : Nat → Row n) :
    (strict g parts now).Model ρ r ↔ g.Model ρ r ∧
      ∀ i ∈ parts, ∀ m, r i m → r now m := by
  constructor
  · rintro ⟨seed,edges⟩
    exact ⟨⟨seed,fun i j e => edges i j (List.mem_append.mpr (.inl e))⟩,
      fun i mem => edges i now (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,mem,rfl⟩)))⟩
  · rintro ⟨⟨seed,edges⟩,all⟩
    refine ⟨seed,?_⟩
    intro i j e
    rcases List.mem_append.mp e with e | e
    · exact edges i j e
    obtain ⟨p,mem,pair⟩ := List.mem_map.mp e
    cases pair
    exact all _ mem

/-- Equivalence with projecting from the flattened runtime layout.
    The graph may have cycles and the immediate rows may be shared. -/
theorem exact (g : Graph) (parts : List Nat) (now : Nat)
    (input shared : Nat → Row n) (i : Nat) (m : Mark n) :
    (Products.accepts b (remaining a need) = true ∧
      (connect b (remaining a need) (connect a need (strict g parts now))).result
        (Atom.eval input shared) i m) ↔
    (Products.accepts (a ++ b) need = true ∧
      ∀ r, g.Model (Atom.eval input shared) r →
        (∀ j ∈ parts, ∀ x, r j x → r now x) → Respects (a ++ b) need r → r i m) := by
  rw [accepts_tail,Graph.exact]
  simp only [models,strict_model,split,and_imp]

end Fresh.Effect.ScriptRows.Spreads
