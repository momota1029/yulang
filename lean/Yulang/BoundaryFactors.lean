import Yulang.ValueBounds

/-!
# When a hidden join is smaller than its elimination

For free input and output ports, an arbitrary family of shared joins
is exact iff its incidence relations multiply to the desired comparison
relation over the Boolean semiring. Overlapping rectangles are allowed.
-/
namespace Yulang.BoundaryFactors

open StructuralBase ValueBounds

universe u v w z
variable {T : Type u} {I : Type v} {J : Type w} {K : Type z}

def Direct (r : T → T → Prop) (E : I → J → Prop) (x : I → Ty T) (y : J → Ty T) :=
  ∀ i j, E i j → Subtype r (x i) (y j)

def Shared (r : T → T → Prop) (A : I → K → Prop) (B : K → J → Prop)
    (x : I → Ty T) (y : J → Ty T) :=
  ∃ t, Direct r A x t ∧ Direct r B t y

def Via (A : I → K → Prop) (B : K → J → Prop) (i : I) (j : J) := ∃ k, A i k ∧ B k j

variable (r : T → T → Prop)

/-- A single top input and bottom output detect any extraneous comparison. -/
theorem distinguish (E F : I → J → Prop) :
    (∀ x y, Direct r E x y → Direct r F x y) ↔ ∀ i j, F i j → E i j := by
  classical
  constructor
  · intro reflect i j edge
    apply Classical.byContradiction
    intro absent
    let x (a : I) : Ty T := if a = i then .top else .bottom
    let y (b : J) : Ty T := if b = j then .bottom else .top
    have good : Direct r E x y := by
      intro a b e
      by_cases left : a = i
      · have right : b ≠ j := fun h => absent (left ▸ h ▸ e)
        rw [show y b = .top from ite_eq_right right]
        exact .top _
      rw [show x a = .bottom from ite_eq_right left]
      exact .bottom _
    have bad := reflect x y good i j edge
    simp only [x, y, ↓reduceIte] at bad
    exact top_not_bottom bad
  · exact fun incl _ _ good i j e => good i j (incl i j e)

/-- A simultaneous witness for all intermediate ports, including unused ones. -/
theorem shared_iff (xs : List I) (all : ∀ i, i ∈ xs) (A : I → K → Prop) (B : K → J → Prop)
    (x : I → Ty T) (y : J → Ty T) : Shared r A B x y ↔ Direct r (Via A B) x y := by
  classical
  constructor
  · rintro ⟨t, lower, upper⟩ i j ⟨k, a, b⟩
    exact .trans (lower i k a) (upper k j b)
  · intro edges
    let inputs (k : K) := (xs.filter fun i => decide (A i k)).map x
    refine ⟨fun k => joinTypes (inputs k), ?_, ?_⟩
    · intro i k e
      exact le_joinTypes r _ _ (List.mem_map.mpr ⟨i, List.mem_filter.mpr
        ⟨all i, decide_eq_true e⟩, rfl⟩)
    · intro k j e
      apply (joinTypes_le_iff r _ _).mpr
      intro v mem
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
      exact edges i j ⟨k, of_decide_eq_true (List.mem_filter.mp hi).2, e⟩

theorem factor_iff (xs : List I) (all : ∀ i, i ∈ xs) (E : I → J → Prop)
    (A : I → K → Prop) (B : K → J → Prop) :
    (∀ x y, Direct r E x y ↔ Shared r A B x y) ↔ ∀ i j, E i j ↔ Via A B i j := by
  simp only [shared_iff r xs all]
  constructor
  · intro h i j
    exact ⟨(distinguish r _ _).mp (fun x y => (h x y).mpr) i j,
      (distinguish r _ _).mp (fun x y => (h x y).mp) i j⟩
  · intro equal x y
    simp only [Direct, equal]

/-- One port with |I| + |J| incident edges requires every one of the
|I| * |J| comparisons in a direct bipartite presentation. -/
theorem rectangle (xs : List I) (all : ∀ i, i ∈ xs) (E : I → J → Prop) :
    (∀ x y, Direct r E x y ↔ Shared r (fun _ (_ : Unit) => True) (fun _ _ => True) x y) ↔
    ∀ i j, E i j := by
  rw [factor_iff r xs all]
  simp [Via]

end Yulang.BoundaryFactors
