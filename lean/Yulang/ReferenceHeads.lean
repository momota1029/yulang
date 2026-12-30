import Yulang.ArrayVariance

/-!
# Sequence heads across reference reads and writes (§4b.1, §4.6)

The graph here is the resolved sequence fragment. An edge carries the
head of a producer to a consumer. The read and write ports of a location
have edges in both directions. Only a list producer forces a list lower
bound, and only an array consumer forces an array upper bound. Array
producers and list consumers therefore add no such marks. A fixed head
is both a producer and a consumer of that head.

We do not extract this graph from syntax or check the element obligations,
which must hold separately. Numeric collections are outside this fragment.
-/
namespace Yulang.ReferenceHeads
open ArrayVariance

variable {ι : Type} (edge : ι → ι → Prop) (suppliesList needsArray : ι → Prop)

/-- The two nontrivial constraints on heads, plus all flow edges. -/
def Solves (h : ι → Kind) : Prop :=
  (∀ i, suppliesList i → h i = .list) ∧
  (∀ i, needsArray i → h i = .array) ∧
  (∀ i j, edge i j → allows (h i) (h j) = true)

def Compatible : Prop :=
  ∀ i j, suppliesList i → HeadPath edge i j → needsArray j → False

private theorem path_list {h : ι → Kind}
    (ok : Solves edge suppliesList needsArray h) {i j : ι}
    (path : HeadPath edge i j) : h i = .list → h j = .list := by
  induction path with
  | refl => exact id
  | @step j k _ e ih =>
    intro hi
    have a := ok.2.2 j k e
    simp only [allows, decide_eq_true_eq, ih hi] at a
    exact a.elim Eq.symm id

/-- Exact domain at any port even with cycles, hidden ports and forks.
Every allowed choice extends to a simultaneous assignment on the graph. -/
theorem at_iff (r : ι) (k : Kind) :
    (∃ h, Solves edge suppliesList needsArray h ∧ h r = k) ↔
      Compatible edge suppliesList needsArray ∧
      (∀ i, suppliesList i → HeadPath edge i r → k = .list) ∧
      (∀ j, needsArray j → HeadPath edge r j → k = .array) := by
  constructor
  · rintro ⟨h, ok, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j s p n
      have bad := path_list edge suppliesList needsArray ok p (ok.1 i s)
      rw [ok.2.1 j n] at bad
      contradiction
    · exact fun i s p => path_list edge suppliesList needsArray ok p (ok.1 i s)
    · intro j n p
      cases hr : h r with
      | array => rfl
      | list =>
        have bad := path_list edge suppliesList needsArray ok p hr
        rw [ok.2.1 j n] at bad
        contradiction
  · rintro ⟨compat, lo, hi⟩
    classical
    let forced (j : ι) := (∃ i, suppliesList i ∧ HeadPath edge i j) ∨
      (k = .list ∧ HeadPath edge r j)
    let h (j : ι) : Kind := if forced j then .list else .array
    have propagate : ∀ i j, edge i j → forced i → forced j := by
      rintro i j e (⟨a, s, p⟩ | ⟨hk, p⟩)
      · exact .inl ⟨a, s, .step p e⟩
      · exact .inr ⟨hk, .step p e⟩
    refine ⟨h, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact fun i s => ite_eq_left (.inl ⟨i, s, .refl i⟩ : forced i)
    · intro j n
      apply ite_eq_right
      rintro (⟨i, s, p⟩ | ⟨hk, p⟩)
      · exact compat i j s p n
      · rw [hi j n p] at hk
        contradiction
    · intro i j e
      by_cases f : forced i
      · simp [h, f, propagate i j e f, allows]
      · cases hj : h j <;> simp [h, f, allows]
    · by_cases f : forced r
      · have a : k = .list := by
          rcases f with ⟨i, s, p⟩ | ⟨hk, _⟩
          · exact lo i s p
          · exact hk
        exact (ite_eq_left f).trans a.symm
      · have a : k ≠ .list := fun hk => f (.inr ⟨hk, .refl r⟩)
        cases k <;> simp_all [h]

theorem array_iff (r : ι) :
    (∃ h, Solves edge suppliesList needsArray h ∧ h r = .array) ↔
      Compatible edge suppliesList needsArray ∧
      ¬∃ i, suppliesList i ∧ HeadPath edge i r := by
  simp [at_iff]

theorem list_iff (r : ι) :
    (∃ h, Solves edge suppliesList needsArray h ∧ h r = .list) ↔
      Compatible edge suppliesList needsArray ∧
      ¬∃ j, needsArray j ∧ HeadPath edge r j := by
  simp [at_iff]

theorem same_center {h : ι → Kind}
    (ok : Solves edge suppliesList needsArray h) {i j : ι}
    (a : HeadPath edge i j) (b : HeadPath edge j i) : h i = h j := by
  have f := path_list edge suppliesList needsArray ok a
  have g := path_list edge suppliesList needsArray ok b
  cases hi : h i <;> cases hj : h j <;> simp_all

end Yulang.ReferenceHeads
