import Yulang.BoundaryEntailment

/-!
# Irredundant boundary comparisons

Keep the alias relation, intervals and mutual entailment classes fixed.
We characterize all additional binary comparisons between visible names
that define the projected model set. No auxiliary names are allowed.
-/
namespace Yulang.BoundaryEntailment

universe v
variable {I : Type v}

def Cover (R : I → I → Prop) (a b : I) :=
  R a b ∧ ¬ R b a ∧ ∀ k, R a k → R k b → R k a ∨ R b k

/-- The list need only cover the strict interior of the current interval.
Splitting at its head leaves both smaller interiors covered by the tail. -/
theorem of_covers {R S : I → I → Prop} (xs : List I) (all : ∀ i, i ∈ xs)
    (refl : ∀ i, R i i) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (step : ∀ {a b c}, S a b → S b c → S a c)
    (same : ∀ i j, R i j → R j i → S i j)
    (edge : ∀ i j, Cover R i j → S i j) : ∀ i j, R i j → S i j := by
  let interior (i j k : I) := R i k ∧ R k j ∧ ¬ R k i ∧ ¬ R j k
  suffices aux : ∀ i j, R i j → (∀ k, interior i j k → k ∈ xs) → S i j from
    fun i j h => aux i j h (fun k _ => all k)
  clear all
  induction xs with
  | nil =>
    intro i j hij inside
    by_cases hji : R j i
    · exact same i j hij hji
    refine edge i j ⟨hij, hji, fun k hik hkj => ?_⟩
    by_cases hki : R k i
    · exact .inl hki
    right
    exact Classical.byContradiction fun hjk =>
      List.not_mem_nil (inside k ⟨hik, hkj, hki, hjk⟩)
  | cons k xs ih =>
    intro i j hij inside
    have tail (x) (h : interior i j x) (ne : x ≠ k) : x ∈ xs :=
      (List.mem_cons.mp (inside x h)).resolve_left ne
    by_cases cut : interior i j k
    · obtain ⟨hik, hkj, _, _⟩ := cut
      refine step (ih i k hik ?_) (ih k j hkj ?_)
      · rintro x ⟨hix, hxk, hxi, hkx⟩
        exact tail x ⟨hix, trans hxk hkj, hxi, fun hjx => hkx (trans hkj hjx)⟩
          (fun e => hkx (e ▸ refl x))
      · rintro x ⟨hkx, hxj, hxk, hjx⟩
        exact tail x ⟨trans hik hkx, hxj, fun hxi => hxk (trans hxi hik), hjx⟩
          (fun e => hxk (e ▸ refl x))
    · exact ih i j hij fun x h => tail x h fun e => cut (e ▸ h)

open StructuralBase ValueBounds
open ValueUpperBounds (greatest greatest_above greatest_models_of_models models_upper)

universe u
variable {T : Type u} {n : Nat} {r : T → T → Prop} {p : Problem n T}

def Induced (r : T → T → Prop) (p : Problem n T) (f : I → Fin n) (a b : I) :=
  Forced r p (f a) (f b)

def Mutual (R : I → I → Prop) (i j : I) := R i j ∧ R j i

def Essential (r : T → T → Prop) (p : Problem n T) (f : I → Fin n) (a b : I) :=
  Cover (Induced r p f) a b ∧ ¬ Subtype r (greatest p (f a)) (least p (f b))

/-- The summary stores literal aliases, intervals and equivalence classes
separately. E is the set of remaining directed comparisons. -/
def Accepts (r : T → T → Prop) (p : Problem n T) (f : I → Fin n)
    (E : I → I → Prop) (ρ : I → Ty T) :=
  (∀ i j, f i = f j → ρ i = ρ j) ∧
  (∀ i, Subtype r (least p (f i)) (ρ i)) ∧
  (∀ i, Subtype r (ρ i) (greatest p (f i))) ∧
  (∀ i j, Mutual (Induced r p f) i j → Subtype r (ρ i) (ρ j)) ∧
  (∀ i j, E i j → Subtype r (ρ i) (ρ j))

variable {f : I → Fin n}

private theorem compose (ok : Consistent r p) {a b c : I}
    (ab : Induced r p f a b) (bc : Induced r p f b c) : Induced r p f a c :=
  (forced_iff ok _ _).mp fun w h =>
    .trans ((forced_iff ok _ _).mpr ab w h) ((forced_iff ok _ _).mpr bc w h)

private theorem selfEdge (r : T → T → Prop) (p : Problem n T) (f : I → Fin n) (i : I) :
    Induced r p f i i := .inl (.nil _)

/-- Break just one cover between classes. Raise all successors of a except
the class of b to their greatest values. All others stay at their least.
Only comparisons from the class of a to the class of b can now fail. -/
theorem separating_assignment (ok : Consistent r p) {a b : I}
    (essential : Essential r p f a b) :
    ∃ ρ, Accepts r p f (fun i j => Induced r p f i j ∧
      ¬ (Mutual (Induced r p f) a i ∧ Mutual (Induced r p f) j b)) ρ ∧
      ¬ Subtype r (ρ a) (ρ b) := by
  classical
  obtain ⟨⟨ab, ba, cover⟩, gap⟩ := essential
  let R := Induced r p f
  let high (i : I) := R a i ∧ ¬ Mutual R i b
  let ρ := fun i => if high i then greatest p (f i) else least p (f i)
  have interval (i : I) : Subtype r (least p (f i)) (greatest p (f i)) :=
    greatest_above (models_upper ok) _
  have respects (i j : I) (ij : R i j) (other : ¬ (Mutual R a i ∧ Mutual R j b)) :
      Subtype r (ρ i) (ρ j) := by
    have lo := (forced_iff ok _ _).mpr ij _ ok
    have hi := (forced_iff ok _ _).mpr ij _ (greatest_models_of_models ok)
    dsimp only [ρ]
    split <;> rename_i first
    · split
      · exact hi
      · rename_i second
        have jb : Mutual R j b := by
          exact Classical.byContradiction fun apart => second ⟨compose ok first.1 ij, apart⟩
        have ib := compose ok ij jb.1
        rcases cover i first.1 ib with ia | bi
        · exact False.elim (other ⟨⟨first.1, ia⟩, jb⟩)
        · exact False.elim (first.2 ⟨ib, bi⟩)
    · split
      · exact .trans lo (interval j)
      · exact lo
  refine ⟨ρ, ⟨?_, ?_, ?_, ?_, fun i j h => respects i j h.1 h.2⟩, ?_⟩
  · intro i j eq
    simp only [ρ, high, Mutual, R, Induced, eq]
  · intro i
    dsimp only [ρ]
    split
    · exact interval i
    · exact .refl _
  · intro i
    dsimp only [ρ]
    split
    · exact .refl _
    · exact interval i
  · intro i j h
    apply respects i j h.1
    rintro ⟨ai, jb⟩
    exact ba (compose ok (compose ok jb.2 h.2) ai.2)
  · have ha : high a := ⟨selfEdge _ _ _ _, fun h => ba h.2⟩
    have hb : ¬ high b := fun h => h.2 ⟨selfEdge _ _ _ _, selfEdge _ _ _ _⟩
    simpa only [ρ, ite_eq_left ha, ite_eq_right hb] using gap

/-- Complete criterion for a presentation by direct boundary comparisons
with fixed intervals, alias kernel and mutual classes. Every essential
cover needs a representative edge, even if all other valid edges are kept.
One per essential cover suffices. -/
theorem basis_iff (ok : Consistent r p) (xs : List I) (all : ∀ i, i ∈ xs)
    (E : I → I → Prop) :
    (∀ ρ, Projects r p f ρ ↔ Accepts r p f E ρ) ↔
    (∀ i j, E i j → Induced r p f i j) ∧
    (∀ a b, Essential r p f a b → ∃ i j, E i j ∧
      Mutual (Induced r p f) a i ∧ Mutual (Induced r p f) j b) := by
  constructor
  · intro exact
    have valid (i j : I) (e : E i j) : Induced r p f i j := by
      apply (forced_iff ok _ _).mp
      intro w h
      exact ((exact (w ∘ f)).mp ⟨w, h, fun _ => rfl⟩).2.2.2.2 i j e
    refine ⟨valid, ?_⟩
    intro a b need
    obtain ⟨ρ, ⟨alias, lo, hi, same, rest⟩, bad⟩ := separating_assignment ok need
    apply Classical.byContradiction
    intro missing
    have fits : Accepts r p f E ρ := by
      refine ⟨alias, lo, hi, same, fun i j e => rest i j ⟨valid i j e, ?_⟩⟩
      exact fun link => missing ⟨i, j, e, link⟩
    exact bad (((projection_iff f ρ).mp ((exact ρ).mpr fits)).2.2.2.2 a b need.1.1)
  · rintro ⟨valid, enough⟩ ρ
    rw [projection_iff]
    constructor
    · rintro ⟨_, alias, lo, hi, edges⟩
      exact ⟨alias, lo, hi, fun i j h => edges i j h.1, fun i j e => edges i j (valid i j e)⟩
    · rintro ⟨alias, lo, hi, same, edges⟩
      refine ⟨ok, alias, lo, hi, ?_⟩
      refine of_covers (R := Induced r p f) (S := fun i j => Subtype r (ρ i) (ρ j))
        xs all (selfEdge r p f) (compose ok) (fun h k => .trans h k)
        (fun i j h k => same i j ⟨h, k⟩) ?_
      intro a b cover
      by_cases cap : Subtype r (greatest p (f a)) (least p (f b))
      · exact .trans (hi a) (.trans cap (lo b))
      obtain ⟨i, j, edge, ai, jb⟩ := enough a b ⟨cover, cap⟩
      exact .trans (same a i ai) (.trans (edges i j edge) (same j b jb))

end Yulang.BoundaryEntailment
