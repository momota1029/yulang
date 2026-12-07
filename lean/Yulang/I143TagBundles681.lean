import Yulang.I143TagSlots681

/-! Exact bounded-tag bundle fragment of the repeated-axis tests.
Coordinates carrying equal labels remain equal; fixed tag constants
cannot be substituted away. This is not a bound on the number of
labels in an arbitrary inferred Common type. -/
namespace Yulang.I143.C681.TagBundles

open Common (rowLe)
open CommonFinite (ProducerLeAt)
open Rectangles (T)
open AdaptiveTags (tags swap swap_twice swap_fixes)
open TagSlots (normalize above stable alphabet invariant bounded_exact)
open TagEquivariance (ty)

private theorem option_injection (f : Nat → Nat) (inv : ∀ i, f (f i) = i) (x y : Option Nat) :
    x.map f = y.map f ↔ x = y := by
  cases x <;> cases y <;> simp only [Option.map_some,Option.map_none,Option.some.injEq,reduceCtorEq]
  constructor
  · intro eq
    simpa only [inv] using congrArg f eq
  · exact congrArg f

theorem alias_invariant (S : List Nat) (k : Nat) (xs : List Nat) (ok : above S k) (i j : Nat) :
    (normalize S k xs)[i]? = (normalize S k xs)[j]? ↔ xs[i]? = xs[j]? := by
  apply invariant S k xs ok (fun vs => vs[i]? = vs[j]?)
  intro a b _ _ vs
  simp only [List.getElem?_map]
  exact option_injection (swap a b) (swap_twice a b) _ _

theorem target_stable (Q : T) (F : List Nat → T) (rank : Nat)
    (commute : ∀ (f : Nat → Nat) xs, ty f (F xs) = F (xs.map f)) :
    stable (tags Q) (fun xs => ProducerLeAt rowLe rank Q (F xs)) := by
  intro i j notI notJ xs
  have result := TagEquivariance.order (swap i j) (swap_twice i j) rank Q (F xs)
  rw [swap_fixes Q i j notI notJ,commute] at result
  exact result

theorem source_stable (Q : T) (F : List Nat → T) (rank : Nat)
    (commute : ∀ (f : Nat → Nat) xs, ty f (F xs) = F (xs.map f)) :
    stable (tags Q) (fun xs => ProducerLeAt rowLe rank (F xs) Q) := by
  intro i j notI notJ xs
  have result := TagEquivariance.order (swap i j) (swap_twice i j) rank (F xs) Q
  rw [swap_fixes Q i j notI notJ,commute] at result
  exact result

def bundle (rich : Bool) : List Nat → T
  | [] => .top
  | i :: is => .inter (.variant i (if rich then .base .bool else .bottom)) (bundle rich is)

theorem bundle_commutes (rich : Bool) (f : Nat → Nat) (xs : List Nat) :
    ty f (bundle rich xs) = bundle rich (xs.map f) := by
  induction xs <;> cases rich <;> simp [bundle,ty, *]

def repeatedBundle (rich : Bool) (xs : List Nat) : T :=
  .arrow (.arrow (bundle rich xs) Common.rowEmpty (bundle rich xs) Common.rowEmpty)
    Common.rowEmpty .bottom Common.rowEmpty

theorem repeatedBundle_commutes (rich : Bool) (f : Nat → Nat) (xs : List Nat) :
    ty f (repeatedBundle rich xs) = repeatedBundle rich (xs.map f) := by
  simp only [repeatedBundle,ty,bundle_commutes]

theorem all_bundles_exact (Q : T) (rich : Bool) (rank k : Nat) :
    (∀ xs, xs.length ≤ k → ProducerLeAt rowLe rank Q (repeatedBundle rich xs)) ↔
      ∀ xs, xs.length ≤ k → alphabet (tags Q) k xs →
        ProducerLeAt rowLe rank Q (repeatedBundle rich xs) :=
  bounded_exact (tags Q) k _
    (target_stable Q (repeatedBundle rich) rank (repeatedBundle_commutes rich))

theorem failure_bundles_exact (Q : T) (rich : Bool) (rank k : Nat) :
    (∃ xs, xs.length ≤ k ∧ ¬ ProducerLeAt rowLe rank Q (repeatedBundle rich xs)) ↔
      ∃ xs, xs.length ≤ k ∧ alphabet (tags Q) k xs ∧
        ¬ ProducerLeAt rowLe rank Q (repeatedBundle rich xs) := by
  constructor
  · rintro ⟨xs,size,failed⟩
    let S := tags Q
    let p := AdaptiveTags.next S
    have bounds : above S p := fun i m => AdaptiveTags.below_next S i m
    let canonical := normalize S p xs
    have size' : canonical.length ≤ k := by
      change (normalize S p xs).length ≤ k
      rw [TagSlots.length_eq]
      exact size
    refine ⟨canonical,size',?_,?_⟩
    · intro i found
      rcases TagSlots.range S p xs bounds i found with old | fresh
      · exact Or.inl old
      · exact Or.inr ⟨fresh.1,by change i < p + k; exact Nat.lt_of_lt_of_le fresh.2 (Nat.add_le_add_left size p)⟩
    · intro good
      exact failed ((invariant S p xs bounds _
        (target_stable Q (repeatedBundle rich) rank (repeatedBundle_commutes rich))).mp good)
  · rintro ⟨xs,sz,_,failed⟩
    exact ⟨xs,sz,failed⟩

end Yulang.I143.C681.TagBundles
