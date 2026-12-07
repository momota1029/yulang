import Yulang.I143TagEquivariance681

/-! For the single-tag subfamily, all labels fresh for the given finite
type are interchangeable, even inside the mixed-variance continuation.
Thus the test set is adaptive to that finite type, not fixed in advance
and not claimed sufficient for arbitrary Common types. -/
namespace Yulang.I143.C681.AdaptiveTags

open Rectangles (T)
open Common (Row rowLe)
open CommonFinite (ProducerLeAt)
open TagEquivariance (ty)

def tags : T → List Nat
  | .variant i t => i :: tags t
  | .union a b | .inter a b | .pair a b
  | .record _ a b | .recordDefault _ a b | .arrow a _ b _ => tags a ++ tags b
  | .mask _ t => tags t
  | _ => []

theorem fixes (f : Nat → Nat) (t : T) (all : ∀ i ∈ tags t, f i = i) :
    ty f t = t := by
  induction t <;>
    simp only [ty,tags,List.mem_append,List.mem_cons,or_imp,forall_and,forall_eq] at all ⊢ <;>
    simp_all

def next : List Nat → Nat
  | [] => 0
  | i :: xs => max (i+1) (next xs)

theorem below_next (ls : List Nat) (i : Nat) (member : i ∈ ls) : i < next ls := by
  induction ls with
  | nil => cases member
  | cons j ts ih =>
    rcases List.mem_cons.mp member with rfl | m
    · exact Nat.lt_of_succ_le (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih m) (Nat.le_max_right _ _)

theorem next_fresh (ls : List Nat) : next ls ∉ ls :=
  fun h => Nat.lt_irrefl _ (below_next ls _ h)

def swap (i j x : Nat) : Nat := if x = i then j else if x = j then i else x

theorem swap_left (i j : Nat) : swap i j i = j := by simp [swap]

theorem swap_right (i j : Nat) : swap i j j = i := by
  by_cases same : j = i <;> simp [swap,same]

theorem swap_else (i j x : Nat) (first : x ≠ i) (last : x ≠ j) : swap i j x = x := by
  simp [swap,first,last]

theorem swap_twice (i j x : Nat) : swap i j (swap i j x) = x := by
  by_cases a : x = i
  · subst x
    rw [swap_left,swap_right]
  · by_cases b : x = j
    · subst x
      rw [swap_right,swap_left]
    · rw [swap_else _ _ _ a b,swap_else _ _ _ a b]

theorem swap_fixes (target : T) (i j : Nat) (absentI : i ∉ tags target)
    (absentJ : j ∉ tags target) : ty (swap i j) target = target := by
  apply fixes
  intro x m
  exact swap_else i j x (fun h => absentI (h ▸ m)) (fun h => absentJ (h ▸ m))

/-- The finite set is the labels appearing in the fixed type, plus a
single fresh representative. Test source and target directions
separately. The family remains the same at every occurrence of i. -/
theorem target_exact (Q : T) (F : Nat → T) (rank : Nat)
    (commute : ∀ (f : Nat → Nat) i, ty f (F i) = F (f i)) :
    (∀ i, ProducerLeAt rowLe rank Q (F i)) ↔
      (∀ i ∈ tags Q, ProducerLeAt rowLe rank Q (F i)) ∧
      ProducerLeAt rowLe rank Q (F (next (tags Q))) := by
  constructor
  · intro all
    exact ⟨fun i _ => all i,all _⟩
  · rintro ⟨known,fresh⟩ i
    by_cases here : i ∈ tags Q
    · exact known i here
    · let j := next (tags Q)
      let f := swap j i
      have shift := (TagEquivariance.order f (swap_twice j i) rank Q (F j)).mpr fresh
      have same := swap_fixes Q j i (next_fresh _) here
      have first : f j = i := swap_left j i
      change ty f Q = Q at same
      rw [same,commute,first] at shift
      exact shift

theorem source_exact (Q : T) (F : Nat → T) (rank : Nat)
    (commute : ∀ (f : Nat → Nat) i, ty f (F i) = F (f i)) :
    (∀ i, ProducerLeAt rowLe rank (F i) Q) ↔
      (∀ i ∈ tags Q, ProducerLeAt rowLe rank (F i) Q) ∧
      ProducerLeAt rowLe rank (F (next (tags Q))) Q := by
  constructor
  · intro all
    exact ⟨fun i _ => all i,all _⟩
  · rintro ⟨known,fresh⟩ i
    by_cases here : i ∈ tags Q
    · exact known i here
    · let j := next (tags Q)
      let f := swap j i
      have shift := (TagEquivariance.order f (swap_twice j i) rank (F j) Q).mpr fresh
      have same := swap_fixes Q j i (next_fresh _) here
      have first : f j = i := swap_left j i
      change ty f Q = Q at same
      rw [same,commute,first] at shift
      exact shift

def tagAt (depth i : Nat) : T :=
  Common.observeTy depth (Yulang.I143.C679.NoFiniteProbes.tagged i)

theorem tagAt_eq (depth i : Nat) :
    tagAt depth i = .variant i (if depth = 0 then .bottom else .base .bool) := by
  cases depth <;> rfl

theorem tagAt_commutes (depth : Nat) (f : Nat → Nat) (i : Nat) :
    ty f (tagAt depth i) = tagAt depth (f i) := by
  cases depth <;> rfl

def sameAxis (depth i : Nat) : T :=
  .arrow (.arrow (tagAt depth i) Common.rowEmpty (tagAt depth i) Common.rowEmpty)
    Common.rowEmpty .bottom Common.rowEmpty

theorem sameAxis_commutes (depth : Nat) (f : Nat → Nat) (i : Nat) :
    ty f (sameAxis depth i) = sameAxis depth (f i) := by
  simp only [sameAxis,ty,tagAt_commutes]

theorem repeated_config (target : T) (rank depth : Nat) :
    (∀ i, ProducerLeAt rowLe rank target (sameAxis depth i)) ↔
      (∀ i ∈ tags target, ProducerLeAt rowLe rank target (sameAxis depth i)) ∧
      ProducerLeAt rowLe rank target (sameAxis depth (next (tags target))) :=
  target_exact target (sameAxis depth) rank (sameAxis_commutes depth)

end Yulang.I143.C681.AdaptiveTags
