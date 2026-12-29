import Std

/- The two ranks are equal or adjacent. At a pivot crossing the only
extra positions to inspect are the previous maximum or next minimum. -/
namespace PartitionReaders
variable {α : Type}

def reads (xs : List α) (k d : Nat) := (xs[k]?, xs[k+d]?)

theorem below (left equal right : List α) (k d : Nat) (h : k+d < left.length) :
    reads (left ++ equal ++ right) k d = reads left k d := by
  rw [List.append_assoc, reads, reads, List.getElem?_append_left (show k < left.length by omega),
    List.getElem?_append_left h]

theorem above (left equal right : List α) (k d : Nat)
    (h : left.length + equal.length ≤ k) :
    reads (left ++ equal ++ right) k d = reads right (k - (left.length + equal.length)) d := by
  let n := (left ++ equal).length
  have he : n = left.length + equal.length := List.length_append
  have h₁ : n ≤ k := by omega
  have h₂ : n ≤ k+d := by omega
  rw [reads, reads, List.getElem?_append_right h₁, List.getElem?_append_right h₂]
  have shift : k + d - n = k - n + d := by omega
  rw [shift, he, List.length_append]

theorem crossing (lo hi k d : Nat) (single : d ≤ 1) (nonempty : lo < hi)
    (a : k < hi) (b : lo ≤ k+d) :
    (lo ≤ k ∨ k+1 = lo) ∧ (k+d < hi ∨ k+d = hi) ∧ (lo ≤ k ∨ k+d < hi) := by
  omega

theorem reuse (xs : List α) (reader : Nat → Nat → Option α × Option α)
    (ok : ∀ k d, d ≤ 1 → reader k d = reads xs k d)
    (requests : List (Nat × Nat)) (adjacent : ∀ p ∈ requests, p.2 ≤ 1) :
    requests.map (fun p => reader p.1 p.2) =
      requests.map (fun p => reads xs p.1 p.2) := by
  apply List.map_congr_left
  intro p h
  exact ok _ _ (adjacent p h)

#print axioms below
#print axioms above
#print axioms crossing
#print axioms reuse
end PartitionReaders
