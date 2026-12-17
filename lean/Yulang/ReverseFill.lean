import Yulang.ReverseCounts

/-!
# Stable transpose, backwards scatter

For an edge sequence `pre ++ suffix`, `suffix` has been written and
`pre` has yet to be processed. The current cursor for j divides its
private interval into those two parts. No index or distinctness
hypothesis is imposed on the destination rows beyond `BoundedBy`.
-/
namespace Yulang.UnifiedInference.SccProjection.CSR

open Components (Edge edges)

structure Buffer where
  starts : Array Nat
  sources : Array Nat

def init (n : Nat) (es : List Edge) : Buffer :=
  let ends := prefixSums n es n
  ⟨ends,Array.replicate (get ends n) 0⟩

def push (e : Edge) (s : Buffer) : Buffer :=
  let i := get s.starts e.2 - 1
  ⟨s.starts.setIfInBounds e.2 i,s.sources.setIfInBounds i e.1⟩

def make (n : Nat) (es : List Edge) := es.foldr push (init n es)

variable {n i j k : Nat} {pre suffix es : List Edge} {s : Buffer} {e : Edge}

def point (es pre : List Edge) (i : Nat) :=
  beginAt es i + (row pre i).length

structure Filled (n : Nat) (es pre suffix : List Edge) (s : Buffer) : Prop where
  split : es = pre ++ suffix
  offsets : s.starts.size = n+1
  capacity : s.sources.size = es.length
  cursor : ∀ i, i ≤ n → get s.starts i = point es pre i
  stored : ∀ i, i < n → ∀ k, k < (row suffix i).length →
    get s.sources (point es pre i + k) = (row suffix i)[k]?.getD 0

theorem initial (ok : BoundedBy n es) : Filled n es es [] (init n es) := by
  refine ⟨by simp,(prefixes n es n (Nat.le_refl _)).1,?_,?_,?_⟩
  · simp only [init,Array.size_replicate,cursor _ _ (Nat.le_refl n)]
    exact sentinel (by intro e h; exact Nat.lt_succ_of_lt (ok e h))
  · intro i h
    simp only [init,cursor _ _ h,begin_next,point]
  · simp

theorem interval (h : es = pre ++ suffix) (hk : k < (row suffix j).length) :
    beginAt es j ≤ point es pre j + k ∧ point es pre j + k < beginAt es (j+1) := by
  have size : (row es j).length = (row pre j).length + (row suffix j).length := by
    rw [h,row_append,List.length_append]
  rw [begin_next,point]
  omega

theorem separate (h : es = pre ++ suffix) (hk : k < (row suffix j).length)
    (pos : beginAt es i ≤ x) (lim : x < beginAt es (i+1)) (ne : i ≠ j) :
    x ≠ point es pre j + k := by
  have place := interval h hk
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · have := monotone es (show i+1 ≤ j by omega)
    omega
  · have := monotone es (show j+1 ≤ i by omega)
    omega

theorem advance_one (es pre : List Edge) (e : Edge) (j : Nat) :
    point es (pre ++ [e]) j = point es pre j + (if e.2 = j then 1 else 0) := by
  rw [point,point,row_append,row_cons]
  split <;> simp [Nat.add_assoc]

/-- Every decrement and both vector accesses in the scatter loop
are in bounds, even for an initially empty graph or a repeated edge. -/
theorem writable (state : Filled n es (pre ++ [e]) suffix s)
    (ok : BoundedBy n es) :
    e.2 < s.starts.size ∧ 0 < get s.starts e.2 ∧
    get s.starts e.2 - 1 = point es pre e.2 ∧ point es pre e.2 < s.sources.size := by
  have h : es = pre ++ e::suffix := by simpa using state.split
  have valid := ok e (by rw [h];simp)
  have range := interval (j := e.2) (k := 0) h (by simp [row_cons])
  rw [state.cursor _ (by omega),advance_one,ite_eq_left rfl,state.offsets,state.capacity]
  have := begin_le es (e.2+1)
  omega

theorem pushed (state : Filled n es (pre ++ [e]) suffix s)
    (ok : BoundedBy n es) : Filled n es pre (e::suffix) (push e s) := by
  have h : es = pre ++ e::suffix := by simpa using state.split
  have place := interval (j := e.2) (k := 0) h (by simp [row_cons])
  obtain ⟨valid,_,key,room⟩ := writable state ok
  rw [push,key]
  refine ⟨h,?_,?_,?_,?_⟩
  · simp [state.offsets]
  · simp [state.capacity]
  · intro i hi
    rw [write _ _ _ _ valid,state.cursor i hi,advance_one]
    by_cases eq : e.2 = i <;> simp [eq]
  intro j hj k hk
  rw [write _ _ _ _ room]
  rw [row_cons] at hk ⊢
  by_cases eq : e.2 = j
  · subst j
    simp only [↓reduceIte,List.length_cons] at hk ⊢
    cases k with
    | zero => simp
    | succ k =>
      have old := state.stored e.2 hj k (by omega)
      rw [advance_one,ite_eq_left rfl] at old
      rw [ite_eq_right (by omega)]
      simpa [Nat.add_assoc,Nat.add_comm 1 k] using old
  · rw [ite_eq_right eq] at hk
    have old := state.stored j hj k hk
    rw [advance_one,ite_eq_right eq,Nat.add_zero] at old
    have disjoint := separate (j := j) (k := k) h (by simpa [row_cons,eq] using hk) (show beginAt es e.2 ≤ point es pre e.2 by omega)
      (show point es pre e.2 < beginAt es (e.2+1) by omega) eq
    rw [ite_eq_right disjoint,ite_eq_right eq]
    exact old

theorem fill (ok : BoundedBy n es) (h : es = pre ++ suffix) :
    Filled n es pre suffix (suffix.foldr push (init n es)) := by
  induction suffix generalizing pre with
  | nil =>
    rw [List.append_nil] at h
    subst pre
    exact initial ok
  | cons e suffix ih =>
    exact pushed (ih (pre := pre ++ [e]) (by simpa using h)) ok

theorem complete (ok : BoundedBy n es) : Filled n es [] es (make n es) :=
  fill ok (by simp)

end Yulang.UnifiedInference.SccProjection.CSR
