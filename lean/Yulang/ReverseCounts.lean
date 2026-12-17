import Yulang.SccEdges

/-!
# Stable transpose, first two loops

The reference row `row es j` keeps every source of a j-edge in
enumeration order, including duplicates. `beginAt es j` is the length
of all strictly earlier rows. Neither reference function is called by
the algorithm. The concrete cursor array has one extra sentinel cell.
-/
namespace Yulang.UnifiedInference.SccProjection.CSR

open Components (Edge edges)

def row (es : List Edge) (j : Nat) :=
  (es.filter fun e => e.2 == j).map Prod.fst

def beginAt (es : List Edge) (j : Nat) :=
  (es.filter fun e => decide (e.2 < j)).length

variable {es : List Edge} {i j n : Nat}

@[simp] theorem row_nil : row [] i = [] := rfl

theorem row_cons (e : Edge) (es : List Edge) (j : Nat) :
    row (e::es) j = if e.2 = j then e.1 :: row es j else row es j := by
  by_cases h : e.2 = j <;> simp [row,h]

theorem row_append (es fs : List Edge) (j : Nat) :
    row (es ++ fs) j = row es j ++ row fs j := by simp [row]

@[simp] theorem begin_zero (es : List Edge) : beginAt es 0 = 0 := by simp [beginAt]

theorem begin_next (es : List Edge) (j : Nat) :
    beginAt es (j+1) = beginAt es j + (row es j).length := by
  induction es with
  | nil => simp [beginAt]
  | cons e es ih =>
    rw [row_cons]
    simp only [beginAt,List.filter_cons,decide_eq_true_eq] at ih ⊢
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem begin_le (es : List Edge) (j : Nat) : beginAt es j ≤ es.length :=
  List.length_filter_le _ _

theorem monotone (es : List Edge) (h : i ≤ j) : beginAt es i ≤ beginAt es j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [begin_next]; omega

def BoundedBy (n : Nat) (es : List Edge) := ∀ e ∈ es, e.2 < n

theorem bounded (g : Graph) (valid : Bounded g) : BoundedBy g.size (edges g) := by
  rintro ⟨i,j⟩ h
  exact valid (Components.mem_edges.mp h)

theorem sentinel (valid : BoundedBy n es) : beginAt es n = es.length := by
  unfold beginAt
  rw [List.filter_eq_self.mpr (fun e h => decide_eq_true (valid e h))]

def get (a : Array Nat) (i : Nat) := a[i]?.getD 0

theorem write (a : Array Nat) (i j v : Nat) (h : i < a.size) :
    get (a.setIfInBounds i v) j = if i = j then v else get a j := by
  by_cases e : i = j
  · subst j; simp [get,h]
  · simp [get,e]

def count (a : Array Nat) (e : Edge) :=
  a.setIfInBounds e.2 (get a e.2 + 1)

def counts (n : Nat) (es : List Edge) :=
  es.foldl count (Array.replicate (n+1) 0)

theorem histogram (es : List Edge) (a : Array Nat) :
    (es.foldl count a).size = a.size ∧
    ∀ j, j < a.size → get (es.foldl count a) j = get a j + (row es j).length := by
  induction es generalizing a with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons]
    obtain ⟨len,read⟩ := ih (count a e)
    refine ⟨by simpa [count] using len,?_⟩
    intro j h
    rw [read j (by simpa [count] using h),row_cons]
    by_cases same : e.2 = j
    · rw [ite_eq_left same,count,same,write a j j _ h,ite_eq_left rfl,List.length_cons]
      omega
    · simp [count,get,same]

def advance (a : Array Nat) (i : Nat) :=
  a.setIfInBounds (i+1) (get a (i+1) + get a i)

def prefixSums (n : Nat) (es : List Edge) (k : Nat) :=
  (List.range k).foldl advance (counts n es)

theorem prefixes (n : Nat) (es : List Edge) (k : Nat) (limit : k ≤ n) :
    (prefixSums n es k).size = n+1 ∧
    ∀ j, j ≤ n → get (prefixSums n es k) j =
      if j ≤ k then beginAt es (j+1) else (row es j).length := by
  induction k with
  | zero =>
    have start : prefixSums n es 0 = counts n es := rfl
    rw [start,counts]
    obtain ⟨len,read⟩ := histogram es (Array.replicate (n+1) 0)
    refine ⟨by simpa using len,?_⟩
    intro j h
    rw [read j (by simpa using Nat.lt_succ_of_le h)]
    have base : get (Array.replicate (n+1) 0) j = 0 := by
      simp [get,Nat.lt_succ_of_le h]
    rw [base,Nat.zero_add]
    split
    · have : j = 0 := by omega
      simp [this,begin_next]
    · rfl
  | succ k ih =>
    obtain ⟨len,read⟩ := ih (by omega)
    have step : prefixSums n es (k+1) = advance (prefixSums n es k) k := by
      simp [prefixSums,List.range_succ]
    rw [step,advance]
    refine ⟨by simp [len],?_⟩
    intro j h
    rw [write _ _ _ _ (by omega)]
    by_cases same : k+1 = j
    · subst j
      rw [ite_eq_left rfl,ite_eq_left (Nat.le_refl _),read _ h,read k (by omega),
        ite_eq_right (by omega),ite_eq_left (Nat.le_refl _),begin_next es (k+1),Nat.add_comm]
    · rw [ite_eq_right same,read j h]
      split <;> split <;> first | rfl | omega

theorem cursor (n : Nat) (es : List Edge) (h : i ≤ n) :
    get (prefixSums n es n) i = beginAt es (i+1) := by
  rw [(prefixes n es n (Nat.le_refl _)).2 _ h,ite_eq_left h]

end Yulang.UnifiedInference.SccProjection.CSR
