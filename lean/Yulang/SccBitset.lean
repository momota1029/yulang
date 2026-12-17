import Yulang.SccBitWord

/-! A dense adjacency row needs at most one machine word per 64 vertices.
Store the words as naturals and prove that every word fits in 64 bits.
A single left-to-right pass over the array emits the sorted distinct
destinations, with one inner iteration per set bit. -/
namespace Yulang.UnifiedInference.SccProjection.Sweep.Bitset

def words (n : Nat) := (n + 63) / 64

private def read (a : Array Nat) (i : Nat) := a[i]?.getD 0

private def put (a : Array Nat) (x : Nat) :=
  a.modify (x / 64) (fun w => w ||| (1 <<< (x % 64)))

def pack (n : Nat) (xs : List Nat) :=
  xs.foldl put (Array.replicate (words n) 0)

variable {n : Nat} {xs : List Nat}

private theorem read_put (a : Array Nat) (x i : Nat) :
    read (put a x) i =
      if x / 64 = i ∧ i < a.size then read a i ||| (1 <<< (x % 64)) else read a i := by
  by_cases eq : x / 64 = i
  · subst i
    by_cases lt : x / 64 < a.size
    · simp [read, put, Array.getElem_modify, lt]
    · simp [read, put, lt]
  · simp [read, put, Array.getElem?_modify, eq]

private theorem read_zero (k i : Nat) : read (Array.replicate k 0) i = 0 := by
  by_cases lt : i < k <;> simp [read, lt]

private theorem filling (xs : List Nat) (a : Array Nat) (i : Nat) :
    (xs.foldl put a).size = a.size ∧
    ((read (xs.foldl put a) (i / 64)).testBit (i % 64) = true ↔
      (read a (i / 64)).testBit (i % 64) ∨ i / 64 < a.size ∧ i ∈ xs) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨size, bits⟩ := ih (put a x)
    refine ⟨size.trans Array.size_modify, ?_⟩
    rw [List.foldl_cons, bits, show (put a x).size = a.size from Array.size_modify, read_put,
      List.mem_cons]
    split
    · rename_i ok
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true_iff,
        decide_eq_true_eq, show (x % 64 = i % 64) ↔ i = x by omega]
      simp [ok.2, or_assoc]
    · rename_i no
      by_cases lt : i / 64 < a.size
      · simp [lt, show i ≠ x by omega]
      · simp [lt]

@[simp] theorem pack_size (n : Nat) (xs : List Nat) : (pack n xs).size = words n :=
  (filling xs (Array.replicate (words n) 0) 0).1.trans Array.size_replicate

private theorem packed (n : Nat) (xs : List Nat) (i : Nat) :
    (read (pack n xs) (i / 64)).testBit (i % 64) = true ↔ i / 64 < words n ∧ i ∈ xs := by
  rw [pack, (filling xs _ i).2, read_zero]
  simp [Nat.zero_testBit]

private theorem stays_small (xs : List Nat) (a : Array Nat)
    (small : ∀ i, read a i < 2 ^ 64) (i : Nat) : read (xs.foldl put a) i < 2 ^ 64 := by
  induction xs generalizing a with
  | nil => exact small i
  | cons x xs ih =>
    apply ih (put a x)
    intro j
    rw [read_put]
    split
    · rw [Nat.one_shiftLeft]
      exact Nat.or_lt_two_pow (small j)
        (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide)))
    · exact small j

theorem pack_fits (n : Nat) (xs : List Nat) (i : Nat) :
    (pack n xs)[i]?.getD 0 < 2 ^ 64 :=
  stays_small xs _ (fun j => by rw [read_zero]; decide) i

private def chunk (a : Array Nat) (i : Nat) :=
  (bits (read a i)).map (fun j => 64 * i + j)

def row (n : Nat) (xs : List Nat) : List Nat :=
  (List.range (words n)).flatMap (chunk (pack n xs))

private theorem mem_chunk (n : Nat) (xs : List Nat) (x i : Nat) :
    x ∈ chunk (pack n xs) i ↔ x / 64 = i ∧ i < words n ∧ x ∈ xs := by
  rw [chunk, List.mem_map]
  constructor
  · rintro ⟨j, seen, rfl⟩
    obtain ⟨lt, bit⟩ := (mem_bits (pack_fits n xs i) _).mp seen
    have block : (64 * i + j) / 64 = i := by omega
    have placed := packed n xs (64 * i + j)
    rw [block, show (64 * i + j) % 64 = j by omega] at placed
    exact ⟨block, placed.mp bit⟩
  · rintro ⟨rfl, lt, seen⟩
    exact ⟨x % 64, (mem_bits (pack_fits n xs _) _).mpr
      ⟨by omega, (packed n xs x).mpr ⟨lt, seen⟩⟩, by omega⟩

theorem row_iff (n : Nat) (xs : List Nat) (i : Nat) :
    i ∈ row n xs ↔ i / 64 < words n ∧ i ∈ xs := by
  simp only [row, List.mem_flatMap, List.mem_range, mem_chunk]
  exact ⟨fun ⟨_, _, eq, lt, seen⟩ => ⟨eq.symm ▸ lt, seen⟩,
    fun ⟨lt, seen⟩ => ⟨_, lt, rfl, lt, seen⟩⟩

theorem mem_row (valid : ∀ j ∈ xs, j < n) (i : Nat) : i ∈ row n xs ↔ i ∈ xs := by
  rw [row_iff]
  exact ⟨And.right, fun h => ⟨by have := valid _ h; unfold words; omega, h⟩⟩

theorem ordered (n : Nat) (xs : List Nat) : (row n xs).Pairwise (· < ·) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    exact (bits_ordered (pack_fits n xs i)).imp fun lt => Nat.add_lt_add_left lt _
  · apply List.pairwise_lt_range.imp
    intro i j lt a ha b hb
    have := ((mem_chunk n xs a i).mp ha).1
    have := ((mem_chunk n xs b j).mp hb).1
    omega

theorem length_le (n : Nat) (xs : List Nat) : (row n xs).length ≤ xs.length :=
  List.Nodup.length_le_of_subset ((ordered n xs).imp Nat.ne_of_lt)
    (fun {_} h => ((row_iff n xs _).mp h).2)

/-- One initialization and one final probe per word, one update per
input edge, and one successful iteration per extracted bit. -/
def scans (n : Nat) (xs : List Nat) :=
  let a := pack n xs
  words n + xs.length + words n + ((List.range (words n)).map fun i => pops (read a i)).sum

theorem scans_eq (n : Nat) (xs : List Nat) :
    scans n xs = words n + xs.length + words n + (row n xs).length := by
  simp only [scans, pops_eq, row, List.length_flatMap, chunk, List.length_map]

theorem scan_bound (dense : words n ≤ xs.length) : scans n xs ≤ 4 * xs.length := by
  rw [scans_eq]
  have := length_le n xs
  omega

end Yulang.UnifiedInference.SccProjection.Sweep.Bitset
