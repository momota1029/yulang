import Std

/-!
# Connected components by moving the smaller class

The owner vector provides constant-time lookup. A second vector contains
the members of each class and a cached cardinality. On a link we visit
only the smaller list, changing each owner and prepending that member
to the larger list in one pass. Passing the state linearly allows Lean
to update the two vectors in place.
-/
namespace Yulang.Demand.Labels

variable {n : Nat}

structure Bucket (n : Nat) where
  members : List (Fin n)
  size : Nat
  length_eq : members.length = size
  unique : members.Nodup

structure State (n : Nat) where
  owners : Vector (Fin n) n
  buckets : Vector (Bucket n) n
  exact : ∀ i j : Fin n, i ∈ buckets[j.val].members ↔ owners[i.val] = j

def start (n : Nat) : State n where
  owners := Vector.ofFn id
  buckets := Vector.ofFn fun i => ⟨[i], 1, rfl, by simp⟩
  exact := by intro i j; simp

@[inline] def color (s : State n) (i : Fin n) : Fin n := s.owners[i.val]

theorem start_color (i : Fin n) : color (start n) i = i := by
  simp [color, start]

private def move (dest : Fin n) :
    List (Fin n) → List (Fin n) → Vector (Fin n) n → Vector (Fin n) n × List (Fin n)
  | [], ys, owners => (owners, ys)
  | x :: xs, ys, owners => move dest xs (x :: ys) (owners.set x.val dest)

private theorem move_owners (dest i : Fin n) (xs ys : List (Fin n)) (owners : Vector (Fin n) n) :
    (move dest xs ys owners).1[i.val] = if i ∈ xs then dest else owners[i.val] := by
  induction xs generalizing ys owners with
  | nil => simp [move]
  | cons x xs ih =>
    simp only [move, ih, Vector.getElem_set, Fin.val_inj, List.mem_cons]
    by_cases same : x = i
    · subst x; simp
    · simp [same, Ne.symm same]

private theorem move_members (dest : Fin n) (xs ys : List (Fin n)) (owners : Vector (Fin n) n) :
    (move dest xs ys owners).2 = xs.reverse ++ ys := by
  induction xs generalizing ys owners with
  | nil => simp [move]
  | cons x xs ih => simp [move, ih]

private theorem disjoint (s : State n) (p q : Fin n) (ne : p ≠ q) :
    (s.buckets[p.val].members.reverse ++ s.buckets[q.val].members).Nodup := by
  rw [List.nodup_append]
  refine ⟨?_, s.buckets[q.val].unique, ?_⟩
  · apply List.pairwise_reverse.mpr
    exact s.buckets[p.val].unique.imp (fun h => Ne.symm h)
  · intro i hi j hj eq
    subst j
    have hp := (s.exact i p).mp (List.mem_reverse.mp hi)
    exact ne (hp.symm.trans ((s.exact i q).mp hj))

private def merge (s : State n) (p q : Fin n) (ne : p ≠ q) : State n :=
  let src := s.buckets[p.val]
  let dst := s.buckets[q.val]
  let moved := move q src.members dst.members s.owners
  let empty : Bucket n := ⟨[], 0, rfl, by simp⟩
  let combined : Bucket n :=
    ⟨moved.2, src.size + dst.size,
      by simp [moved, move_members, src.length_eq, dst.length_eq],
      by simpa only [moved, move_members, src, dst] using disjoint s p q ne⟩
  { owners := moved.1
    buckets := (s.buckets.set p.val empty).set q.val combined
    exact := by
      intro i j
      simp only [Vector.getElem_set, Fin.val_inj, moved, move_owners, src, s.exact]
      by_cases jq : q = j
      · subst j
        by_cases hi : s.owners[i.val] = p <;> simp [combined, moved, move_members, src, dst, s.exact, hi]
      · by_cases jp : p = j
        · subst j
          by_cases hi : s.owners[i.val] = p <;> simp [jq, empty, hi]
        · simp only [jq, jp, ↓reduceIte, s.exact]
          split
          · rename_i eq
            simp [eq, jq, jp]
          · rfl }

private theorem merge_color (s : State n) (p q : Fin n) (ne : p ≠ q) (i : Fin n) :
    color (merge s p q ne) i = if color s i = p then q else color s i := by
  simp only [color, merge, move_owners, s.exact]
  split <;> simp_all

/-- Linking an already connected pair leaves both vectors untouched. -/
def link (s : State n) (i j : Fin n) : State n :=
  let p := color s i
  let q := color s j
  if eq : p = q then s
  else if s.buckets[p.val].size ≤ s.buckets[q.val].size then merge s p q eq
  else merge s q p (Ne.symm eq)

theorem link_eq (s : State n) (i j : Fin n) :
    color (link s i j) i = color (link s i j) j := by
  unfold link
  dsimp only
  split
  · assumption
  · rename_i ne
    split <;> simp [merge_color, ne, Ne.symm ne]

theorem link_keep (s : State n) (i j a b : Fin n) (h : color s a = color s b) :
    color (link s i j) a = color (link s i j) b := by
  unfold link
  dsimp only
  split
  · exact h
  · split <;> simp only [merge_color, h]

private theorem merge_refines (s : State n) (i j : Fin n) (ne : color s i ≠ color s j)
    (f : Fin n → Fin n) (h : ∀ a b, color s a = color s b → f a = f b)
    (e : f i = f j) (a b : Fin n)
    (same : color (merge s (color s i) (color s j) ne) a =
      color (merge s (color s i) (color s j) ne) b) : f a = f b := by
  rw [merge_color, merge_color] at same
  split at same <;> split at same
  · rename_i left right
    exact h a b (left.trans right.symm)
  · rename_i left _
    exact (h a i left).trans (e.trans (h j b same))
  · rename_i _ right
    exact (h a j same).trans (e.symm.trans (h i b right.symm))
  · exact h a b same

/-- Any coloring that respected the old classes and identifies the
endpoints also respects every new class. -/
theorem link_refines (s : State n) (i j : Fin n) (f : Fin n → Fin n)
    (h : ∀ a b, color s a = color s b → f a = f b) (e : f i = f j) :
    ∀ a b, color (link s i j) a = color (link s i j) b → f a = f b := by
  unfold link
  dsimp only
  split
  · exact h
  · rename_i ne
    split
    · exact merge_refines s i j ne f h e
    · exact merge_refines s j i (Ne.symm ne) f h e.symm

/-- The cached size of the vertex's current class. -/
def size (s : State n) (a : Fin n) : Nat := s.buckets[(color s a).val].size

theorem size_bounds (s : State n) (a : Fin n) : 0 < size s a ∧ size s a ≤ n := by
  unfold size
  rw [← Bucket.length_eq]
  refine ⟨List.length_pos_of_mem ((s.exact a _).mpr rfl), ?_⟩
  have le := s.buckets[(color s a).val].unique.length_le_of_subset
    (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)
  simpa using le

private theorem merge_size (s : State n) (p q a : Fin n) (ne : p ≠ q)
    (small : s.buckets[p.val].size ≤ s.buckets[q.val].size) :
    size s a ≤ size (merge s p q ne) a ∧
      (color (merge s p q ne) a ≠ color s a → 2 * size s a ≤ size (merge s p q ne) a) := by
  unfold size
  simp only [merge_color]
  by_cases hp : color s a = p
  · simp only [hp, ↓reduceIte, merge, Vector.getElem_set_self]
    omega
  · by_cases hq : color s a = q
    · simp only [hq, ne.symm, ↓reduceIte, merge, Vector.getElem_set_self]
      omega
    · simp [hp, merge, Fin.val_inj, Ne.symm hp, Ne.symm hq]

/-- A changed label at least doubles the size. Other vertices never
shrink. This bounds how often any vertex can be visited by the move. -/
theorem link_size (s : State n) (i j a : Fin n) :
    size s a ≤ size (link s i j) a ∧
      (color (link s i j) a ≠ color s a → 2 * size s a ≤ size (link s i j) a) := by
  unfold link
  dsimp only
  split
  · simp
  · rename_i ne
    split
    · exact merge_size s _ _ a ne (by assumption)
    · exact merge_size s _ _ a (Ne.symm ne) (by omega)

/-- A specification counter. Production links store no history. -/
def changes (a : Fin n) (s : State n) : List (Fin n × Fin n) → Nat
  | [] => 0
  | (i,j) :: es =>
    let t := link s i j
    let later := changes a t es
    if color t a = color s a then later else later + 1

private theorem changes_bound (a : Fin n) (s : State n) (es : List (Fin n × Fin n)) :
    2 ^ changes a s es * size s a ≤ n := by
  induction es generalizing s with
  | nil => simpa [changes] using (size_bounds s a).2
  | cons edge es ih =>
    obtain ⟨i,j⟩ := edge
    have next := ih (link s i j)
    obtain ⟨mono, twice⟩ := link_size s i j a
    rw [changes]
    split
    · exact Nat.le_trans (Nat.mul_le_mul_left _ mono) next
    · rename_i ne
      rw [Nat.pow_succ, Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (twice ne)) next

/-- Independent of the number and order of links, even with repeated
edges and links from a vertex to itself. -/
theorem changes_le_log (a : Fin n) (s : State n) (es : List (Fin n × Fin n)) :
    changes a s es ≤ n.log2 := by
  obtain ⟨pos, le⟩ := size_bounds s a
  apply (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le pos le))).mpr
  have h := Nat.mul_le_mul_left (2 ^ changes a s es) (show 1 ≤ size s a from pos)
  rw [Nat.mul_one] at h
  exact Nat.le_trans h (changes_bound a s es)

end Yulang.Demand.Labels
