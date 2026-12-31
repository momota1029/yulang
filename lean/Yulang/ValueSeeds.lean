import Yulang.ValueBounds

/-!
# Recovering lower bounds from a sparse reverse search

The index stores the original position with every occurrence. A query
looks up only the visited variables. Merge the selected nonempty buckets
in a balanced tree, since each bucket already has its own order. No type
equality is needed and repeated contributions retain their multiplicity.
-/
namespace Yulang.ValueBounds.SeedIndex

open StructuralBase
variable {n : Nat} {R : Type u}
local notation "E" => Ty R × Fin n
local notation "Item" => Nat × Ty R

abbrev Index (n : Nat) (R : Type u) := Std.TreeMap (Fin n) (List (Nat × Ty R))

private def fill : List E → Nat → Index n R → Index n R
  | [], _, idx => idx
  | (t, i) :: xs, pos, idx =>
    fill xs (pos + 1) (idx.alter i fun old => some ((pos, t) :: old.getD []))

def build (entries : List E) : Index n R := fill entries 0 ∅

private def before (x y : Item) := decide (x.1 ≤ y.1)

private def fuse (groups : List (List Item)) : List Item :=
  match groups with
  | [] => []
  | [g] => g
  | a :: b :: tail =>
    let groups := a :: b :: tail
    let k := groups.length / 2
    (fuse (groups.take k)).merge (fuse (groups.drop k)) before
termination_by groups.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

private def gather (idx : Index n R) (is : List (Fin n)) : List (List Item) :=
  is.filterMap fun i => idx[i]?.map List.reverse

def select (idx : Index n R) (seen : Std.TreeSet (Fin n)) : List (Ty R) :=
  if idx.isEmpty then [] else (fuse (gather idx seen.toList)).map Prod.snd

private def marked (is : List (Fin n)) : List E → Nat → List Item
  | [], _ => []
  | (t, i) :: xs, p =>
    if i ∈ is then (p, t) :: marked is xs (p + 1) else marked is xs (p + 1)

private theorem bucket (xs : List E) (p : Nat) (idx : Index n R) (i : Fin n) :
    ((fill xs p idx)[i]?.getD []).reverse =
      (idx[i]?.getD []).reverse ++ marked [i] xs p := by
  induction xs generalizing p idx with
  | nil => simp [fill, marked]
  | cons e xs ih =>
    obtain ⟨t, j⟩ := e
    rw [fill, ih, marked]
    by_cases h : j = i
    · subst j
      simp
    · simp [Std.TreeMap.getElem?_alter, h]

private theorem marked_nil (xs : List E) (p : Nat) : marked [] xs p = [] := by
  induction xs generalizing p with
  | nil => rfl
  | cons e xs ih => cases e; simp [marked, ih]

private theorem split_marked (xs : List E) (p : Nat) (i : Fin n) (is : List (Fin n))
    (h : i ∉ is) :
    (marked [i] xs p ++ marked is xs p).Perm (marked (i :: is) xs p) := by
  induction xs generalizing p with
  | nil => exact .rfl
  | cons e xs ih =>
    obtain ⟨t, j⟩ := e
    by_cases eq : j = i
    · subst j
      simp only [marked, List.mem_cons, true_or, ↓reduceIte, h,
        List.cons_append]
      exact (ih _).cons _
    · by_cases mem : j ∈ is
      · simp only [marked, List.mem_cons, eq, mem, false_or, ↓reduceIte]
        exact List.perm_middle.trans ((ih _).cons _)
      · simpa [marked, eq, mem] using ih (p + 1)

private theorem gather_perm (xs : List E) (is : List (Fin n)) (nd : is.Nodup) :
    (gather (build xs) is).flatten.Perm (marked is xs 0) := by
  induction is with
  | nil => rw [marked_nil]; exact .rfl
  | cons i is ih =>
    obtain ⟨notin, nd⟩ := List.nodup_cons.mp nd
    apply List.Perm.trans _ (split_marked xs 0 i is notin)
    have h : ((build xs)[i]?.getD []).reverse = marked [i] xs 0 := by
      simpa [build] using bucket xs 0 ∅ i
    rw [← h]
    cases e : (build xs)[i]? with
    | none => simpa [gather, e] using ih nd
    | some g => simpa [gather, e] using (ih nd).append_left g.reverse

private theorem marked_order (xs : List E) (is : List (Fin n)) (p : Nat) :
    (∀ y ∈ marked is xs p, p ≤ y.1) ∧ (marked is xs p).Pairwise (fun a b => a.1 < b.1) := by
  induction xs generalizing p with
  | nil => simp [marked]
  | cons e xs ih =>
    obtain ⟨t, i⟩ := e
    obtain ⟨bound, sorted⟩ := ih (p + 1)
    rw [marked]
    split
    · rw [List.forall_mem_cons, List.pairwise_cons]
      exact ⟨⟨Nat.le_refl _, fun y hy => Nat.le_of_succ_le (bound y hy)⟩, bound, sorted⟩
    · exact ⟨fun y hy => Nat.le_of_succ_le (bound y hy), sorted⟩

private theorem gather_order (xs : List E) (is : List (Fin n)) :
    ∀ g ∈ gather (build xs) is, g.Pairwise (fun x y => before x y = true) := by
  intro g h
  obtain ⟨i, _, eq⟩ := List.mem_filterMap.mp h
  obtain ⟨ts, hit, rfl⟩ := Option.map_eq_some_iff.mp eq
  have h : ts.reverse = marked [i] xs 0 := by
    simpa [← show build xs = fill xs 0 ∅ from rfl, hit] using bucket xs 0 ∅ i
  rw [h]
  exact (marked_order xs [i] 0).2.imp fun lt => decide_eq_true (Nat.le_of_lt lt)

private theorem fuse_spec (gs : List (List Item))
    (sorted : ∀ g ∈ gs, g.Pairwise (fun x y => before x y = true)) :
    (fuse gs).Perm gs.flatten ∧ (fuse gs).Pairwise (fun x y => before x y = true) := by
  induction gs using fuse.induct with
  | case1 => simp [fuse]
  | case2 g => simpa [fuse] using sorted g (by simp)
  | case3 a b tail groups k left right =>
    obtain ⟨pl, sl⟩ := left (fun g hg => sorted g (List.mem_of_mem_take hg))
    obtain ⟨pr, sr⟩ := right (fun g hg => sorted g (List.mem_of_mem_drop hg))
    rw [fuse]
    constructor
    · apply (List.merge_perm_append before).trans
      have both := pl.append pr
      rw [← List.flatten_append, List.take_append_drop] at both
      exact both
    · apply List.pairwise_merge _ _ _ _ sl sr
      · intro x y z
        simp only [before, decide_eq_true_eq]
        exact Nat.le_trans
      · intro x y
        simp only [before, Bool.or_eq_true, decide_eq_true_eq]
        exact Nat.le_total ..

private theorem same_index (xs : List Item) (ord : xs.Pairwise (fun a b => a.1 < b.1))
    {x y : Item} (hx : x ∈ xs) (hy : y ∈ xs) (eq : x.1 = y.1) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    obtain ⟨bound, tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hx with rfl | mx <;> rcases List.mem_cons.mp hy with rfl | my
    · rfl
    · exact False.elim ((Nat.ne_of_lt (bound _ my)) eq)
    · exact False.elim ((Nat.ne_of_lt (bound _ mx)) eq.symm)
    · exact ih tail mx my

private theorem in_order (xs : List E) (is : List (Fin n)) (nd : is.Nodup) :
    fuse (gather (build xs) is) = marked is xs 0 := by
  obtain ⟨perm, sorted⟩ := fuse_spec _ (gather_order xs is)
  have same := perm.trans (gather_perm xs is nd)
  have order := (marked_order xs is 0).2
  apply same.eq_of_pairwise _ sorted (order.imp fun lt => decide_eq_true (Nat.le_of_lt lt))
  intro a b ha hb l r
  exact same_index _ order (same.mem_iff.mp ha) hb
    (Nat.le_antisymm (of_decide_eq_true l) (of_decide_eq_true r))

private theorem marked_values (xs : List E) (seen : Std.TreeSet (Fin n)) (p : Nat) :
    (marked seen.toList xs p).map Prod.snd =
      xs.filterMap (fun e => if e.2 ∈ seen then some e.1 else none) := by
  induction xs generalizing p with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨x, i⟩ := e
    by_cases h : i ∈ seen <;> simp [marked, Std.TreeSet.mem_toList, h, ih]

theorem select_build (entries : List E) (seen : Std.TreeSet (Fin n)) :
    select (build entries) seen =
      entries.filterMap (fun e => if e.2 ∈ seen then some e.1 else none) := by
  have nd : seen.toList.Nodup := Std.TreeMap.nodup_keys (t := seen.inner)
  rw [← marked_values entries seen 0, ← in_order entries _ nd, select]
  split
  · rename_i empty
    have no : gather (build entries) seen.toList = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro i _
      rw [Std.TreeMap.getElem?_of_isEmpty empty]
      rfl
    rw [no, fuse]
    rfl
  · rfl

end Yulang.ValueBounds.SeedIndex
