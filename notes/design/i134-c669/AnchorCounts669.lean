import IncrementalFlat669

namespace Dots.I134.C669
open Dots.I134.C668

variable {I A B : Type}

def clearAnchor [DecidableEq I] (fixed : I → Option (List A)) (t : I) :
    I → Option (List A) := fun i => if i = t then none else fixed i

def forbids [DecidableEq A] (reach : I → I → Prop) [DecidableRel reach]
    (fixed : I → Option (List A)) (i : I) (a : A) (j : I) : Bool :=
  decide (reach i j) && (fixed j).any (fun row => decide (a ∉ row))

def conflicts [DecidableEq A] (vertices : List I) (reach : I → I → Prop) [DecidableRel reach]
    (fixed : I → Option (List A)) (i : I) (a : A) : Nat :=
  (vertices.filter (forbids reach fixed i a)).length

theorem forbids_exact [DecidableEq A] (reach : I → I → Prop) [DecidableRel reach]
    (fixed : I → Option (List A)) (i : I) (a : A) (j : I) :
    forbids reach fixed i a j = true ↔
      reach i j ∧ ∃ row, fixed j = some row ∧ a ∉ row := by
  unfold forbids
  cases fixed j <;> simp [Option.any]

theorem no_conflict_exact [DecidableEq A] (vertices : List I) (all : ∀ j, j ∈ vertices)
    (reach : I → I → Prop) [DecidableRel reach] (fixed : I → Option (List A)) (i : I) (a : A) :
    conflicts vertices reach fixed i a = 0 ↔
      ∀ j row, reach i j → fixed j = some row → a ∈ row := by
  classical
  simp only [conflicts,List.length_eq_zero_iff,List.filter_eq_nil_iff,forbids_exact]
  constructor
  · intro no j row ij eq
    exact Classical.byContradiction (fun missing => no j (all _) ⟨ij,row,eq,missing⟩)
  · intro yes j _ h
    obtain ⟨ij,row,eq,miss⟩ := h
    exact miss (yes j row ij eq)

theorem count_update_one {p q : I → Bool} {t : I} {δ : Bool}
    (xs : List I) (nd : xs.Nodup) (inList : t ∈ xs)
    (zero : p t = false) (write : q t = δ)
    (same : ∀ i, i ≠ t → q i = p i) :
    (xs.filter q).length = (xs.filter p).length + if δ then 1 else 0 := by
  induction xs with
  | nil => simp at inList
  | cons a as ih =>
    obtain ⟨notTail,distinct⟩ := List.nodup_cons.mp nd
    by_cases e : a = t
    · subst a
      have untouched : as.filter q = as.filter p := by
        apply List.filter_congr
        intro i hi
        exact same i (fun eq => notTail (eq ▸ hi))
      cases δ <;> simp [write,zero,untouched]
    · have h := ih distinct ((List.mem_cons.mp inList).resolve_left (Ne.symm e))
      by_cases p0 : p a = true <;> simp [same a e,p0,h,Nat.add_comm,Nat.add_left_comm]

def insertionPenalty [DecidableEq A] (reach : I → I → Prop) [DecidableRel reach]
    (i j : I) (a : A) (row : List A) : Nat :=
  if reach i j ∧ a ∉ row then 1 else 0

theorem insert_conflict_count [DecidableEq I] [DecidableEq A] (vertices : List I)
    (nd : vertices.Nodup) (reach : I → I → Prop) [DecidableRel reach] (fixed : I → Option (List A))
    (t : I) (mem : t ∈ vertices) (free : fixed t = none) (row : List A) (i : I) (a : A) :
    conflicts vertices reach (addAnchor fixed t row) i a =
      conflicts vertices reach fixed i a + insertionPenalty reach i t a row := by
  have old : forbids reach fixed i a t = false := by simp [forbids,free,Option.any]
  have changed : forbids reach (addAnchor fixed t row) i a t = decide (reach i t ∧ a ∉ row) := by
    simp [forbids,addAnchor,Option.any]
  have same : ∀ q, q ≠ t → forbids reach (addAnchor fixed t row) i a q =
      forbids reach fixed i a q := by
    intro q no
    simp [forbids,addAnchor,no]
  have h := count_update_one vertices nd mem old changed same
  simpa [conflicts,insertionPenalty] using h

theorem clear_restores_free [DecidableEq I] (fixed : I → Option (List A)) (t : I) :
    clearAnchor fixed t t = none := by simp [clearAnchor]

theorem clear_then_restore_same [DecidableEq I] (fixed : I → Option (List A))
    (t : I) (row : List A) (chosen : fixed t = some row) :
    addAnchor (clearAnchor fixed t) t row = fixed := by
  funext i
  by_cases e : i = t
  · simp [addAnchor,e,chosen]
  · simp [addAnchor,clearAnchor,e]

theorem clear_conflict_count [DecidableEq I] [DecidableEq A] (vertices : List I)
    (nd : vertices.Nodup) (reach : I → I → Prop) [DecidableRel reach] (fixed : I → Option (List A))
    (t : I) (mem : t ∈ vertices) (row : List A) (chosen : fixed t = some row) (i : I) (a : A) :
    conflicts vertices reach (clearAnchor fixed t) i a =
      conflicts vertices reach fixed i a - insertionPenalty reach i t a row := by
  have old := insert_conflict_count vertices nd reach (clearAnchor fixed t) t mem
    (clear_restores_free fixed t) row i a
  rw [clear_then_restore_same _ _ _ chosen] at old
  omega

theorem count_ceilings_same [DecidableEq A] [DecidableEq B] (palette : List A)
    (f : A → B) (vertices : List I) (all : ∀ j, j ∈ vertices)
    (reach : I → I → Prop) [DecidableRel reach] (fixed : I → Option (List A)) (display : I → List B) (i : I) :
    ceilingRow palette f vertices reach fixed display i =
      palette.filter (fun a => decide (f a ∈ display i ∧ conflicts vertices reach fixed i a = 0)) := by
  unfold ceilingRow
  apply List.filter_congr
  intro a p
  have h := ceiling_member palette f vertices all reach fixed display i a
  unfold ceilingRow at h
  simp only [List.mem_filter,p,true_and,← no_conflict_exact vertices all reach fixed i a] at h
  exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using h)

#print axioms forbids_exact
#print axioms no_conflict_exact
#print axioms count_update_one
#print axioms insert_conflict_count
#print axioms clear_restores_free
#print axioms clear_then_restore_same
#print axioms clear_conflict_count
#print axioms count_ceilings_same

end Dots.I134.C669
