import Yulang.DirectArrow

/-!
# Physical ports and the original order of stage declarations

DirectArrow handles a fresh equation. Here the data retained at a use of
that lemma is the stage triple, indexed by the number of real ports so
far. Newly discovered arrow shapes may belong to earlier real ports.
-/
namespace Yulang.UnifiedInference.DirectStages

abbrev Entry (α : Type) := Sum (Option α) α

variable {α : Type}

def keep : List (Entry α) → List (Option α)
  | [] => []
  | .inl p :: xs => p :: keep xs
  | .inr _ :: xs => keep xs

def holes (start : Nat) : List (Entry α) → List (Nat × α)
  | [] => []
  | .inl _ :: xs => holes (start+1) xs
  | .inr a :: xs => (start,a) :: holes start xs

def view : Entry α → Option α
  | .inl a => a
  | .inr a => some a

def merge (i : Nat) (ports : List (Option α)) (extra : List (Nat × α)) : List (Option α) :=
  match extra with
  | (j,a)::rest =>
    if i = j then some a :: merge i ports rest
    else match ports with
      | [] => []
      | p::ps => p :: merge (i+1) ps ((j,a)::rest)
  | [] => ports
termination_by ports.length + extra.length
decreasing_by all_goals simp <;> omega

theorem future (xs : List (Entry α)) (start : Nat) (p : Nat × α)
    (h : p ∈ holes start xs) : start ≤ p.1 := by
  induction xs generalizing start with
  | nil => simp [holes] at h
  | cons a xs ih =>
    cases a with
    | inl _ => exact Nat.le_trans (Nat.le_succ _) (ih _ h)
    | inr a =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_refl _
      · exact ih _ h

theorem size (xs : List (Entry α)) (start : Nat) :
    (keep xs).length + (holes start xs).length = xs.length := by
  induction xs generalizing start with
  | nil => rfl
  | cons a xs ih =>
    have h := ih (start + 1)
    have g := ih start
    cases a <;> simp [keep, holes] at * <;> omega

theorem recover (xs : List (Entry α)) (start : Nat) :
    merge start (keep xs) (holes start xs) = xs.map view := by
  induction xs generalizing start with
  | nil => simp [merge, holes, keep]
  | cons x xs ih =>
    cases x with
    | inr a =>
      change merge start (keep xs) ((start,a)::holes start xs) = some a :: xs.map view
      rw [merge.eq_def]; simp only [↓reduceIte, ih]
    | inl p =>
      change merge start (p::keep xs) (holes (start+1) xs) = p :: xs.map view
      rw [← ih (start+1)]
      cases e : holes (start+1) xs with
      | nil => simp [merge]
      | cons h t =>
        have ge := future xs (start+1) h (by rw [e]; simp)
        obtain ⟨j,a⟩ := h
        have ne : start ≠ j := by simp at ge; omega
        rw [merge, ite_eq_right ne]

theorem budget (xs : List (Entry α)) (cap base : Nat) :
    min cap (base + ((keep xs).length + (holes 0 xs).length) * 4) =
      min cap (base + xs.length * 4) := by rw [size]

theorem offset (xs : List (Entry α)) (start j : Nat) (h : start ≤ j) :
    (holes (j+1) xs).filter (fun p => decide (p.1 ≤ start)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  have g := future xs (j+1) x hx
  simp; omega

end Yulang.UnifiedInference.DirectStages
