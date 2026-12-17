import Std

/-!
# Which output rows can be identified inside an implementation? (§6.3)

Keys encode an operation's parent and operation number, ignoring display
names. Each child stands for a class of equal outputs after normalizing the
premises. A concrete bound only limits the possible keys. Nothing requires any
key in the bound to occur. Both judgments below quantify over arbitrary
assignments of finite rows, with no restrictions on the surrounding program.
-/

namespace Yulang.UnifiedInference.AssociatedRows

abbrev Keys := List Nat
abbrev Cap := Option Keys

inductive Term (ι : Type) where
  | fixed (keys : Keys)
  | child (id : ι)
  deriving DecidableEq

variable {ι : Type}

def Within (xs : Keys) (c : Cap) : Prop :=
  match c with
  | some limit => xs ⊆ limit
  | none => True

def Legal (cap : ι → Cap) (ξ : ι → Keys) := ∀ i, Within (ξ i) (cap i)

def read (ξ : ι → Keys) : Term ι → Keys
  | .fixed xs => xs
  | .child i => ξ i

def Same (cap : ι → Cap) (x y : Term ι) : Prop :=
  ∀ ξ, Legal cap ξ → ∀ op, op ∈ read ξ x ↔ op ∈ read ξ y

def Capped (cap : ι → Cap) (x : Term ι) (limit : Keys) : Prop :=
  ∀ ξ, Legal cap ξ → read ξ x ⊆ limit

theorem empty_legal (cap : ι → Cap) : Legal cap (fun _ => []) := by
  intro i
  cases h : cap i <;> simp [Within]

theorem fixed_same {cap : ι → Cap} {xs ys : Keys} :
    Same cap (.fixed xs) (.fixed ys) ↔ ∀ k, k ∈ xs ↔ k ∈ ys :=
  ⟨fun h => h _ (empty_legal _), fun h _ _ => h⟩

theorem empty_of_empty_cap {cap : ι → Cap} {i : ι} (h : cap i = some [])
    {ξ : ι → Keys} (ok : Legal cap ξ) : ξ i = [] := by
  have H := ok i
  simpa [h, Within] using H

variable [DecidableEq ι]

/-- Vary only one whole equivalence class. -/
def change (i : ι) (xs : Keys) := fun j => if j = i then xs else []

theorem change_legal {cap : ι → Cap} {i : ι} {xs : Keys} (h : Within xs (cap i)) :
    Legal cap (change i xs) := by
  intro j
  by_cases eq : j = i
  · subst j; simpa [change] using h
  · simpa [change, eq] using empty_legal cap j

omit [DecidableEq ι] in
theorem varies {cap : ι → Cap} {i : ι} (h : cap i ≠ some []) :
    ∃ k, Within [k] (cap i) := by
  cases e : cap i with
  | none => exact ⟨0, trivial⟩
  | some xs =>
    cases xs with
    | nil => exact (h e).elim
    | cons k tail => exact ⟨k, by simp [Within]⟩

theorem child_same {cap : ι → Cap} {i j : ι} :
    Same cap (.child i) (.child j) ↔ i = j ∨ cap i = some [] ∧ cap j = some [] := by
  constructor
  · intro h
    by_cases e : i = j
    · exact .inl e
    right
    constructor
    · apply Decidable.byContradiction; intro neq
      obtain ⟨k, ok⟩ := varies neq
      have hit := h _ (change_legal ok) k
      simp [read, change, Ne.symm e] at hit
    · apply Decidable.byContradiction; intro neq
      obtain ⟨k, ok⟩ := varies neq
      have hit := h _ (change_legal ok) k
      simp [read, change, e] at hit
  · rintro (rfl | ⟨h, h'⟩) ξ ok k
    · exact Iff.rfl
    · simp [read, empty_of_empty_cap h ok, empty_of_empty_cap h' ok]

theorem mixed_same {cap : ι → Cap} {i : ι} {xs : Keys} :
    Same cap (.child i) (.fixed xs) ↔ cap i = some [] ∧ xs = [] := by
  constructor
  · intro h
    have nil : xs = [] := by
      cases xs with
      | nil => rfl
      | cons k tail => have no := h _ (empty_legal _) k; simp [read] at no
    refine ⟨?_, nil⟩
    apply Decidable.byContradiction; intro neq
    obtain ⟨k, ok⟩ := varies neq
    have hit := h _ (change_legal ok) k
    simp [read, change, nil] at hit
  · rintro ⟨h, rfl⟩ ξ ok k
    simp [read, empty_of_empty_cap h ok]

def upper (cap : ι → Cap) : Term ι → Cap
  | .fixed xs => some xs
  | .child i => cap i

private theorem fresh (xs : Keys) : ∃ k, k ∉ xs := by
  cases xs with
  | nil => exact ⟨0, by simp⟩
  | cons a as =>
    let m := (a :: as).max (by simp)
    refine ⟨m + 1, fun hk => ?_⟩
    exact Nat.not_succ_le_self m (List.le_max_of_mem hk)

/-- No finite limit covers an arbitrary child. When there is a limit,
the whole bound itself is an admissible choice. -/
theorem capped_iff {cap : ι → Cap} {x : Term ι} {limit : Keys} :
    Capped cap x limit ↔ ∃ xs, upper cap x = some xs ∧ xs ⊆ limit := by
  cases x with
  | fixed xs =>
    exact ⟨fun h => ⟨xs, rfl, h _ (empty_legal _)⟩,
      by rintro ⟨_, eq, ok⟩; cases eq; exact fun _ _ => ok⟩
  | child i =>
    constructor
    · intro h
      cases e : cap i with
      | none =>
        obtain ⟨k, absent⟩ := fresh limit
        have ok : Within [k] (cap i) := by simp [Within, e]
        exact (absent (h _ (change_legal ok) (by simp [change, read]))).elim
      | some xs =>
        have ok : Within xs (cap i) := by simp [Within, e]
        exact ⟨xs, e, by simpa [change, read] using h _ (change_legal ok)⟩
    · rintro ⟨xs, eq, sub⟩ ξ ok
      have h := ok i
      change cap i = some xs at eq
      exact List.Subset.trans (by simpa [eq, Within] using h : ξ i ⊆ xs) sub

end Yulang.UnifiedInference.AssociatedRows
