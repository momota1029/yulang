import Yulang.UnifiedInference

/-! The pair-list cell in Y2 examples/config-file-text/config_read.yu.
    Each completed iteration skips the line or writes both columns.
    Inputs below are the outcomes of parsing, in source order. -/
namespace Yulang.UnifiedInference.EntryColumns

open Directed OperationalTyping InfiniteOperationalCorrespondence
open InfiniteRowHygiene (emptyRow)

variable {A : Type}

abbrev Columns (A : Type) := List A × List A

def pack (entries : List (A × A)) : Columns A :=
  (entries.map Prod.fst, entries.map Prod.snd)

def read (cols : Columns A) : List (A × A) := cols.1.zip cols.2

theorem read_pack (entries : List (A × A)) : read (pack entries) = entries := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    change entry :: read (pack rest) = _
    rw [ih]

/-- Zip alone would silently truncate a corrupt column. -/
theorem valid_iff (cols : Columns A) :
    (∃ entries, pack entries = cols) ↔ cols.1.length = cols.2.length := by
  constructor
  · rintro ⟨entries, rfl⟩
    simp [pack]
  · obtain ⟨keys, vals⟩ := cols
    change keys.length = vals.length → _
    induction keys generalizing vals with
    | nil =>
      cases vals with
      | nil => exact fun _ => ⟨[], rfl⟩
      | cons => simp
    | cons key keys ih =>
      cases vals with
      | nil => simp
      | cons val vals =>
        intro eq
        obtain ⟨entries, h⟩ := ih vals (Nat.succ.inj eq)
        exact ⟨(key, val) :: entries, by simp [pack] at h ⊢; exact h⟩

def write (cols : Columns A) : Option (A × A) → Columns A
  | none => cols
  | some (key, val) => (cols.1 ++ [key], cols.2 ++ [val])

theorem loop (lines : List (Option (A × A))) (before : List (A × A)) :
    lines.foldl write (pack before) = pack (before ++ lines.filterMap id) := by
  induction lines generalizing before with
  | nil => simp
  | cons line lines ih =>
    cases line with
    | none => exact ih before
    | some entry =>
      have hw : write (pack before) (some entry) = pack (before ++ [entry]) := by
        simp [pack, write]
      rw [List.foldl_cons, hw, ih]
      simp

/-- Both slots exist even if no line matches. No assumption about
    distinct keys, nonempty input or a fixed number of writes. -/
def collect (lines : List (Option (A × A))) : Columns A :=
  lines.foldl write ([], [])

theorem collect_eq (lines : List (Option (A × A))) :
    collect lines = pack (lines.filterMap id) := by
  exact loop lines []

theorem contents (lines : List (Option (A × A))) :
    read (collect lines) = lines.filterMap id := by
  rw [collect_eq, read_pack]

/-- Observe the final pairs as a finite product in the shared core.
    Both the pure instance and the observed result must agree with the
    filtered sequence, even when the keys repeat. -/
theorem observe (n : Nat) (Key : Type) [DecidableEq Key] (endValue : A)
    (lines : List (Option (A × A))) :
    let entries := read (collect lines)
    let view := orderedMap (fun _ : A × A => .pair .atom .atom) endValue
      (fun entry => Expr.pair (n := n) (Key := Key) (Γ := [])
        (.lit entry.1) (.lit entry.2)) entries
    Instance (infer (α := Empty) [] (.last view)) Empty.elim
        (orderedType (fun _ => .pair (.base .unit) (.base .unit)) (lines.filterMap id), emptyRow) ∧
      ∃ value, eval Env.nil view = .pure value ∧
        readOrdered (fun _ => .pair .atom .atom) (fun _ pair => (pair.1, pair.2))
          entries value = lines.filterMap id := by
  rw [contents]
  constructor
  · apply orderedMap_infer
    intro entry _
    let unit := Inference.Comp.pure (Model n Key) (.base .unit)
    refine (infer_exact [] (.last _) Empty.elim _ [] (RecursiveEffects.EnvRel.nil _ _ _ _)).mpr ?_
    apply RecursiveEffects.Typing.pair (a := unit) (b := unit)
    · exact .lit ⟨.refl _, fun _ h => h⟩
    · exact .lit ⟨.refl _, fun _ h => h⟩
    · exact ⟨.refl _, fun _ h => h.elim id id⟩
  · have result := orderedMap_values (n := n) (Key := Key)
      (fun _ : A × A => .pair .atom .atom) endValue
      (fun entry => .pair (.lit entry.1) (.lit entry.2)) (fun _ pair => (pair.1, pair.2))
      id (lines.filterMap id) (fun entry _ => ⟨entry, rfl, rfl⟩)
    obtain ⟨v, run, h⟩ := result
    exact ⟨v, run, h.trans (List.map_id _)⟩

#guard collect ([none, none] : List (Option (String × String))) == ([], [])
#guard collect [none, some ("k", "a"), none, some ("k", "b")] == (["k", "k"], ["a", "b"])

end Yulang.UnifiedInference.EntryColumns
