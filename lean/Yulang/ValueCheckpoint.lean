/-!
# A checkpoint for provisional value selection

Only scalar state may be overwritten. Edge rows may grow at their tail,
and the number of existing rows stays fixed. Tables with arbitrary edits
are part of the saved scalar state. This model does not check the write
set of a particular implementation.
-/
namespace Yulang.ValueCheckpoint

variable {n : Nat} {Values Fixed Result : Type}

structure State (n : Nat) (Values Fixed : Type) where
  rows : Fin n → List Nat
  values : Values
  fixed : Fixed

structure Saved (n : Nat) (Values : Type) where
  lengths : Fin n → Nat
  values : Values

def save (s : State n Values Fixed) : Saved n Values :=
  ⟨fun i => (s.rows i).length, s.values⟩

def restore (old : Saved n Values) (s : State n Values Fixed) : State n Values Fixed :=
  ⟨fun i => (s.rows i).take (old.lengths i), old.values, s.fixed⟩

def Extends (a b : State n Values Fixed) : Prop :=
  a.fixed = b.fixed ∧ ∀ i, ∃ tail, b.rows i = a.rows i ++ tail

theorem rollback {a b : State n Values Fixed} (ok : Extends a b) :
    restore (save a) b = a := by
  have rows : (fun i => (b.rows i).take (a.rows i).length) = a.rows := by
    funext i
    obtain ⟨tail, h⟩ := ok.2 i
    rw [h, List.take_left]
  unfold restore save
  simp only [rows, ← ok.1]

/-- A successful trial only licenses continuation. On a failed trial
replay the diagnostic path. Neither may observe the trial's writes. -/
theorem resume {a b : State n Values Fixed} (ok : Extends a b) (success : Bool)
    (proceed diagnose : State n Values Fixed → Result) :
    (if success then proceed else diagnose) (restore (save a) b) =
      (if success then proceed a else diagnose a) := by
  rw [rollback ok]
  cases success <;> rfl

end Yulang.ValueCheckpoint
