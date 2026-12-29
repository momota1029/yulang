import Yulang.DeferredRegisters

namespace RegisterInitial
open Fresh Fresh.ScriptHandler Yulang.ResumerRegisters Yulang.DeferredRegisters
variable {α : Type}

/-- The extra representation always denotes the VM's initial false atom.
    Ordinary slots, even ones containing the same atom, may still be copied. -/
def read (initial : α) (slots : Cells (Option α)) : Cells α :=
  fun i => (slots i).getD initial

def put (slots : Cells α) (i : Nat) (value : α) : Cells α :=
  fun k => if k = i then value else slots k

theorem clear (initial : α) (slots : Cells (Option α)) (i : Nat) :
    read initial (put slots i none) = put (read initial slots) i initial := by
  funext k
  by_cases k = i <;> simp_all [read, put]

theorem change (initial : α) (slots : Cells (Option α)) (i : Nat) (f : α → α) :
    read initial (put slots i (some (f (read initial slots i)))) =
      put (read initial slots) i (f (read initial slots i)) := by
  funext k
  by_cases k = i <;> simp_all [read, put]

/-- Taking the saved value at the old destination still precedes the copy.
    A later replay observes the initial atom on a copy from an untouched slot. -/
theorem copy (initial : α) (slots : Cells (Option α)) (w : Span)
    (src dst : Nat) (untouched : slots src = none) (events : List (Event α)) :
    let live := read initial slots
    run w (transfer w ⟨live, .sparse []⟩ src dst) events =
      run w ⟨live, .dense (Snapshot.take w live)⟩ (.write dst initial :: events) := by
  dsimp
  have ok : Valid w (read initial slots) ⟨read initial slots, .sparse []⟩ := by
    simp [Valid]
  rw [transfer_exact _ ok]
  simp [read, untouched]

#print axioms clear
#print axioms change
#print axioms copy
end RegisterInitial
