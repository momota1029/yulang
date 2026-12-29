import Yulang.DeferredRegisters

/-! A checked private scalar assignment can read only the earlier prefix. -/
open Fresh Fresh.ScriptHandler Yulang.ResumerRegisters Yulang.DeferredRegisters
namespace PrefixTransfer
variable {α : Type}

def put (w : Span) (s : State α) (src dst : Nat) : State α :=
  ⟨fun i => if i = dst then s.live src else s.live i, record w s dst⟩

theorem earlier (w : Span) (s : State α) {src dst : Nat} (lt : src < dst) :
    put w s src dst = transfer w s src dst := by
  simp [put, transfer, Nat.ne_of_lt lt]

theorem run_prefix {w : Span} {original : Cells α} (s : State α)
    (ok : Valid w original s) {src dst : Nat} (lt : src < dst) (events : List (Event α)) :
    run w (put w s src dst) events =
      run w ⟨s.live, .dense (Snapshot.take w original)⟩ (.write dst (s.live src) :: events) := by
  rw [earlier _ _ lt, transfer_exact s ok]

#print axioms earlier
#print axioms run_prefix
end PrefixTransfer
