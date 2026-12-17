import Yulang.ClauseCursor

/-!
Stream the immutable heads once, starting at a possibly nonzero cursor.
Only the certificate checker constructs a list of visits. The VM keeps
the current state, the skipped stack prefix needed for resumption and
a clause cursor. Equal static owner IDs do not identify equal positions.

`dispatch_iff` specifies both the selected occurrence and the state to
retain on a miss, a host effect or a guard retry. `work_le` counts window
heads and inspected clauses. It does not charge payload evaluation, mask
updates, snapshot traffic or the body of a continuation as one instruction.
-/
namespace Yulang.RequestDispatch

open RequestCrossing (Frame State advance)
open RequestSearch (Answer Choice Select)
open ClauseCursor (probe)

/-- `seen` distinguishes recursive activations that share the same code. -/
structure Stop where
  seen : Nat
  state : State
  choice : Option Choice
  deriving DecidableEq

def loop (op : Nat) : Nat → State → Nat → List Frame → Stop
  | _, s, seen, [] => ⟨seen,s,none⟩
  | start, s, seen, head :: rest =>
    let next := advance op s head
    match probe op start next head with
    | none => loop op 0 next (seen + 1) rest
    | some c => ⟨seen + 1,next,some c⟩

def dispatch (op start : Nat) (s : State) (fs : List Frame) := loop op start s 0 fs

def collapse (seen : Nat) (s : State) (a : Answer) : Stop :=
  ⟨seen + a.1.length, a.1.foldl (fun _ visit => visit.2) s, a.2⟩

variable {op start : Nat} {s : State} {fs : List Frame} {a : Answer}

/-- For every derivation, the fast loop returns its unique observable
result. The depth counts the matching activation if one was found. -/
theorem refine (proof : Select op start s fs a) (seen : Nat) :
    loop op start s seen fs = collapse seen s a := by
  induction proof generalizing seen with
  | endOfStack => rfl
  | found ok =>
    simp [loop, (ClauseCursor.first ..).mpr ok, collapse]
  | skip no _ ih =>
    simp [loop, (ClauseCursor.miss ..).mpr no, ih, collapse, Nat.add_assoc, Nat.add_comm 1]

theorem equivalent (op start : Nat) (s : State) (fs : List Frame) :
    dispatch op start s fs = collapse 0 s (RequestSearch.search op start s fs) :=
  refine (RequestSearch.search_iff.mp rfl) _

theorem dispatch_iff (stop : Stop) :
    dispatch op start s fs = stop ↔ ∃ a, Select op start s fs a ∧ collapse 0 s a = stop := by
  constructor
  · rintro rfl
    exact ⟨_, RequestSearch.search_iff.mp rfl, (equivalent ..).symm⟩
  · rintro ⟨_, proof, rfl⟩
    exact refine proof 0

theorem checked (initial guards : List Nat)
    (ok : RequestSearch.check op initial guards s start fs a = true) :
    dispatch op start s fs = collapse 0 s a :=
  refine (RequestSearch.check_iff.mp ok).2 _

/-- The actual reads for `probe`. No clause is inspected for a hidden
handler, an inactive delimiter or a procedure crossing. -/
def comparisons (op start : Nat) (s : State) (f : Frame) : Nat :=
  match f.mode with
  | .active cs =>
    if s.hidden.contains f.owner then 0 else ClauseCursor.reads op (cs.drop start)
  | _ => 0

def capacity (start : Nat) (f : Frame) : Nat :=
  match f.mode with
  | .active cs => cs.length - start
  | _ => 0

def budget : Nat → List Frame → Nat
  | _, [] => 0
  | start, f :: fs => 1 + capacity start f + budget 0 fs

def work (op : Nat) : Nat → State → List Frame → Nat
  | _, _, [] => 0
  | start, s, f :: fs =>
    let next := advance op s f
    1 + comparisons op start next f +
      match probe op start next f with
      | none => work op 0 next fs
      | some _ => 0

theorem comparisons_le (op start : Nat) (s : State) (f : Frame) :
    comparisons op start s f ≤ capacity start f := by
  cases h : f.mode with
  | idle | shallow => simp [comparisons, capacity, h]
  | active cs =>
    simp only [comparisons, capacity, h]
    split
    · omega
    · exact ClauseCursor.reads_le ..

theorem work_le (op start : Nat) (s : State) (fs : List Frame) :
    work op start s fs ≤ budget start fs := by
  induction fs generalizing start s with
  | nil => exact Nat.le_refl 0
  | cons f fs ih =>
    specialize ih 0 (advance op s f)
    have bound := comparisons_le op start (advance op s f) f
    simp only [budget, work]
    cases probe op start (advance op s f) f <;> simp only <;> omega

/-- A failed arm can retry at the next index in the same table.
One head inspection is charged for the retry. The previous comparisons
plus the entire remaining clause budget still fit the original budget. -/
theorem retry_le {owner pc index : Nat} {cs : List RequestCrossing.Clause}
    (ok : probe op start s ⟨owner,.active cs⟩ = some (owner,index,pc)) :
    comparisons op start s ⟨owner,.active cs⟩ + budget (index+1) (⟨owner,.active cs⟩ :: fs)
      = budget start (⟨owner,.active cs⟩ :: fs) := by
  simp only [probe] at ok
  split at ok
  · contradiction
  next live =>
    have bound := (ClauseCursor.retry_budget ok).2.2
    simp only [comparisons, ite_eq_right live, capacity, budget]
    omega

end Yulang.RequestDispatch
