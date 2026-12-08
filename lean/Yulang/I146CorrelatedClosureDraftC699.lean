import Yulang.I146LocalClosureControlsC699
import Yulang.I146CorrelatedLocalModelsC699

/-! Same constructor walk, extended local closing policy. No second
syntax recognizer or callback-specific code is inserted. -/
namespace Yulang.I146.C699.Local

open Yulang.I144.C690.Fragment (Program)
open Yulang.I142.C677 (Input)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Draft Port selectedDraft discarded)
open Yulang.I146.C698.Shared.Assembly.Ground (draft)
open Yulang.I141.C675 (Resolved)

def correlatedDraft : Program s n → Option (Draft n)
  | .family i => selectedDraft i.table i.ast
  | .ground i => (draft i).orElse (fun _ => Higher.draftWith closeWithValue i)

def correlatedDisplay (i : Program s n) : Option (Readback (Port n)) := do
  let draft ← correlatedDraft i
  checked draft.allowed draft.code

def returningBody : Resolved 1 :=
  .pair (.var 0) (.app (.var 0) (.lit .unit))

def discardedReturning : Input 1 := discarded returningBody

def escapingReturning : Input 1 := ⟨[],[],.lam
  (.pair (.lam returningBody) (.app (.var 0) (.lit .unit)))⟩

def outerDependent : Input 1 := ⟨[],[],.lam
  (.pair (.lam (.app (.var 1) (.var 0))) (.app (.var 0) (.lit .unit)))⟩

theorem returning_was_unselected :
    continuationDisplay (Program.ground (n := 1) escapingReturning) = none := rfl

theorem no_local_escape_in_capture_input :
    correlatedDisplay (Program.ground (n := 1) outerDependent) = none := rfl

theorem still_no_unguarded_self_call :
    correlatedDisplay (Program.ground (n := 1) stillDependent) = none := rfl

theorem correlated_family_unchanged (i : Yulang.I143.C689.SymbolicEntry.Input n) :
    correlatedDisplay (Program.family (s := s) i) = continuationDisplay (Program.family (s := s) i) := rfl

#guard (correlatedDisplay (Program.ground (n := 1) discardedReturning)).isSome
#guard (correlatedDisplay (Program.ground (n := 1) escapingReturning)).isSome
#guard (correlatedDisplay (Program.ground (n := 1) Yulang.I146.C698.Shared.Assembly.discardedBad)).isNone
#guard (correlatedDisplay (Program.ground (n := 1) Yulang.I144.C690.Controls.both)).isSome

end Yulang.I146.C699.Local
