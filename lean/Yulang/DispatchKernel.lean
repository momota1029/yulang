import Yulang.HandlerLookup
import Yulang.ActivationMask

/-!
The request-search kernel used by the script VM.

Read `guarantee` first. It combines correctness for arbitrary histories and
stacks with the bounded traversal. No successful test or supplied answer is
a premise. The stronger statement about *uncompressed* histories additionally
uses the transfer-table invariant (`fromTransfers`).
-/
namespace Yulang.DispatchKernel

open ActivationMask (Local state advance)
open HandlerLookup (Request Specification begin view)
open RequestCrossing (Frame)
open RequestDispatch (Stop)
open ClauseCursor (probe)

def start (q : Request) : Local :=
  ⟨.shared q.hidden, q.guards, (begin q).installed⟩

/-- Called with cursor zero on a fresh send and with the next absolute
index when the arm that accepted the operation declines its payload. -/
def seek (op : Nat) : Nat → Local → Nat → List Frame → Stop
  | _, x, seen, [] => ⟨seen, state x, none⟩
  | cursor, x, seen, f :: fs =>
    let next := advance op x f
    match probe op cursor (state next) f with
    | some c => ⟨seen + 1, state next, some c⟩
    | none => seek op 0 next (seen + 1) fs

def send (q : Request) (fs : List Frame) := seek q.op 0 (start q) 0 fs

theorem identical (op cursor : Nat) (x : Local) (seen : Nat) (fs : List Frame) :
    seek op cursor x seen fs = RequestDispatch.loop op cursor (state x) seen fs := by
  induction fs generalizing cursor x seen with
  | nil => rfl
  | cons f fs ih =>
    simp only [seek, RequestDispatch.loop, ← ActivationMask.advance_exact, ih]
    cases probe op cursor (state (advance op x f)) f <;> rfl

theorem equal (q : Request) (fs : List Frame) : send q fs = HandlerLookup.resolve q fs :=
  identical ..

/-- The charge is one per visited head and one per compared operation in
a live clause table. This counts neither copying registers nor mask work. -/
theorem guarantee (q : Request) (fs : List Frame) :
    Specification q.op 0 (view q) fs (send q fs) ∧
    RequestDispatch.work q.op 0 (begin q) fs ≤ RequestDispatch.budget 0 fs := by
  rw [equal]
  exact ⟨HandlerLookup.correct q fs, RequestDispatch.work_le ..⟩

theorem fromTransfers (q : Request) (fs : List Frame)
    (paths : List (CallbackDenial.GrantSource × CallbackTransferHistory.Route))
    (supplied : q.sources = paths.map Prod.fst)
    (valid : MeasuredRequest.routesValid q.parent paths = true) :
    Specification q.op 0
      (MeasuredRequest.init q.hidden q.guards (MeasuredRequest.fromRoutes q.parent paths))
      fs (send q fs) := by
  rw [equal]
  exact HandlerLookup.withRoutes q fs paths supplied valid

/-- A recorded observation fixes the result of the fast search, including
its retained state and activation depth, without recording intermediate
states in a production build. -/
theorem observation {op cursor : Nat} {x : Local} {fs : List Frame} {a : RequestSearch.Answer}
    (initial guards : List Nat)
    (ok : RequestSearch.check op initial guards (state x) cursor fs a = true) :
    seek op cursor x 0 fs = RequestDispatch.collapse 0 (state x) a := by
  rw [identical]
  exact RequestDispatch.checked initial guards ok

end Yulang.DispatchKernel
