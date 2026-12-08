import Yulang.I146BatchEagerEquationC701
import Yulang.I146BatchPublishedModelsC700

/-! Actual whole guarded traversal, with the concrete already-proved
lexical setup separated from the arbitrary tail of uses. -/
namespace Yulang.I146.C701.Eager

open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft base)
open Yulang.I146.C698.Shared.Assembly.Higher (termSize finish allowedValue)
open Yulang.I146.C699.Local.Higher (State Val)
open Yulang.I146.C699.Local (closeWithValue)
open Yulang.I146.C699.Local.Monomorphic.Run (evaluate reify draftWith)
open Yulang.I146.C700.Batch
open Yulang.I143.C687.CapturedBoth (runAST useAST)
open Yulang.I143.C689.CapturedBatch (tuple input index)
open Yulang.I144.C693.GenericFamily (pureValue)

def start : State 1 := ⟨base,0,[],[],[]⟩
def parent : List (Val 1 1) := [.code (.var rootName)]

theorem eager_saved_rhs (j : Nat) :
    evaluate signatures closeWithValue (j+14) parent runAST start =
      some (capturedValue,before 0 0 [] true) := rfl

theorem eager_probe_rolls_back (j : Nat) :
    finishSaved signatures closeWithValue (j+14) capturedValue (before 0 0 [] true) =
      before 0 0 [] true :=
  lookahead_does_not_consume_capture j

theorem let_entry_exact (j : Nat) (body : Resolved 1) :
    evaluate signatures closeWithValue (j+15) parent (.letE runAST body) start =
      evaluate signatures closeWithValue (j+14) captured body (before 0 0 [] true) := by
  have H : pureValue runAST = true := rfl
  exact lexical_eager_reruns_with_the_actual_binding signatures closeWithValue (j+14) parent start
    (before 0 0 [] true) (before 0 0 [] true) runAST body capturedValue H
    (eager_saved_rhs j) (eager_probe_rolls_back j)

theorem full_finite_stream (uses : List Bool) (extra : Nat) :
    evaluate signatures closeWithValue (extra+uses.length+15) parent (.letE runAST (tuple uses)) start =
      some (.code (tupleCode uses 0),endState uses 0 0 [] true) :=
  (let_entry_exact (extra+uses.length) (tuple uses)).trans
    (evaluate_tuple_stream uses extra 0 0 [] true (fun _ missing => by cases missing))

theorem no_unprinted_values (uses : List Bool) (j : Nat) :
    allowedValue (tupleCode uses j).ty = true := by
  induction uses generalizing j with
  | nil => rfl
  | cons b tail ih =>
    change (true && allowedValue (tupleCode tail (j+2)).ty) = true
    exact ih _

theorem tuple_cost (uses : List Bool) : termSize (tuple uses) = 1+7*uses.length := by
  induction uses with
  | nil => rfl
  | cons b tail ih =>
    have k : termSize (useAST (index b)) = 6 := by cases b <;> rfl
    change 1+termSize (useAST (index b))+termSize (tuple tail) = _
    rw [k,ih]
    simp
    omega

theorem fixed_budget_suffices (uses : List Bool) :
    ∃ extra, termSize (.letE runAST (tuple uses)) * 4 + 4 = extra + uses.length + 15 := by
  change ∃ extra, (1+8+termSize (tuple uses)) * 4 + 4 = _
  rw [tuple_cost]
  have needed : uses.length + 15 ≤ (1+8+(1+7*uses.length))*4 + 4 := by omega
  refine ⟨(1+8+(1+7*uses.length))*4+4 - (uses.length+15),?_⟩
  omega

end Yulang.I146.C701.Eager
