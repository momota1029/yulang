import Yulang.I145ActualCodeComparisonC696
import Yulang.I143CapturedBatch689

namespace Yulang.I145.C696.Readback.CapturedCode
open Yulang.I143.C689.CapturedBatch
open Yulang.I143.C687.CapturedBoth (runResult closure thunk)
open Yulang.I143.C680.FreeAxisFamily (row)
open Yulang.I143.C679.LetEta (pure)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (TyTerm RowTerm CompTerm)
open Yulang.I142.C677 (Declarative)

/-- Positions in a readback environment, not new surface syntax. -/
inductive Slot where | captured | own (choice : Bool)

def slots (shared : Common.Row) : Slot → Computation
  | .captured => (.base .unit,shared)
  | .own choice => (.base .unit,row (key choice))

def siteRow (choice : Bool) : RowTerm Slot :=
  .join (.var .captured) (.var (.own choice))

def leaf (choice : Bool) : TyTerm Slot :=
  .arrow (.base .unit) .empty (.pair (.base .unit) (.base .unit)) (siteRow choice)

def tupleCode : List Bool → TyTerm Slot
  | [] => .base .unit
  | choice::rest => .pair (leaf choice) (tupleCode rest)

def batchCode (uses : List Bool) : CompTerm Slot :=
  ⟨.arrow (.arrow (.base .unit) .empty (.base .unit) (.var .captured))
    .empty (tupleCode uses) .empty,.empty⟩

theorem site_uses_only_own_row (shared : Common.Row) (choice : Bool) (p : Common.Occurrence) :
    (siteRow choice).eval Common.model (slots shared) p ↔ shared p ∨ row (key choice) p :=
  Iff.rfl

theorem tuple_eval (shared : Common.Row) (uses : List Bool) :
    (tupleCode uses).eval Common.model (slots shared) = tupleTy shared uses := by
  induction uses with
  | nil => rfl
  | cons b tail ih =>
    change Common.pair (closure shared (row (key b))).1 ((tupleCode tail).eval Common.model (slots shared)) = _
    rw [ih]
    rfl

theorem batch_eval (shared : Common.Row) (uses : List Bool) :
    (batchCode uses).eval Common.model (slots shared) = witnessed shared uses := by
  change pure (Common.arrow (thunk shared).1 Common.rowEmpty
    ((tupleCode uses).eval Common.model (slots shared)) Common.rowEmpty) = _
  rw [tuple_eval]
  rfl

theorem existing_code_for_every_capture (shared : Common.Row) (uses : List Bool) :
    Declarative (input uses) ((batchCode uses).eval Common.model (slots shared)) := by
  rw [batch_eval]
  exact all_uses shared uses

end Yulang.I145.C696.Readback.CapturedCode
