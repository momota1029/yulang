import Std

/-! §3.3. The C-call plan after resolving the callee's first domain.
    Named fields already form one explicit record. Only a completely
    empty argument list supplies a unit. Juxtaposition has no such step. -/
namespace Yulang.UnitCall

inductive Argument (α : Type) where
  | unit
  | record (fields : List (String × α))
  | other (value : α)

open Argument

def positions (optional : Bool) (args : List (Argument α)) : List (Argument α) :=
  match args with
  | [] => []
  | .record _ :: _ => args
  | _ => if optional then .record [] :: args else args

def plan (optional : Bool) (args : List (Argument α)) : List (Argument α) :=
  positions optional (if args.isEmpty then [.unit] else args)

/-- The same application stages, including any computation in a default,
    are seen by the evaluator in the same order. -/
theorem apply_unit (step : β → Argument α → β) (f : β) (optional : Bool) :
    (plan optional []).foldl step f =
    (plan optional [.unit]).foldl step f ∧
    (plan optional []).foldl step f =
      step (if optional then step f (.record []) else f) .unit := by
  cases optional <;> exact ⟨rfl, rfl⟩

theorem explicit_record (optional : Bool) (fields : List (String × α)) (args : List (Argument α)) :
    plan optional (.record fields :: args) = .record fields :: args := rfl

end Yulang.UnitCall
