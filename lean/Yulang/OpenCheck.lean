import Yulang.OpenPolarity
import Yulang.ValueGrouped

/-!
# Checking an open block at a given valuation

Interpret each term once per occurrence and compare the whole rectangle.
Reversing the demands during evaluation lets the left fold in Grouped.meet
restore their original order. A row block requires only the row assignment.
-/
namespace Yulang.OpenGraph

open Inference SignedStructural
open StructuralDecisions (checkSigned checkSigned_exact)
open ValueBounds (joinTypes joinTypes_le_iff)
open ValueBounds.Grouped (meet meet_iff)
open TypeConstraintGraph (rowEval rowEval_eq)

variable {m d : Nat} {K : Type}
local notation "V" => Fin m → Comp (model d K)
local notation "R" => Fin m → Directed.Row d K

private theorem demands (ρ : V) (xs : List (TyTerm (Fin m))) (acc : List (Ty d K)) :
    xs.foldl (fun ts x => value ρ x :: ts) acc = (xs.map (value ρ)).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- A row lookup must not trigger a value query at the same index. -/
def splitValue (r : R) (v : Fin m → Ty d K) : TyTerm (Fin m) → Ty d K
  | .var i => v i
  | .base b => .base b
  | .bottom => .bottom
  | .top => .top
  | .union x y => .union (splitValue r v x) (splitValue r v y)
  | .inter x y => .inter (splitValue r v x) (splitValue r v y)
  | .pair x y => .pair (splitValue r v x) (splitValue r v y)
  | .emptyRecord => .emptyRecord
  | .record i x y => .record i (splitValue r v x) (splitValue r v y)
  | .variant i x => .variant i (splitValue r v x)
  | .arrow x u y w =>
    .arrow (splitValue r v x) (rowEval [] List.append r u)
      (splitValue r v y) (rowEval [] List.append r w)

theorem splitValue_eq (r : R) (v : Fin m → Ty d K) : splitValue r v = value (assign r v) := by
  have rows (t : RowTerm (Fin m)) :
      rowEval [] List.append r t = t.eval (model d K) (assign r v) :=
    rowEval_eq (model d K) r v t
  funext t
  unfold value
  induction t <;> simp only [splitValue, TyTerm.eval, *] <;> rfl

variable [DecidableEq K]

def Job.check (r : R) (v : Fin m → Ty d K) (j : Job m) : Bool :=
  j.left.isEmpty || j.right.isEmpty ||
    checkSigned (joinTypes (j.left.map (splitValue r v)))
      (meet (j.right.foldl (fun ts x => splitValue r v x :: ts) []))

theorem Job.check_exact (r : R) (v : Fin m → Ty d K) (j : Job m) :
    j.check r v = true ↔ j.holds (assign r v) := by
  rw [Job.check, splitValue_eq]
  rw [Bool.or_eq_true]
  apply Iff.trans (or_iff_right_of_imp ?_)
  · rw [checkSigned_exact, demands, List.append_nil]
    apply Iff.trans (joinTypes_le_iff RowLe _ _)
    simp only [List.forall_mem_map, meet_iff, List.mem_reverse, Job.holds, Cross]
  · rw [Bool.or_eq_true, List.isEmpty_iff, List.isEmpty_iff]
    rintro (h | h)
    · rw [h, List.map_nil, joinTypes, checkSigned_exact]
      exact .bottom _
    · rw [h, List.foldl_nil, meet, checkSigned_exact]
      exact .top _

def Rows.check (r : R) (q : Rows m) : Bool :=
  q.left.isEmpty || q.right.isEmpty ||
    StructuralDecisions.Batch.rows (q.left.map (rowEval [] List.append r))
      (q.right.map (rowEval [] List.append r))

theorem Rows.check_rowCross (ρ : V) (q : Rows m) :
    q.check (fun i => (ρ i).2) = true ↔ RowCross ρ q.left q.right := by
  have same (t : RowTerm (Fin m)) :
      rowEval [] List.append (fun i => (ρ i).2) t = t.eval (model d K) ρ :=
    rowEval_eq (model d K) (fun i => (ρ i).2) (fun i => (ρ i).1) t
  simp only [Rows.check, Bool.or_eq_true, List.isEmpty_iff,
    StructuralDecisions.Batch.rows_exact, List.forall_mem_map, same, RowCross]
  apply or_iff_right_of_imp
  rintro (h | h) <;> simp [h]

theorem Rows.check_exact (r : R) (v : Fin m → Ty d K) (q : Rows m) :
    q.check r = true ↔ q.holds (fun i => (v i, r i)) :=
  Rows.check_rowCross (fun i => (v i, r i)) q

end Yulang.OpenGraph
