import Yulang.I144ConcreteFiniteCheckerC695

namespace Yulang.I144.C695
open C690.Fragment (Program)
open C690.Interface (Typed Residual)
open Yulang.I142.C677 (Input)
open CommonEffectRequestGeneration (Computation)

structure Checked (r : Receipt (Program.ground (s := s) (n := n) i)) where
  output : Computation
  before : r.before.Holds () output
  after : r.plan.Up () output

def stamp (i : Input s) (r : Receipt (Program.ground (n := n) i))
    (positive : C694.Positive i) : Checked r :=
  have fromSource : r.before.Holds () positive.val :=
    (C690.Rejection.deferred_models r.before () positive.val).mpr positive.property
  ⟨positive.val,fromSource,(r.models () positive.val).mp fromSource⟩

inductive Selected (i : Input s) (n : Nat) where
  | unchanged (value : View (Program.ground (n := n) i))
  | checked (r : Receipt (Program.ground (n := n) i)) (w : Checked r)

def Selected.view : Selected i n → View (Program.ground (n := n) i)
  | .unchanged old => old
  | .checked r _ => .resumed r

def attach (i : Input s) (old : View (Program.ground (n := n) i))
    (probe : Unit → Option (C694.Positive i)) : Selected i n :=
  match old with
  | .resumed r => match probe () with
    | none => .unchanged old
    | some p => .checked r (stamp i r p)
  | _ => .unchanged old

theorem attach_preserves_view (i : Input s) (old : View (Program.ground (n := n) i))
    (probe : Unit → Option (C694.Positive i)) :
    (attach i old probe).view = old := by
  cases old with
  | kept _ | certificate _ => rfl
  | resumed r => cases h : probe () <;> simp [attach,Selected.view,h]

def select (cut credit : Nat) (i : Input s) : Selected i n :=
  attach i (run (Program.ground (n := n) i)) (fun _ => (Concrete.probe cut credit i).2)

theorem selected_view_eq (cut credit : Nat) (i : Input s) :
    (select (n := n) cut credit i).view = run (.ground i) :=
  attach_preserves_view i _ _

theorem selected_actual_cert (cut credit : Nat) (i : Input s)
    (r : Receipt (Program.ground (n := n) i)) (w : Checked r)
    (selected : select cut credit i = .checked r w) :
    legacy (.ground i) = .deferred r.before ∧
      r.before.Holds () w.output ∧ r.plan.Up () w.output ∧ Typed (Program.ground (n := n) i) () w.output := by
  have runEq : run (Program.ground (n := n) i) = .resumed r := by
    rw [← selected_view_eq cut credit i,selected]
    rfl
  exact ⟨authentic i r runEq,w.before,w.after,
    (C690.Rejection.deferred_models r.before () w.output).mp w.before⟩

theorem wrong_legacy_status_no_selection (cut credit : Nat) (i : Input s)
    (no : ∀ r : Residual (Program.ground (n := n) i), legacy (.ground i) ≠ .deferred r)
    (r : Receipt (Program.ground (n := n) i)) (w : Checked r) :
    select cut credit i ≠ .checked r w :=
  fun h => no r.before (selected_actual_cert cut credit i r w h).1

end Yulang.I144.C695
