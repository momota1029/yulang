import Yulang.I144ConcreteFiniteStabilityC695

namespace Yulang.I144.C695.Concrete.Controls
open Yulang.I142.C677 (Input)
open C690.Fragment (Program)
open C695.Controls (invariant arrow unsupported earlyReturned contradictionCall)

def selected (cut credit : Nat) (i : Input s) : Bool :=
  match C695.select (n := 1) cut credit i with
  | .checked _ _ => true
  | _ => false

theorem check_does_not_change_published_view (cut credit : Nat) (i : Input s) :
    (C695.select (n := 1) cut credit i).view = C695.run (Program.ground i) :=
  selected_view_eq cut credit i

theorem stable_found (cut credit more : Nat) (i : Input s) (w : C694.Positive i)
    (h : (Concrete.probe cut credit i).2 = some w) :
    Concrete.probe cut (credit+more) i =
      ((Concrete.probe cut credit i).1+more,some w) :=
  C694.Search.first_success_persists _ (builtin_finite cut i).1 credit more w h

theorem exhausted_catalogue_stays_empty (cut credit more : Nat) (i : Input s)
    (absent : (Concrete.probe cut credit i).2 = none) (spare : 0 < (Concrete.probe cut credit i).1) :
    Concrete.probe cut (credit+more) i =
      ((Concrete.probe cut credit i).1+more,none) := by
  have h := C694.Search.first_stable _ (builtin_finite cut i).1 credit more (Or.inl spare)
  change ((builtin cut i).first credit).2 = none at absent
  simpa only [Concrete.probe,C694.Search.shift,absent] using h

theorem returned_stays_unselected (i : Input s)
    (xs : List (C690.Interface.Scheme (Program.ground (n := 1) i)))
    (old : legacy (.ground i) = .returned xs) (cut credit : Nat) :
    C695.select (n := 1) cut credit i = .unchanged (.kept (.returned xs)) := by
  simp [C695.select,run,old,C695.attach,ground]

end Yulang.I144.C695.Concrete.Controls
