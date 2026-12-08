import Yulang.I144PositiveFrontContractC694

namespace Yulang.I144.C694
open C690.Fragment (Program test)
open C690.Interface (Typed)
open Yulang.I142.C677 (Input)
open C693.GroundSchema (safeHandlers)
open C693.GroundSchema.Plus (supported generate)

theorem frozen_equality : FrozenEquality := by
  intro s n i probe
  unfold frozenGround
  split
  · next h =>
    have oldGuard : safeHandlers i = false := by
      simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    have inside : test (Program.ground (n := n) i) = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    have eligible : supported i = true := (Bool.and_eq_true_iff.mp h).2
    split
    · rfl
    · next cert result =>
      have priorAccepts : (C693.GroundSchema.run (Program.ground (n := n) i)).rejects = false := by
        apply Bool.eq_false_iff.mpr
        intro rejected
        have typed : Typed (Program.ground (n := n) i) () cert.val := cert.property
        exact C693.GroundSchema.rejects_safe _ _ rejected () _ typed
      split
      · rfl
      · next plan built =>
        simp [C693.GroundSchema.Plus.run,C693.GroundSchema.Plus.atGround,
          oldGuard,priorAccepts,inside,eligible,built]
  · rfl

theorem failure_is_prior (i : Input s) :
    frozenGround (n := n) i (fun _ => none) = C693.GroundSchema.Plus.run (.ground i) :=
  frozen_equality i (fun _ => none)

theorem eligible_positive (i : Input s) (probe : Unit → Option (Positive i))
    (q : Positive i) (positive : probe () = some q)
    (guard : (!safeHandlers i && test (Program.ground (n := n) i) && supported i) = true)
    (p : C693.GroundSchema.Root i) (built : generate i = some p) :
    frozenGround (n := n) i probe = .guarded i p := by simp [frozenGround,positive,guard,built]

end Yulang.I144.C694
