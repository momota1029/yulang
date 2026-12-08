import Yulang.I144ArrowMeetBoundaryC694

/-! The fixed C695 wrapper consumes an actual initial deferral. This
is not a replacement for the older *final* run or its status log. -/
namespace Yulang.I144.C695
open C690.Fragment (Program test F)
open C690.Interface (Valuation Typed Residual Admissible)
open Yulang.I142.C677 (Input)
open Yulang.I143.C687

structure Receipt (i : Program s n) where
  before : Residual i
  plan : C691.Scheme i
  models : ∀ v out, before.Holds v out ↔ plan.Up v out

inductive View (i : Program s n) where
  | kept (old : C690.Interface.Outcome i)
  | certificate (no : ∀ v out, ¬ Typed i v out)
  | resumed (value : Receipt i)

def View.plans : {i : Program s n} → View i → List (C691.Scheme i)
  | _,.kept before => before.results.map C691.lift
  | _,.certificate _ => []
  | _,.resumed receipt => [receipt.plan]

def View.rejects : {i : Program s n} → View i → Bool
  | _,.kept before => before.isRejected
  | _,.certificate _ => true
  | _,.resumed _ => false

def View.remaining : {i : Program s n} → View i → Option (Residual i)
  | _,.kept (.deferred r) => some r
  | _,_ => none

def legacy : (i : Program s n) → C690.Interface.Outcome i
  | .ground i => if test (Program.ground (n := n) i) then
      C690.EntryPoint.beginGround i
    else .deferred (C690.EntryPoint.original (.ground i))
  | .family i => C690.EntryPoint.run (.family i)

def makeReceipt (i : Input s) (r : Residual (Program.ground (n := n) i))
    (root : C693.GroundSchema.Root i) : Receipt (Program.ground (n := n) i) :=
  ⟨r,C693.GroundSchema.scheme i root,fun v out =>
    (C690.Rejection.deferred_models r v out).trans (C693.GroundSchema.plan_exact i root v out)⟩

def ground (i : Input s) (old : C690.Interface.Outcome (Program.ground (n := n) i)) :
    View (Program.ground (n := n) i) :=
  match old with
  | .deferred r =>
    if banned : test (Program.ground (n := n) i) && LiteralCallReject.check i then
      .certificate fun _ out h =>
        LiteralCallReject.check_exact_negative i (Bool.and_eq_true_iff.mp banned).2 ⟨out,h⟩
    else
      match C694.ArrowPilot.prepare i with
      | none => .kept old
      | some p => .resumed (makeReceipt i r p)
  | _ => .kept old

def run : (i : Program s n) → View i
  | .ground i => ground i (legacy (.ground i))
  | .family i => .kept (legacy (.family i))

def FixedExact : Prop :=
  ∀ {s n} (i : Input s) (r : Residual (Program.ground (n := n) i)),
    Admissible (Program.ground (n := n) i) → F (Program.ground (n := n) i) →
    legacy (.ground i) = .deferred r → C694.ArrowPilot.supported i = true →
    ∀ v out, Typed (Program.ground (n := n) i) v out ↔
      ∃ a ∈ (run (Program.ground (n := n) i)).plans, a.Up v out

def FixedPrincipal : Prop :=
  ∀ {s n} (i : Input s) (r : Residual (Program.ground (n := n) i)),
    Admissible (Program.ground (n := n) i) → F (Program.ground (n := n) i) →
    legacy (.ground i) = .deferred r → C694.ArrowPilot.supported i = true →
    (∃ v out, Typed (Program.ground (n := n) i) v out) →
    ∃ a ∈ (run (Program.ground (n := n) i)).plans,
      ∀ v out, Typed (Program.ground (n := n) i) v out ↔ a.Up v out

def FixedRejection : Prop :=
  ∀ {s n} (i : Program s n), (run i).rejects = true → ∀ v out, ¬ Typed i v out

end Yulang.I144.C695
