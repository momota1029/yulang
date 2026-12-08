import Yulang.I144ActualResumeContractC695

namespace Yulang.I144.C695
open C690.Fragment (Program test F)
open C690.Interface (Valuation Typed Residual)
open Yulang.I142.C677 (Input)
open Yulang.I143.C687

theorem ground_returned_unchanged (i : Input s) (xs : List (C690.Interface.Scheme (Program.ground (n := n) i))) :
    ground i (.returned xs) = .kept (.returned xs) := rfl

theorem ground_refusal_unchanged (i : Input s)
    (bad : ∀ v out, ¬ Typed (Program.ground (n := n) i) v out) :
    ground i (.rejected bad) = .kept (.rejected bad) := rfl

theorem preserved_residual_from_actual (i : Input s) (old : Residual (Program.ground (n := n) i))
    (actual : legacy (.ground i) = .deferred old)
    (neg : (test (Program.ground (n := n) i) && LiteralCallReject.check i) = false)
    (missing : C694.ArrowPilot.prepare i = none) :
    run (Program.ground (n := n) i) = .kept (.deferred old) := by
  simp [run,actual,ground,neg,missing]

theorem authentic_ground (i : Input s) (old : C690.Interface.Outcome (Program.ground (n := n) i))
    (receipt : Receipt (Program.ground (n := n) i))
    (received : ground i old = .resumed receipt) :
    old = .deferred receipt.before := by
  cases old with
  | returned _ | rejected _ => contradiction
  | deferred r =>
    by_cases neg : (test (Program.ground (n := n) i) && LiteralCallReject.check i) = true
    · simp [ground,neg] at received
    · cases prep : C694.ArrowPilot.prepare i with
      | none => simp [ground,neg,prep] at received
      | some root =>
        have eq : makeReceipt (n := n) i r root = receipt :=
          View.resumed.inj (by simpa [ground,neg,prep] using received)
        cases eq
        rfl

theorem authentic (i : Input s) (receipt : Receipt (Program.ground (n := n) i))
    (received : run (Program.ground (n := n) i) = .resumed receipt) :
    legacy (.ground i) = .deferred receipt.before :=
  authentic_ground i _ receipt received

theorem refusal_sound : FixedRejection := by
  intro s n i rejected
  cases view : run i with
  | kept old =>
    rw [view] at rejected
    exact C690.Rejection.outcome_refutation old rejected
  | certificate no => exact no
  | resumed r => rw [view] at rejected; contradiction

theorem typed_no_ban (i : Input s) (inhab : ∃ v out, Typed (Program.ground (n := n) i) v out) :
    (test (Program.ground (n := n) i) && LiteralCallReject.check i) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨v,out,typed⟩ := inhab
  exact LiteralCallReject.check_exact_negative i (Bool.and_eq_true_iff.mp yes).2 ⟨out,typed⟩

theorem actual_resume (i : Input s) (old : Residual (Program.ground (n := n) i))
    (inside : F (Program.ground (n := n) i)) (actual : legacy (.ground i) = .deferred old)
    (supported : C694.ArrowPilot.supported i = true)
    (inhab : ∃ v out, Typed (Program.ground (n := n) i) v out) :
    ∃ root, C694.ArrowPilot.prepare i = some root ∧
      run (Program.ground (n := n) i) = .resumed (makeReceipt i old root) := by
  obtain ⟨p,yes⟩ := C694.ArrowPilot.prepare_covered i inside supported
  exact ⟨p,yes,by simp [run,actual,ground,typed_no_ban i inhab,yes]⟩

theorem fixed_principal : FixedPrincipal := by
  intro s n i r admitted inside prior supported inhab
  obtain ⟨root,_,found⟩ := actual_resume i r inside prior supported inhab
  rw [found]
  exact ⟨_,List.mem_singleton_self _,C693.GroundSchema.plan_exact i root⟩

theorem view_sound (i : Program s n) (p : C691.Scheme i) (v : Valuation i) (out)
    (typed : p.Up v out) : Typed i v out :=
  C691.indexed_up_sound i p v out typed

theorem fixed_exact : FixedExact := by
  intro s n i prior admitted inside h supported v out
  constructor
  · intro hT
    obtain ⟨a,ha,sem⟩ := fixed_principal i prior admitted inside h supported ⟨v,out,hT⟩
    exact ⟨a,ha,(sem v out).mp hT⟩
  · rintro ⟨a,_,covered⟩
    exact view_sound _ a v out covered

theorem genuine_handoff_models (i : Input s) (r : Receipt (Program.ground (n := n) i))
    (proof : run (Program.ground (n := n) i) = .resumed r) :
    legacy (.ground i) = .deferred r.before ∧
      ∀ v out, r.before.Holds v out ↔ r.plan.Up v out :=
  ⟨authentic i r proof,r.models⟩

end Yulang.I144.C695
