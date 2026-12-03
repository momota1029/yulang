import Yulang.GeneralDeclarativeI65I74SurfaceA2S5RootGuard606

/-! Validate a stop at the file entry. Binding to the actual original
call survives semantic equality of the return and item values. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open SurfaceA1Goal570 (itemType returned)
open DemandGate Payload

def checkGuardClaim (b : ByteArray) (q : Nat) (claim : GuardedOutcome) : Bool :=
  guardOriginalFirstProbe b q == some claim

theorem check_guarded_claim_recomputes_the_exact_file_result
    {b : ByteArray} {q : Nat} {claim : GuardedOutcome} :
    checkGuardClaim b q claim = true ↔ guardOriginalFirstProbe b q = some claim := by
  simp [checkGuardClaim]

theorem validated_prehead_stop_retains_its_original_call_and_item_port
    {b : ByteArray} {f : File} {q : Nat} {c : Call}
    {d : Demand} {outer : OuterRead} {step : Payload.Step}
    (auth : AuthoredFile b f) (call : CallAt f q c)
    (accepted : checkGuardClaim b q (.stopsAtRecursiveRoot d outer step) = true) :
    d.callOwner = q ∧ d.itemPort = itemType q ∧ step.sourcePort = itemType q ∧
      step.targetPort = returned step.recOwner ∧ step.sourcePort ≠ step.targetPort := by
  obtain ⟨p,ss,reached,result,seen,_,_,_,_,ran,meaning⟩ :=
    original_file_root_gate_precedes_the_ordinary_first_probe b f q c auth call
  have exactRun := check_guarded_claim_recomputes_the_exact_file_result.mp accepted
  have same := Option.some.inj (ran.symm.trans exactRun)
  subst seen
  cases reached with
  | none => exact False.elim meaning
  | some info =>
    obtain ⟨d',o⟩ := info
    cases result with
    | none => exact False.elim meaning
    | some bit =>
      cases bit with
      | false => exact False.elim meaning
      | true =>
        obtain ⟨sameD,sameOuter,rec,actualRead,root⟩ := meaning
        subst d'
        subst o
        obtain ⟨i,l,e,port,outerIs⟩ := rec
        subst outer
        obtain ⟨_,⟨w,whereStamp⟩,_,physical,_⟩ := root
        obtain ⟨_,_,original,_,authoredPort,_,_⟩ := whereStamp
        obtain ⟨step',read',shape,_,portAt,distinct,_,_⟩ := physical
        have stepEq := Option.some.inj (Option.some.inj (actualRead.symm.trans read'))
        have exactShape := stepEq.trans shape
        rw [exactShape]
        exact ⟨original,authoredPort,portAt,rfl,distinct⟩

theorem a_certified_prehead_stop_does_not_replay_at_another_call
    {b : ByteArray} {f : File} {q q' : Nat} {c c' : Call}
    {d : Demand} {outer : OuterRead} {step : Payload.Step}
    (auth : AuthoredFile b f) (call : CallAt f q c) (other : CallAt f q' c')
    (distinctCalls : q ≠ q')
    (checked : checkGuardClaim b q (.stopsAtRecursiveRoot d outer step) = true) :
    checkGuardClaim b q' (.stopsAtRecursiveRoot d outer step) = false := by
  cases take : checkGuardClaim b q' (.stopsAtRecursiveRoot d outer step) with
  | false => rfl
  | true =>
    have a := (validated_prehead_stop_retains_its_original_call_and_item_port auth call checked).1
    have otherCall := (validated_prehead_stop_retains_its_original_call_and_item_port auth other take).1
    exact False.elim (distinctCalls (a.symm.trans otherCall))

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PreHead
