import Yulang.GeneralDeclarativeI65I74SurfaceA2I134ProducerAnchors655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open C653 C654 I125Upper643 I133

def checkOpenedReceipt655 (files : List OriginalFile) (q : OriginalOccurrence)
    (v : FinalView655) (a : AliasObserver655) (g : AliasGrant655) : Bool :=
  checkAliasObserver655 files q v a &&
    checkBoundGrantTrace655 files q v [.issue g,.openDemand g]

/-- The two observers cannot authorize different same-spelling positions:
an accepted issue and open pair uses the exact ordered windows of the
accepted alias receipt, along with the producer's original type window. -/
theorem opened_receipt_agrees655 {files : List OriginalFile} {q : OriginalOccurrence}
    {v : FinalView655} {a : AliasObserver655} {g : AliasGrant655}
    (okay : checkOpenedReceipt655 files q v a g = true) :
    a.output = g.output ∧ a.input = g.input ∧ a.selfInput = none ∧
    g.output.path = g.input.path ∧ g.output.hi < g.input.lo ∧
    WindowInOriginal files g.nominal.toUTF8 g.resolvedType := by
  obtain ⟨al,tr⟩ := Bool.and_eq_true_iff.mp okay
  have alias := (checked_alias_observer_exact655 _ _ _ _).mp al
  obtain ⟨written,r,d,vr,rd,ha,_,_,same,order,_⟩ := alias
  obtain ⟨_,ph⟩ := (checked_bound_grant_trace_exact655 _ _ _ _).mp tr
  have events : PhaseEventsWritten655 d [.issue g,.openDemand g] := by
    simpa [sourceDelay655,vr,rd] using ph
  obtain ⟨_,_,_,typeAt⟩ := checked_open_has_earlier_original_issue655 (g := g) tr (by simp)
  rcases events with ⟨_,bad⟩ | ⟨up,n,later,phase,sequence⟩
  · contradiction
  · have gEq : g = publishedAlias655 d.plan up n := by
      simpa using (List.cons.inj sequence).1
    have wr := written.1
    rw [vr] at wr
    have mr : MixedRoleWritten655 files q r := wr.2.2
    have sel := mr.2
    rw [rd] at sel
    have w : SelectedDelayWritten655 files r.source d := sel
    obtain ⟨_,_,_,_,proof⟩ := w
    rw [phase] at proof
    obtain ⟨seed,s,_,_,_⟩ := proof
    exact ⟨by simp [ha,gEq,aliasTape655,publishedAlias655],
      by simp [ha,gEq,aliasTape655,publishedAlias655],
      by simp [ha,aliasTape655,s],
      by simpa [ha,gEq,aliasTape655,publishedAlias655] using same,
      by simpa [ha,gEq,aliasTape655,publishedAlias655] using order,typeAt⟩

/-- A checked dictionary has both completed children and the exact prior
issue/open certificate for its actual intermediate nominal. -/
theorem checked_dictionary_has_opened_receipt655 {files : List OriginalFile} {q : OriginalOccurrence}
    {v : FinalView655} {o : GeneratedDictionary655}
    (okay : checkFinalView655 files q v = true) (dict : v.generatedDictionary = some o) :
    let g := publishedAlias655 o.tape.plan o.upstream o.actualInput
    observedEvents655 v = [.issue g,.openDemand g] ∧
    checkOpenedReceipt655 files q v (aliasTape655 o.tape.plan) g = true ∧
    o.actualInput = o.upstream.child.ty.nominal := by
  obtain ⟨ruling,body⟩ := (checked_final_view_exact655 _ _ _).mp okay
  cases route : v.ruling with
  | prior p =>
    rw [route] at body
    cases body.symm.trans dict
  | delayed r =>
    rw [route] at ruling body
    rw [dict] at body
    have original : GeneratedDictionaryWritten655 files q r o := body
    have mixed : MixedRoleWritten655 files q r := ruling.2.2
    have flow := original.2.1
    have actual := (generated_dictionary_uses_original_producer655 mixed original).1
    have seq : observedEvents655 v =
        [.issue (publishedAlias655 o.tape.plan o.upstream o.actualInput),
         .openDemand (publishedAlias655 o.tape.plan o.upstream o.actualInput)] := by
      simp [observedEvents655,sourceDelay655,route,original.1,delayEvents655,flow]
    refine ⟨seq,?_,actual⟩
    simp [checkOpenedReceipt655,checkAliasObserver655,readAliasObserver655,okay,route,
      original.1,checkBoundGrantTrace655,seq]

theorem checked_parked_has_no_generated_dictionary655 {files : List OriginalFile}
    {q : OriginalOccurrence} {v : FinalView655}
    (okay : checkBoundGrantTrace655 files q v [] = true) :
    v.generatedDictionary = none := by
  have seq : [] = observedEvents655 v := of_decide_eq_true (Bool.and_eq_true_iff.mp okay).2
  cases present : v.generatedDictionary with
  | none => rfl
  | some o =>
    have h := checked_dictionary_has_opened_receipt655 (Bool.and_eq_true_iff.mp okay).1 present
    cases seq.trans h.1

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
