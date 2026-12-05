import Yulang.GeneralDeclarativeI65I74SurfaceA2I134DelayAgreement655

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open C653 C654 I125Upper643

/-- A decomposition of the already admitted checked upper branch.
The witnesses all concern one original entry and occurrence. They
are obligations to prove, not additional inputs to the final reader. -/
def StagedRetainedUpper656 (files : List OriginalFile) (q : OriginalOccurrence)
    (row : BoundRow655) (member : MemberChoice655) (producer : UpperProducer655) : Prop :=
  ∃ (e : ReadEntry) (st : UpperStatic655),
    EntryReadWritten files q.path e ∧ UpperStaticWritten655 files e q st ∧
    upperEnvelopeMarker st.terminal.parts.receiver = true ∧ st.faults = [] ∧
    BoundRowWritten655 e st.terminal row ∧ UpperChoiceWritten655 e st.terminal member ∧
    MemberTokensWritten655 e.file member ∧ UpperProducerWritten655 e st.terminal row producer

def CarriesStagedUpper656 (out : FinalView655) (row : BoundRow655)
    (member : MemberChoice655) (producer : UpperProducer655) : Prop :=
  ∃ (a : AttestedPriority655) (st : UpperStatic655),
    out.ruling = .prior a ∧ a.retained.priority = .upper (.checked st row member) ∧
    a.retained.producer = some producer

theorem staged_retained_upper_forward656 {files : List OriginalFile} {q : OriginalOccurrence}
    {row : BoundRow655} {member : MemberChoice655} {producer : UpperProducer655}
    (stage : StagedRetainedUpper656 files q row member producer) :
    ∃ out, runFinalView655 files q = some out ∧ CarriesStagedUpper656 out row member producer := by
  obtain ⟨e,st,entry,stat,marker,clear,rowOk,memberOk,memberBytes,prod⟩ := stage
  let front : Frontier655 := ⟨e,st.terminal.block,st.terminal.parts⟩
  have fw : FrontierWritten655 files q front := ⟨entry,stat.1.1,stat.1.2.1⟩
  have fr := (frontier_exact655 _ _ _).mpr fw
  let a : UpperAnswer655 := .checked st row member
  have every : UpperAnswerWritten655 files e q a := ⟨stat,clear,rowOk,memberOk,memberBytes⟩
  have pr := (priority_exact655 files q (.upper a)).mpr ⟨front,fw,marker,every⟩
  have positive := (upper_producer_exact655 _ _ _ _).mpr prod
  let retained : RetainedPriority655 := ⟨.upper a,some producer,readUpperWire655 a⟩
  have ret : runRetainedPriority655 files q = some retained := by
    simp [runRetainedPriority655,fr,pr,front,a,retainUpperRelease655,positive,retained]
  have preserve := upper_tokens_do_not_change_priority655 files q
  rw [ret] at preserve
  cases rd : runAttestedPriority655 files q with
  | none => simp [rd] at preserve
  | some attested =>
    have kept : attested.retained = retained := by simpa [rd] using preserve
    have stitched := prior_attestation_preserved655 rd
    refine ⟨⟨.prior attested,none⟩,by simp [runFinalView655,stitched],attested,st,rfl,?_,?_⟩
    · rw [kept]
    · rw [kept]

theorem staged_retained_upper_reverse656 {files : List OriginalFile} {q : OriginalOccurrence}
    {out : FinalView655} {row : BoundRow655} {member : MemberChoice655} {producer : UpperProducer655}
    (final : FinalViewWritten655 files q out) (carried : CarriesStagedUpper656 out row member producer) :
    StagedRetainedUpper656 files q row member producer := by
  obtain ⟨a,st,route,priority,produced⟩ := carried
  have prev := final.1
  rw [route] at prev
  have prior : AttestedPriorityWritten655 files q a := prev
  obtain ⟨front,fw,what,more⟩ := prior.1
  rw [priority] at what
  have got : upperEnvelopeMarker front.parts.receiver = true ∧
      UpperAnswerWritten655 files front.entry q (.checked st row member) := what
  obtain ⟨marker,stat,clear,rowOk,memberOk,memberBytes⟩ := got
  have fn := (call_block_exact _ _ _).mpr fw.2.1
  have tn := (call_block_exact _ _ _).mpr stat.1.1
  have blockEq := Option.some.inj (fn.symm.trans tn)
  have fp := (parse_parts_exact655 _ _).mpr fw.2.2
  have tp := (parse_parts_exact655 _ _).mpr stat.1.2.1
  rw [blockEq] at fp
  have partsEq := Option.some.inj (fp.symm.trans tp)
  simp only [RetainedExtrasWritten655,priority] at more
  obtain ⟨p,current,orig⟩ := more.1
  cases Option.some.inj (current.symm.trans produced)
  exact ⟨front.entry,st,fw.1,stat,partsEq ▸ marker,clear,rowOk,memberOk,memberBytes,orig⟩

theorem exact_staged_retained_upper656 (files : List OriginalFile) (q : OriginalOccurrence)
    (row : BoundRow655) (member : MemberChoice655) (producer : UpperProducer655) :
    StagedRetainedUpper656 files q row member producer ↔
      ∃ out, FinalViewWritten655 files q out ∧ CarriesStagedUpper656 out row member producer := by
  constructor
  · intro stage
    obtain ⟨out,rd,kept⟩ := staged_retained_upper_forward656 stage
    exact ⟨out,(final_view_exact655 _ _ _).mp rd,kept⟩
  · rintro ⟨out,w,carried⟩
    exact staged_retained_upper_reverse656 w carried

/-- The same view obtained by composition has an exact recursive/release
pair and one projected RHS in the original bytes. No second call is
invented to make the producer replay. -/
theorem staged_upper_physical_receipts656 {files : List OriginalFile} {q : OriginalOccurrence}
    {row : BoundRow655} {member : MemberChoice655} {producer : UpperProducer655}
    (stage : StagedRetainedUpper656 files q row member producer) :
    ∃ (out : FinalView655) (a : ProducerAnchors655) (w : ProjectionWindow655),
      runFinalView655 files q = some out ∧ CarriesStagedUpper656 out row member producer ∧
      checkFinalProducerAnchors655 files q out a = true ∧
      checkFinalProjection655 files q out w = true := by
  obtain ⟨out,found,kept⟩ := staged_retained_upper_forward656 stage
  have written := (final_view_exact655 _ _ _).mp found
  have producerAt : retainedUpperOf655 out = some producer := by
    obtain ⟨a,st,route,_,physical⟩ := kept
    simp [retainedUpperOf655,route,physical]
  obtain ⟨a,checked,_,_⟩ := checked_producer_anchors_total655 written producerAt
  obtain ⟨w,window⟩ := final_upper_projection_total655 written producerAt
  exact ⟨out,a,w,found,kept,checked,window⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
