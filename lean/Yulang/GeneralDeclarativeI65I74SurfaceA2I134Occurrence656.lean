import Yulang.GeneralDeclarativeI65I74SurfaceA2I134ChunkLayout656

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open C653 C654 I125Upper643

/-- Changing only the occurrence cannot transfer a call receipt to
another line of the same original terminal pair. -/
theorem same_entry_original_call_unique656 {e : ReadEntry} {q q' : OriginalOccurrence}
    {b b' : Block} (x : CallWritten e q b) (y : CallWritten e q' b') :
    b = b' ∧ q = q' := by
  obtain ⟨t,p,c,last,split,eq,row,path,_⟩ := x
  obtain ⟨t',p',c',last',split',eq',row',path',_⟩ := y
  cases Option.some.inj (last.symm.trans last')
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (split.symm.trans split'))
  have same := eq.trans eq'.symm
  refine ⟨same,?_⟩
  cases same
  cases q
  cases q'
  simp_all

theorem final_read_has_original_frontier656 {files : List OriginalFile} {q : OriginalOccurrence}
    {v : FinalView655} (read : runFinalView655 files q = some v) :
    ∃ f, FrontierWritten655 files q f := by
  have h := ((final_view_exact655 _ _ _).mp read).1
  cases r : v.ruling with
  | prior a =>
    rw [r] at h
    exact retained_frontier_exists655 h
  | delayed a =>
    rw [r] at h
    obtain ⟨⟨f,w,_⟩,_,_⟩ := h
    exact ⟨f,w⟩

theorem same_path_final_read_occurrence_unique656 {files : List OriginalFile}
    {q q' : OriginalOccurrence} {v v' : FinalView655}
    (first : runFinalView655 files q = some v)
    (second : runFinalView655 files q' = some v')
    (samePath : q.path = q'.path) :
    q = q' ∧ v = v' := by
  obtain ⟨f,w⟩ := final_read_has_original_frontier656 first
  obtain ⟨f',w'⟩ := final_read_has_original_frontier656 second
  have e := (direct_entry_exact _ _ _).mpr w.1
  have e' := (direct_entry_exact _ _ _).mpr w'.1
  rw [samePath] at e
  have sameEntry := Option.some.inj (e.symm.trans e')
  have secondCall : CallWritten f.entry q' f'.block := sameEntry.symm ▸ w'.2.1
  have same := (same_entry_original_call_unique656 w.2.1 secondCall).2
  exact ⟨same,Option.some.inj (first.symm.trans (same.symm ▸ second))⟩

theorem wrong_row_final_none656 {files : List OriginalFile} {q q' : OriginalOccurrence}
    {v : FinalView655} (read : runFinalView655 files q = some v)
    (samePath : q.path = q'.path) (wrong : q.row ≠ q'.row) :
    runFinalView655 files q' = none := by
  cases other : runFinalView655 files q' with
  | none => rfl
  | some out =>
    have eq := (same_path_final_read_occurrence_unique656 read other samePath).1
    exact False.elim (wrong (congrArg OriginalOccurrence.row eq))

/-- Missing retained producer evidence cannot silently fall through to
role election: in this fragment the located upper result is unavailable,
and this does not classify the call in the full language. -/
theorem no_retained_producer_no_final655_checked656 {files : List OriginalFile}
    {q : OriginalOccurrence} {e : ReadEntry} {st : UpperStatic655}
    {x : BoundRow655} {m : MemberChoice655}
    (entry : EntryReadWritten files q.path e)
    (checked : UpperAnswerWritten655 files e q (.checked st x m))
    (marker : upperEnvelopeMarker st.terminal.parts.receiver = true)
    (missing : ∀ p, ¬ UpperProducerWritten655 e st.terminal x p) :
    runFinalView655 files q = none := by
  have stat : UpperStaticWritten655 files e q st := checked.1
  let f : Frontier655 := ⟨e,st.terminal.block,st.terminal.parts⟩
  have fw : FrontierWritten655 files q f := ⟨entry,stat.1.1,stat.1.2.1⟩
  have fr := (frontier_exact655 _ _ _).mpr fw
  have r := (priority_exact655 _ _ (.upper (.checked st x m))).mpr ⟨f,fw,marker,checked⟩
  have empty : readUpperProducer655 e st.terminal x = none := by
    cases next : readUpperProducer655 e st.terminal x with
    | none => rfl
    | some p => exact False.elim (missing p ((upper_producer_exact655 _ _ _ _).mp next))
  have ret : runRetainedPriority655 files q = none := by
    simp [runRetainedPriority655,r,fr,f,retainUpperRelease655,empty]
  have old : runAttestedPriority655 files q = none := by
    simp [runAttestedPriority655,ret]
  simp [runFinalView655,runStitched655,fr,f,marker,old]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
