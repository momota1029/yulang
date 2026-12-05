import Yulang.GeneralDeclarativeI65I74SurfaceA2I134OrdinaryNegative657

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

open C653 C654 I125Upper643

/-- Characterizes the current bounded implementation, not the language's
fallback rule. A failed upper-member lookup under a clean upper static
envelope produces no final result, rather than an ordinary no-match. -/
theorem marked_upper_missing_field_no_final657 {files : List OriginalFile}
    {q : OriginalOccurrence} {f : Frontier655} {st : UpperStatic655} {r : FieldLit}
    (source : FrontierWritten655 files q f)
    (marked : upperEnvelopeMarker f.parts.receiver = true)
    (staticWritten : UpperStaticWritten655 files f.entry q st)
    (noFaults : st.faults = [])
    (receiver : st.terminal.receiver = .field r)
    (missing : r.field ≠ st.terminal.parts.method) :
    runFinalView655 files q = none := by
  have rd := (frontier_exact655 _ _ _).mpr source
  have stRead := (upper_static_exact655 _ _ _ _).mpr staticWritten
  have noChoice : readUpperChoice655 f.entry st.terminal = none := by
    simp [readUpperChoice655,receiver,missing]
  have noLoc : readLocatedChoice655 f.entry st.terminal = none := by
    simp [readLocatedChoice655,noChoice]
  have noUp : runUpperBranch655 files f.entry q = none := by
    simp [runUpperBranch655,stRead,noFaults,noLoc,Option.bind_eq_bind]
  have noPri : runPriority655 files q = none := by
    simp [runPriority655,rd,marked,noUp]
  simp [runFinalView655,runStitched655,rd,marked,runAttestedPriority655,
    runRetainedPriority655,noPri]

/-- Any successful marked result in the old observer is attested upper.
No fabricated prior-role result or delayed-role result is possible. -/
theorem marked_final_is_upper657 {files : List OriginalFile} {q : OriginalOccurrence}
    {f : Frontier655} {v : FinalView655}
    (source : FrontierWritten655 files q f)
    (marked : upperEnvelopeMarker f.parts.receiver = true)
    (accepted : runFinalView655 files q = some v) :
    ∃ a u, v.ruling = .prior a ∧ a.retained.priority = .upper u ∧
      UpperAnswerWritten655 files f.entry q u := by
  have rd := (frontier_exact655 _ _ _).mpr source
  have solved : ∃ a, runAttestedPriority655 files q = some a ∧ v.ruling = .prior a := by
    cases ev : runAttestedPriority655 files q with
    | none => simp [runFinalView655,runStitched655,rd,marked,ev] at accepted
    | some a =>
      have eq : (⟨.prior a,none⟩ : FinalView655) = v := by
        simpa [runFinalView655,runStitched655,rd,marked,ev] using accepted
      exact ⟨a,rfl,congrArg FinalView655.ruling eq.symm⟩
  obtain ⟨a,ar,rv⟩ := solved
  obtain ⟨f',source',p,_⟩ := ((attested_priority_exact655 _ _ _).mp ar).1
  have same : f' = f := Option.some.inj
    (((frontier_exact655 _ _ _).mpr source').symm.trans rd)
  subst f'
  cases mode : a.retained.priority with
  | role o =>
    rw [mode] at p
    have wrong : upperEnvelopeMarker f.parts.receiver = false := p.1
    simp [marked] at wrong
  | upper a' =>
    rw [mode] at p
    exact ⟨a,a',rv,mode,p.2⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
