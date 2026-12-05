import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperGap657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

namespace C657Fallback

/-- Old-only boundary, phrased with no independent original member,
rather than by assuming the implementation returns none. -/
theorem marked_upper_without_written_member657 {files : List OriginalFile}
    {q : OriginalOccurrence} {f : Frontier655} {st : UpperStatic655}
    (source : FrontierWritten655 files q f)
    (marker : upperEnvelopeMarker f.parts.receiver = true)
    (static : UpperStaticWritten655 files f.entry q st)
    (noFaults : st.faults = [])
    (missing : ∀ c, ¬ UpperChoiceWritten655 f.entry st.terminal c) :
    runFinalView655 files q = none := by
  have fr := (frontier_exact655 _ _ _).mpr source
  have stRead := (upper_static_exact655 _ _ _ _).mpr static
  have choice : readUpperChoice655 f.entry st.terminal = none := by
    cases rc : readUpperChoice655 f.entry st.terminal with
    | none => rfl
    | some c => exact False.elim (missing c ((upper_choice_exact655 _ _ _).mp rc))
  have loc : readLocatedChoice655 f.entry st.terminal = none := by
    simp [readLocatedChoice655,choice]
  have up : runUpperBranch655 files f.entry q = none := by
    simp [runUpperBranch655,stRead,noFaults,loc,Option.bind_eq_bind]
  have prior : runPriority655 files q = none := by
    simp [runPriority655,fr,marker,up]
  simp [runFinalView655,runStitched655,fr,marker,runAttestedPriority655,
    runRetainedPriority655,prior]

/-- If both names are absent in the uniquely written nominal declaration,
the old marked upper branch has no member and does not continue to
roles. This is a boundary lemma, not nominal fallback implementation. -/
theorem nominal_absence_stays_outside_old657 {files : List OriginalFile}
    {q : OriginalOccurrence} {f : Frontier655} {st : UpperStatic655}
    {n : NomLit} {d : NominalDeclaration655}
    (source : FrontierWritten655 files q f)
    (marker : upperEnvelopeMarker f.parts.receiver = true)
    (static : UpperStaticWritten655 files f.entry q st)
    (noFaults : st.faults = [])
    (receiver : st.terminal.receiver = .nominal n)
    (written : NominalDeclarationWritten655 f.entry n d)
    (_noField : d.declaration.label ≠ st.terminal.parts.method)
    (noCompanion : d.declaration.method ≠ st.terminal.parts.method) :
    runFinalView655 files q = none := by
  apply marked_upper_without_written_member657 source marker static noFaults
  intro c trace
  simp only [UpperChoiceWritten655,receiver] at trace
  obtain ⟨d',w,matched,_⟩ := trace
  have r := (nominal_declaration_exact655 _ _ _).mpr written
  have r' := (nominal_declaration_exact655 _ _ _).mpr w
  have eq : d' = d := Option.some.inj (r'.symm.trans r)
  subst d'
  exact noCompanion matched

#print axioms marked_upper_without_written_member657
#print axioms nominal_absence_stays_outside_old657
end C657Fallback
