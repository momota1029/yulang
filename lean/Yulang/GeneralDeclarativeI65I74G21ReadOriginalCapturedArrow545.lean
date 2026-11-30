import Yulang.GeneralDeclarativeI65I74G21CapturedArrowFixedViews545
import Yulang.GeneralDeclarativeI65I74G21CheckedLatticeValueCompiler543

namespace Yulang.G21OriginalKind535.FixedEffect545
open Core.PresenceGeneration (TyTerm RowTerm)
open PresenceNormalForm (Atom)
open GeneralDeclarativeI65 (State)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)

structure CapturedViewRead (vs : List AuthoredNominal) where
  arrow : CapturedArrow
  exactlyWritten : vs = arrow.views
  independentInput : valueHasNoWrittenRowVariables543 arrow.domain = true
  independentOutput : valueHasNoWrittenRowVariables543 arrow.codomain = true

def readCapturedView : (vs : List AuthoredNominal) → Option (CapturedViewRead vs)
  | [⟨p,g,n,[.value (.var id)]⟩,⟨q,h,m,[.value (.arrow a ra b rb)]⟩] =>
    if yes : q = p ∧ h = g ∧ m = n ∧ valueHasNoWrittenRowVariables543 a = true ∧
        valueHasNoWrittenRowVariables543 b = true then
      some ⟨⟨p,g,n,id,a,b,ra,rb⟩, by
        obtain ⟨rfl,rfl,rfl,_,_⟩ := yes
        rfl,yes.2.2.2.1,yes.2.2.2.2⟩
    else none
  | _ => none

def readCapturedCore (vs : List AuthoredNominal) : Option CapturedArrow :=
  (readCapturedView vs).map (·.arrow)

theorem captured_reader_preserves_the_original_header_place_and_payload
    {vs : List AuthoredNominal} {k : CapturedArrow}
    (got : readCapturedCore vs = some k) :
    vs = k.views ∧ valueHasNoWrittenRowVariables543 k.domain = true ∧
      valueHasNoWrittenRowVariables543 k.codomain = true := by
  obtain ⟨packet,_,rfl⟩ := Option.map_eq_some_iff.mp got
  exact ⟨packet.exactlyWritten,packet.independentInput,packet.independentOutput⟩

def lowerSourceRows (cs : List UnionRowConstraint541) : Constraints :=
  cs.map (fun e => (lowerSourceRow e.1,lowerSourceRow e.2))

theorem ordinary_row_lowering_preserves_the_old_written_conjunction
    (cs : List UnionRowConstraint541) (m : AuthoredAssignment541) (f : Rows) :
    fits (lowerSourceRows cs) (fun n => (m n).2) f ↔ ModelsActualUnionSlice541 cs m := by
  constructor
  · intro h p hp
    have r := h _ (List.mem_map_of_mem hp)
    simpa only [original_row_lowering_keeps_every_occurrence] using r
  · intro h p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    simpa only [original_row_lowering_keeps_every_occurrence] using h e he

def capturedFrameData (s : State) : Option (CapturedArrow × List UnionRowConstraint541 × List (Atom Nat)) := do
  let k ← readCapturedCore s.current.visible
  let (rows,values) ← readCheckedLatticeAtomList543 (authoredNormalAtoms540 s)
  pure (k,rows,values)

theorem captured_frame_reads_only_the_actual_visible_and_normal_ordinary_constraints
    {s : State} {k : CapturedArrow} {cs : List UnionRowConstraint541} {kept : List (Atom Nat)}
    (ready : capturedFrameData s = some (k,cs,kept)) :
    readCapturedCore s.current.visible = some k ∧
      readCheckedLatticeAtomList543 (authoredNormalAtoms540 s) = some (cs,kept) := by
  unfold capturedFrameData at ready
  obtain ⟨spec,yes,rest⟩ := Option.bind_eq_some_iff.mp ready
  obtain ⟨⟨rows,values⟩,normal,done⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj done
  exact ⟨yes,normal⟩

end Yulang.G21OriginalKind535.FixedEffect545
