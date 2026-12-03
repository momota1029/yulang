import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Goal602

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Examples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual
open S1 S1.File596
open S5

def spareAbsent602 := SurfaceA2Goal594.I116.Examples.noImpl
def spareRigid602 := SurfaceA2Goal594.I116.Examples.wrongHead
def spareList602 := SurfaceA2Goal594.I116.Examples.rightHead

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

def mainSeat : Seat := ⟨4,7,2⟩
def spareSeat : Seat := ⟨11,12,4⟩
def otherLabelSeat : Seat := ⟨4,11,4⟩
def keepSeat : Seat := ⟨8,9,3⟩

private def baseStmts := rows (.outVar "r") (.outVar "r") seedCall

def sameRole : File := fileOf (baseStmts.take 11 ++
  [.impl {parent (.named "azure") (.named "azure") with body := "second"}] ++ baseStmts.drop 11)

def missingList : File := fileOf (baseStmts.take 7 ++ baseStmts.drop 8)

theorem same_role_and_no_list_are_authored :
    SyntaxScope sameRole ∧ SyntaxScope missingList := by
  constructor <;> apply (syntaxScope_fileOf_iff_grammar _).mpr <;> decide

def authoredSeatView (f : File) (c : Call) : Option (List Seat) :=
  (S3.typedRows f).map (collect f c)

theorem typed_roster_controls_keep_every_matching_physical_seat :
    authoredSeatView spareAbsent602 seedCall = some [mainSeat] ∧
    authoredSeatView spareRigid602 seedCall = some [mainSeat] ∧
    authoredSeatView spareList602 seedCall = some [mainSeat,spareSeat] ∧
    authoredSeatView sameRole seedCall = some [mainSeat,otherLabelSeat] ∧
    authoredSeatView missingList seedCall = some [] := by decide

theorem root_eligibility_precedes_output_and_inspection :
    authoredSeatView checkRose seedCall = some [mainSeat] ∧
    authoredSeatView wrongAzure seedCall = some [mainSeat] ∧
    authoredSeatView keepsRec keepCall = some [keepSeat] ∧
    authoredSeatView inspectsRec recLabelCall = some [mainSeat] := by decide

theorem genuine_spare_candidate_has_direct_written_origin :
    WrittenListSeat spareAbsent602 seedCall mainSeat := by
  exact ⟨labelRole,parent (.outVar "r") (.outVar "r"),"a",rfl,rfl,rfl,rfl,rfl,rfl,by decide⟩

theorem genuine_second_role_has_direct_written_origin :
    WrittenListSeat spareList602 seedCall spareSeat := by
  exact ⟨I116.Examples.spare,{parent (.named "rose") (.named "rose") with role := "Spare"},
    "a",rfl,rfl,rfl,rfl,rfl,rfl,by decide⟩

/-- I-112 witness: apply the exact frozen statement, not a test of a
different helper, to the real Spare positive source. -/
theorem fixed_roster_goal_applies_to_authored_spare
    (goal : ScopedS5OriginalListRoster602) :
    ∃ p seats, rosterOriginal spareAbsent602.text.toByteArray 12 = some (p,seats) ∧
      ExactOriginalRoster spareAbsent602.text.toByteArray spareAbsent602 12 seedCall p seats ∧ mainSeat ∈ seats := by
  obtain ⟨p,seats,run,exactRoster⟩ :=
    goal _ spareAbsent602 12 seedCall (authored_scope_has_exact_range SurfaceA2Goal594.I116.Examples.spare_controls_well_scoped.1) rfl
  exact ⟨p,seats,run,exactRoster,(exactRoster.membership mainSeat).mpr genuine_spare_candidate_has_direct_written_origin⟩

theorem fixed_roster_goal_applies_to_actual_competing_methods
    (goal : ScopedS5OriginalListRoster602) :
    ∃ p seats, rosterOriginal spareList602.text.toByteArray 13 = some (p,seats) ∧
      ExactOriginalRoster spareList602.text.toByteArray spareList602 13 seedCall p seats ∧
      spareSeat ∈ seats := by
  obtain ⟨p,seats,run,exactRoster⟩ :=
    goal _ spareList602 13 seedCall (authored_scope_has_exact_range SurfaceA2Goal594.I116.Examples.spare_controls_well_scoped.2.2) rfl
  exact ⟨p,seats,run,exactRoster,(exactRoster.membership spareSeat).mpr genuine_second_role_has_direct_written_origin⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Examples
