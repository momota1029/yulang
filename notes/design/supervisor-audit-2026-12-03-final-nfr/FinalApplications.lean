import Yulang.GeneralDeclarativeI65I74SurfaceRunnerNFR588
import Yulang.GeneralDeclarativeI65I74SurfaceA1Positive570

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace AuditProbe
open SurfaceA1Goal570.Positive Runner588
open NominalWhere579.Snapshot581.EnumRoster586
open RecursivePrincipal582.RootRouting584

-- Exercise the final existential theorem directly, using its *same* witness twice.
def AcceptedBy (runner : Runner) (f : File) (c : Call)
    (d : CommonRoleOutermostResolver.Dictionary) : Prop :=
  ∃ p sel r w, runner.lower f 10 = some p ∧ SamePacket f 10 c p ∧
    ExactSelectedReport f c sel d r ∧ ReadsProblem p.problem 10 r w ∧
    ReadsMarks f c sel w ∧ check runner p (.source r) (.source w) = true

theorem bothFromFinal : ∃ runner, AcceptedBy runner seedFile seedCall seedDictionary ∧
    AcceptedBy runner captureFile captureCall captureDictionary := by
  obtain ⟨runner, _, complete⟩ := unchanged_surface_no_false_rejection_A_holds
  exact ⟨runner,
    complete seedFile 10 seedCall seedDictionary seed_scope seed_call seed_same_dictionary,
    complete captureFile 10 captureCall captureDictionary capture_scope capture_call capture_same_dictionary⟩

-- Separately execute the concrete witness visible in the implementation of the proof.
-- Option distinguishes a missing maker result from a certificate rejected by the gate.
def checkMade (f : File) (x : Option WirePacket) : Option Bool := do
  let (_,r,w) ← x
  return checkOriginalFile588 f 10 (.source r) (.source w)

#eval ("seed",checkMade seedFile (makeEnumPositiveWire588 seedFile 10))
#eval ("keep",checkMade captureFile (makeRecursivePositiveWire captureFile 10))
#guard checkMade seedFile (makeEnumPositiveWire588 seedFile 10) == some true
#guard checkMade captureFile (makeRecursivePositiveWire captureFile 10) == some true

#print axioms bothFromFinal
#print axioms unchanged_surface_no_false_rejection_A_holds

end AuditProbe
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
