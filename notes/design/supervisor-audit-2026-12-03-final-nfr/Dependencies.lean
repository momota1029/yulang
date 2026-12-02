import Lean
import Yulang.GeneralDeclarativeI65I74SurfaceWrittenReferenceActual589
import Yulang.GeneralDeclarativeI65I74SurfaceSourceJointActual590
import Yulang.GeneralDeclarativeI65I74SurfaceOriginalFileLinkActual592

open Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570
open S1 S2 S3 S3.Runner588 S3.Acceptance589
open S3.NominalWhere579.Snapshot581.EnumRoster586
open RecursivePrincipal582 RecursivePrincipal582.RootRouting584

#print axioms unchanged_surface_no_false_rejection_A_holds
#print axioms original_file_gate_iff_written_file_reference
#print axioms Lexical592.original_positive_file_gate_supplies_the_joint_lexical_replay
#print axioms SelectsDictionary
#print axioms surfaceRunner588
#print axioms lowerAuthoredFile588
#print axioms checkAuthoredFile588
#print axioms checkOriginalFile588
#print axioms makeEnumPositiveWire588
#print axioms makeRecursivePositiveWire
#print axioms inferWrittenRecursiveScheme
#print axioms compareFiniteWireFields

-- A definition-body reachability check supplements the source and axiom audit.
-- It traverses constants in bodies, skipping the bodies of theorems. It is
-- conservative for execution (expressions can contain erased fields and proofs).
open Lean
private partial def defReach (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: ns =>
    if seen.contains n then defReach env ns seen
    else
      let seen := seen.insert n
      let children := match env.find? n with
        | some (.defnInfo d) => d.value.getUsedConstants.toList
        | some (.opaqueInfo d) => d.value.getUsedConstants.toList
        | _ => []
      defReach env (children ++ ns) seen

run_cmd
  let env ← getEnv
  let observed := [``methodRoles, ``registryOrigins, ``sourceItems, ``rigidRoster,
    ``sourceOffer, ``rootOffers, ``Selects, ``Ids, ``SelectsDictionary, ``Raw576.equations,
    ``Lower576.lower, ``Lower578.lower, ``routeWrittenEnum587, ``routeWrittenSolvedRoot,
    ``makeEnumPositiveWire588, ``makeRecursivePositiveWire, ``checkOriginalFile588,
    ``Classical.choice, ``sorryAx]
  for start in [``SelectsDictionary, ``WrittenFileReference, ``lowerAuthoredFile588,
                ``makeEnumPositiveWire588, ``makeRecursivePositiveWire, ``checkAuthoredFile588] do
    let reached := defReach env [start] {}
    logInfo m!"{start} reaches these monitored constants (including itself): {(observed.filter reached.contains).map Name.getString!}"
