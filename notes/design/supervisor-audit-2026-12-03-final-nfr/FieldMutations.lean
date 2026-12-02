import Yulang.GeneralDeclarativeI65I74SurfaceRunnerNFR588
import Yulang.GeneralDeclarativeI65I74SurfaceA1Positive570

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
namespace MutationProbe
open SurfaceA1Goal570.Positive Runner588
open NominalWhere579.Snapshot581.EnumRoster586

def move (s : Span) : Span := { s with startByte := s.startByte + 1 }
def moveBody (b : BodyOrigin) : BodyOrigin := { b with rhs := { b.rhs with span := move b.rhs.span } }

-- Keep the file and occurrence fixed. Every rejection below changes exactly one field.
def trials : Option (List (String × Bool)) := do
  let (_,r,w) ← makeEnumPositiveWire588 seedFile 10
  let p ← lowerAuthoredFile588 seedFile 10
  let (j,s,b) ← r.child
  let gate := fun r w => checkOriginalFile588 seedFile 10 (.source r) (.source w)
  let c := fun j s b => {r with child := some (j,s,b)}
  let other := {p with problem := {p.problem with root := {p.problem.root with occurrence := []}}}
  return [
    ("baseline",gate r w),
    ("call site",gate {r with callSite := move r.callSite} w),
    ("dictionary",gate {r with dictionary := .node 0 []} w),
    ("root owner",gate {r with rootBody := {r.rootBody with sourceDecl := r.rootBody.sourceDecl + 1}} w),
    ("root ordinal",gate {r with rootBody := {r.rootBody with registryOrdinal := r.rootBody.registryOrdinal + 1}} w),
    ("root body span",gate {r with rootBody := moveBody r.rootBody} w),
    ("root body text",gate {r with rootBody := {r.rootBody with rhs := {r.rootBody.rhs with value := "changed"}}} w),
    ("remove child",gate {r with child := none} w),
    ("child clause index",gate (c (j+1) s b) w),
    ("child clause span",gate (c j (move s) b) w),
    ("child body span",gate (c j s (moveBody b)) w),
    ("child body text",gate (c j s {b with rhs := {b.rhs with value := "changed"}}) w),
    ("child owner",gate (c j s {b with sourceDecl := b.sourceDecl + 1}) w),
    ("child ordinal",gate (c j s {b with registryOrdinal := b.registryOrdinal + 1}) w),
    ("add write",gate {r with writes := [(0,r.callSite)]} w),
    ("wire root",gate r {w with rootOrdinal := w.rootOrdinal + 1}),
    ("wire child",gate r {w with childOrdinal := none}),
    ("receiver row",gate r {w with receiverRowOrdinal := w.receiverRowOrdinal + 1}),
    ("drop raw address",gate r {w with rawAddresses := w.rawAddresses.drop 1}),
    ("permute valid addresses",gate r {w with rawAddresses := w.rawAddresses.reverse}),
    ("change root mark",gate r {w with rootMarks := w.rootMarks.map (fun (i,_) => (i,.blocked))}),
    ("permute child marks",gate r {w with childMarks := w.childMarks.reverse}),
    ("add step",gate r {w with steps := (0,0)::w.steps}),
    ("physical occurrence actually changed",p.problem.root.occurrence != other.problem.root.occurrence),
    ("bare checker on changed problem",check surfaceRunner588 other (.source r) (.source w))]
#eval trials
#guard (trials.map fun xs => xs.map Prod.snd) ==
  some ([true] ++ List.replicate 22 false ++ [true,true])

end MutationProbe
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3
