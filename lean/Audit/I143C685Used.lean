import Yulang.I143UsedFallbackResume685
import Audit.I143C685Actual

namespace Yulang.I143.C685.UsedAudit
open C682 C683 LayoutAudit C684 LatticeAudit UniversalAudit
open C680.FreeAxisFamily (ar)
open C681.Rectangles (T)
open ArrowShape (E)
open Common (rowLe)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep)

def left : Actual.Response := .recordDefault 1 OpenAudit.mix (.inter a (ar a b))
def right : Actual.Response := .recordDefault 1 OpenAudit.mix (.inter (ar a b) a)
def joined : Actual.Response := .recordDefault 1 OpenAudit.mix (.union (.inter a b) (.inter b a))
def empty : Actual.Response := .recordDefault 1 OpenAudit.mix .bottom
def bareSame : Actual.Response := .recordDefault 1 OpenAudit.mix a
def swappedSources : Actual.Response :=
  .recordDefault 1 (.union MixedAudit.closedSide MixedAudit.openSide) (.inter a (ar b a))
def nextDefault : Actual.Response := .recordDefault 8 left unstable
def boxed : Actual.Response := .variant 75 left
def already : Actual.Response := .recordDefault 1 OpenAudit.mix b
def badJoined : Actual.Response := .recordDefault 1 OpenAudit.mix (.union a b)

def positives : List Actual.Response := [left,right,joined,empty,swappedSources,nextDefault,boxed]
def negatives : List Actual.Response := [badJoined,OpenAudit.observed,DirectionalAudit.conflicted,ActualAudit.strongDependent]

#guard positives.all (fun p =>
  let i := actual p
  (StrongResume.run i).residual.isSome && UsedFallbackResume.check i &&
  (UsedFallbackResume.run i).alternatives.length == 1 &&
  !(UsedFallbackResume.run i).residual.isSome)
#guard negatives.all (fun p =>
  let i := actual p
  (UsedFallbackResume.run i).residual.isSome && (UsedFallbackResume.run i).alternatives.isEmpty)
#guard (bareSame :: already :: ActualAudit.recovered).all (fun p =>
  let i := actual p
  (StrongResume.run i).alternatives.length == 1 &&
  (UsedFallbackResume.run i).alternatives.length == 1 &&
  !(UsedFallbackResume.check i))

def exampleEnv : E := ⟨fun _ => .top,fun _ => []⟩
def source : T := OpenOnly.surface (fun _ => .base .bool) [] [1]

theorem incompatible_fallback_matters :
    ProbeAt rowLe 0 exampleEnv (.record 1 (.base .bool) source) (.field 1 (.base .bool)) ∧
      ¬ ProbeAt rowLe 0 exampleEnv (.recordDefault 1 source (.base .unit)) (.field 1 (.base .bool)) := by
  constructor
  · trivial
  · intro yes
    change MaskedProbeStep rowLe exampleEnv (fun _ _ => True) [] source (.optional 1 (.base .bool)) ∧
      (MaskedProbeStep rowLe exampleEnv (fun _ _ => True) [] source (.field 1 .trivial) ∨
        Yulang.Inference.Base.unit = Yulang.Inference.Base.bool) at yes
    rcases yes.2 with bad | bad
    · have no := ((OpenOnly.field_mask (fun _ => .base .bool) [] [1] 1 0 exampleEnv [] .trivial).mp bad).1.1
      cases no
    · contradiction

end Yulang.I143.C685.UsedAudit

open Yulang.I143.C685
#print axioms UsedFallback.exact_mask
#print axioms UsedFallback.exact_concrete
#print axioms FallbackPiece.checks_sound
#print axioms FallbackPiece.below_cell
#print axioms FallbackPiece.used
#print axioms ProbeContext.lower
#print axioms ProbeContext.upper
#print axioms UsedFallbackResume.readback
#print axioms UsedAudit.incompatible_fallback_matters
