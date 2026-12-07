import Yulang.I143LayoutResume683
import Audit.I143C683WidthShape

namespace Yulang.I143.C683.LayoutAudit

open Yulang.I143.C682
open Yulang.I142.C677 (Input Declarative)
open CommonEffectRequestGeneration (Computation)
open C680.FreeAxisFamily (ar localTy)
open Yulang.Core.PresenceGeneration (Comp)

def a := localTy 0
def b := localTy 1
def nest (x : Actual.Response) := ar (ar (ar a a) a) x
def actual (x : Actual.Response) := Actual.input 31 (nest x)
def closed : Actual.Response := WidthAudit.closedSource.code
def openRecord : Actual.Response := .record 1 b (.required 2 a)
def reordered : Actual.Response := .record 2 b (.record 1 a .exactEmpty)
def noisy : Actual.Response := .record 2 b (.record 1 a (.record 2 a .exactEmpty))
def arrowLeft : Actual.Response := .record 1 (ar a b) (.record 2 b .exactEmpty)
def arrowRight : Actual.Response := .record 2 a (.record 1 (ar b a) .exactEmpty)
def switchWidth : Actual.Response := .recordDefault 8 (.union closed openRecord) a
def permute : Actual.Response := .recordDefault 8 (.union closed noisy) a
def frames : Actual.Response := .recordDefault 8 (.union arrowLeft arrowRight) a
def crossing : Actual.Response := .recordDefault 8 (.inter closed reordered) a
def differentLabels : Actual.Response := .recordDefault 8 (.union closed (.required 2 a)) a
def mixedFrames : Actual.Response := .recordDefault 8 (.union closed arrowRight) a

#guard (AlignedResume.resume (actual switchWidth)).residual.isSome
#guard (AlignedResume.resume (actual permute)).residual.isSome
#guard (AlignedResume.resume (actual frames)).residual.isSome
#guard [switchWidth,permute,frames].all (fun code =>
  LayoutResume.check (actual code) &&
  (LayoutResume.resume (actual code)).alternatives.length == 1 &&
  !(LayoutResume.resume (actual code)).residual.isSome)
#guard [crossing,differentLabels,mixedFrames].all (fun code =>
  (LayoutResume.resume (actual code)).residual.isSome &&
  (LayoutResume.resume (actual code)).alternatives.isEmpty)

theorem declarative_top (x : Actual.Response) : Declarative (actual x) (.top,Common.rowEmpty) :=
  (Actual.family 31 (nest x) _).mpr (fun _ => CommonEffectTypeNormalisation.subtype_top _)


end Yulang.I143.C683.LayoutAudit

#print axioms Yulang.I143.C683.WidthUnionView.mask_join
#print axioms Yulang.I143.C683.WidthUnionView.concrete_join
#print axioms Yulang.I143.C683.UnionFrame.merge
#print axioms Yulang.I143.C683.LayoutMerge.cover_exact
#print axioms Yulang.I143.C683.LayoutMerge.same_view
#print axioms Yulang.I143.C683.LayoutMerge.merge
#print axioms Yulang.I143.C683.LayoutAudit.declarative_top
