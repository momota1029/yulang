import Yulang.I143WidthResume683
import Audit.I143C683SpineShape

namespace Yulang.I143.C683.WidthAudit

open Yulang.I143.C682
open Yulang.I142.C677 (Input Declarative)
open CommonEffectRequestGeneration (Computation)
open Yulang.Core.PresenceGeneration (Comp TyTerm)
open SpineAudit (a b actual expected)
open C680.FreeAxisFamily (ar localTy)

def closedSource : WidthPiece.Source 2 Empty :=
  WidthPiece.link 1 a (WidthPiece.link 2 b (WidthPiece.nil true))

def plain := closedSource.asPiece
def defaulted := (WidthPiece.missingClosed 8 closedSource a (by decide) rfl).asPiece

theorem retains_fallback (ls : Fin 2 → Common.Ty) :
    RawFlat.lookup .top
      (((WidthPiece.missingClosed 8 closedSource a (by decide) rfl).normal).payload Empty.elim ls) 8 = ls 0 := rfl

theorem remains_closed : (WidthPiece.missingClosed 8 closedSource a (by decide) rfl).normal.closed = true := rfl

#guard (LayeredResume.resume (actual plain)).residual.isSome
#guard (LayeredResume.resume (actual defaulted)).residual.isSome
#guard WidthResume.check (actual plain)
#guard WidthResume.check (actual defaulted)
#guard (WidthResume.resume (actual plain)).alternatives.length == 1
#guard (WidthResume.resume (actual defaulted)).alternatives.length == 1

def latticeSource : Actual.Response := .union closedSource.code
    (.record 1 (localTy 1) (.record 2 (localTy 0) .exactEmpty))
def latticeResponse : Actual.Response :=
  ar (ar (ar (localTy 0) (localTy 0)) (localTy 0)) (.recordDefault 8 latticeSource (localTy 0))
def latticeInput : Input 1 := Actual.input 31 latticeResponse

theorem lattice_typed : Declarative latticeInput (.top,Common.rowEmpty) :=
  (Actual.family 31 latticeResponse _).mpr (fun _ => CommonEffectTypeNormalisation.subtype_top _)

#guard (WidthResume.resume latticeInput).residual.isSome
#guard (WidthResume.resume latticeInput).alternatives.isEmpty

end Yulang.I143.C683.WidthAudit

#print axioms Yulang.I143.C683.WidthTable.field_mask
#print axioms Yulang.I143.C683.WidthTable.optional_mask
#print axioms Yulang.I143.C683.WidthTable.target
#print axioms Yulang.I143.C683.WidthTable.source
#print axioms Yulang.I143.C683.WidthRaw.concrete_view
#print axioms Yulang.I143.C683.WidthDefault.raw_present
#print axioms Yulang.I143.C683.WidthDefault.raw_missing_closed
#print axioms Yulang.I143.C683.WidthEnvelope.raw
#print axioms Yulang.I143.C683.WidthPiece.Source.asPiece
#print axioms Yulang.I143.C683.WidthAudit.retains_fallback
#print axioms Yulang.I143.C683.WidthAudit.remains_closed
#print axioms Yulang.I143.C683.WidthAudit.lattice_typed
