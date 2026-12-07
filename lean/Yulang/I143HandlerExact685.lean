import Yulang.I143ClosedCompare685
import Yulang.I143NestedActual682

namespace Yulang.I143.C685.HandlerExact
open Common (Ty rowEmpty)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I143.C682
open Yulang.I143.C684
open C680.FreeAxisFamily (ar localTy unitTy row)

def correlated : Actual.Response :=
  .union (localTy 0) (ar (localTy 0) (localTy 1))

def authored : Actual.Response :=
  let x := localTy 0
  ar (ar (ar x x) x) correlated

def anchor : NestedEnvelope.Template (Fin 2) :=
  let x := NestedEnvelope.Template.hole 0
  .fn (.fn x rowEmpty x rowEmpty) rowEmpty x rowEmpty

def localLower : Directional.Lower (Fin 2) where
  value := ConflictTag.family
  bound := RankOne.candidate
  bracket := RankOne.lower_bound
  transfer d r Q all := (CorrelatedTransfer.all_ranks d r Q).mpr all

def response : Directional.Lower (Fin 2) :=
  Directional.arrowLower (Directional.Selector.fromTag (ModularEnvelope.template anchor))
    localLower rowEmpty rowEmpty

def outer (key : Nat) : UpperContext.Upper (Fin 2) :=
  Directional.arrowUpper response (MeetPiece.commonConst unitTy) rowEmpty (row key)

def least (key : Nat) : Computation := ((outer key).bound,rowEmpty)

theorem exact_continuation (key : Nat) (ls : Fin 2 → Ty) :
    (outer key).value ls = Actual.continuation key authored ls := rfl

theorem least_exact (key : Nat) (out : Computation) :
    Declarative (Actual.input key authored) out ↔
      Core.PresenceGeneration.Comp.le Common.model (least key) out := by
  refine (Actual.family key authored out).trans ?_
  change (∀ ls, Common.Subtype (Actual.continuation key authored ls) out.1) ↔
    Common.Subtype (outer key).bound out.1 ∧ Common.rowLe rowEmpty out.2
  simp only [← exact_continuation]
  exact ((outer key).exact out.1).trans
    ⟨fun h => ⟨h,Common.rowEmpty_le _⟩,fun h => h.1⟩

theorem typed_least (key : Nat) :
    Declarative (Actual.input key authored) (least key) :=
  (least_exact key _).mpr ⟨Common.subtype_refl _,Common.rowLe_refl _⟩

theorem value_form (key : Nat) :
    (least key).1 =
      Common.arrow
        (Common.arrow (NestedEnvelope.extreme true anchor) rowEmpty RankOne.candidate rowEmpty)
        rowEmpty unitTy (row key) := rfl

end Yulang.I143.C685.HandlerExact
