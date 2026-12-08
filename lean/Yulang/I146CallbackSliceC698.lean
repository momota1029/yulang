import Yulang.I146CheckedHeadTailC698

/-! Contravariant upper/head and covariant shared tail.  The constructor
is independent of source names, key lists and value types. The executed
I-146 probe applies it to the original resolved, actually deferred AST.
At this stage the executable compiler does not infer this schema itself. -/
namespace Yulang.I146.C698.Shared

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Common CommonSignedRows
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I145.C697.Tail.Actual (input selected unitCenter target actual_resumed_row_slice)
open Yulang.I145.C697.Tail (allHandled)
open Yulang.I144.C695 (Receipt)
open Yulang.I144.C695.FamilyHandoff (run start)

def portArrow (keys : List Nat) (tail : α) (domain : CompTerm (Name α))
    (actionValue returnValue : TyTerm (Name α)) : CompTerm (Name α) :=
  let shared : RowTerm (Name α) := .var (.param tail)
  let callable := TyTerm.arrow domain.ty domain.row actionValue (extend keys shared)
  .pure (.arrow callable .empty returnValue shared)

theorem portArrow_eval (keys : List Nat) (tail : α) (domain : CompTerm (Name α))
    (actionValue returnValue : TyTerm (Name α)) (arity : Nat) (p : α → Computation) :
    (portArrow keys tail domain actionValue returnValue).eval model (decode arity p) =
      fnValue (fnValue (domain.eval model (decode arity p))
        (actionValue.eval model (decode arity p),rowJoin (allHandled keys) (p tail).2) rowEmpty)
        (returnValue.eval model (decode arity p),(p tail).2) rowEmpty := by
  have e := extend_eval keys (.var (.param tail)) arity p
  change fnValue (fnValue (domain.eval model (decode arity p))
    (actionValue.eval model (decode arity p),(extend keys (.var (.param tail))).eval model (decode arity p)) rowEmpty)
    (returnValue.eval model (decode arity p),(p tail).2) rowEmpty = _
  rw [e]
  rfl

def portTarget (domain : Computation) (actionValue returnValue : Ty) (r s : Row) : Computation :=
  fnValue (fnValue domain (actionValue,r) rowEmpty) (returnValue,s) rowEmpty

theorem port_bounds (domain : Computation) (value result : Ty) (keys : List Nat) (r s e : Row) :
    Comp.le model (portTarget domain value result (rowJoin (allHandled keys) e) e)
      (portTarget domain value result r s) ↔
    rowLe r (rowJoin (allHandled keys) e) ∧ rowLe e s := by
  constructor
  · intro check
    obtain ⟨arg,out,_⟩ := (arrow_le _ _ _ _ _ _).mp check
    obtain ⟨_,cov,_⟩ := (arrow_le _ _ _ _ _ _).mp arg
    exact ⟨cov.2,out.2⟩
  · rintro ⟨a,b⟩
    refine (arrow_le _ _ _ _ _ _).mpr ⟨?_,⟨subtype_refl _,b⟩,rowLe_refl _⟩
    exact (arrow_le _ _ _ _ _ _).mpr ⟨comp_refl _,⟨subtype_refl _,a⟩,rowLe_refl _⟩

theorem port_models_at_values (keys : List Nat) (domain : Computation) (value result : Ty) (r s : Row) :
    rowLe (commonResidual keys r) s ↔
      ∃ t, Comp.le model (portTarget domain value result (rowJoin (allHandled keys) t) t)
        (portTarget domain value result r s) :=
  (shared_tail_exact keys r s).trans (exists_congr (fun e => (port_bounds domain value result keys r s e).symm))

def oldUnitCode : CompTerm (Name Unit) := .pure (.base .unit)
def rowSliceCode (keys : List Nat) : CompTerm (Name Unit) :=
  portArrow keys () oldUnitCode (.base .unit) (.base .unit)

theorem unit_slice_eval (keys : List Nat) (n : Nat) (p : Unit → Computation) :
    (rowSliceCode keys).eval model (decode n p) = target (rowJoin (allHandled keys) (p ()).2) (p ()).2 :=
  portArrow_eval keys () oldUnitCode (.base .unit) (.base .unit) n p

theorem checked_unit_ports (keys : List Nat) (rd : Readback Unit)
    (verified : checked keys (rowSliceCode keys) = some rd) (arity : Nat) (r s : Row) :
    rowLe (commonResidual keys r) s ↔ ∃ p : Unit → Computation, rd.Up arity p (target r s) := by
  have use := (checked_contract keys (rowSliceCode keys) rd verified).2.2
  refine (port_models_at_values keys (.base .unit,rowEmpty) (.base .unit) (.base .unit) r s).trans ?_
  constructor
  · rintro ⟨t,ok⟩
    refine ⟨fun _ => (.bottom,t),(use _ _ _).mpr ?_⟩
    rw [unit_slice_eval]
    exact ok
  · rintro ⟨p,ok⟩
    have meaning := (use _ _ _).mp ok
    rw [unit_slice_eval] at meaning
    exact ⟨(p ()).2,meaning⟩

theorem callback_slice_checked : ∃ r : Readback Unit, checked [71] (rowSliceCode [71]) = some r := ⟨_,rfl⟩

theorem actual_callback_slice_all_rows :
    ∃ (r : Receipt selected) (rd : Readback Unit),
      run input = .resumed r ∧ start input = .deferred r.before ∧
      checked [71] (rowSliceCode [71]) = some rd ∧
      ∀ (rIn rOut : Row),
        (r.before.Holds unitCenter (target rIn rOut) ↔ ∃ p, rd.Up 1 p (target rIn rOut)) ∧
        (r.plan.Up unitCenter (target rIn rOut) ↔ ∃ p, rd.Up 1 p (target rIn rOut)) := by
  obtain ⟨r,resumed,first,_,meaning⟩ := actual_resumed_row_slice
  obtain ⟨rd,checkedOut⟩ := callback_slice_checked
  refine ⟨r,rd,resumed,first,checkedOut,fun a b => ?_⟩
  have compare := checked_unit_ports [71] rd checkedOut 1 a b
  exact ⟨(meaning a b).1.trans compare,(meaning a b).2.trans compare⟩

theorem callback_is_in_candidate :
    Yulang.I145.C696.Structural.CandidateF selected :=
  Yulang.I145.C697.Tail.Actual.literal_source_inside

#guard (checked [71] (rowSliceCode [71])).isSome
#guard (checked [72] (rowSliceCode [71])).isNone

end Yulang.I146.C698.Shared
