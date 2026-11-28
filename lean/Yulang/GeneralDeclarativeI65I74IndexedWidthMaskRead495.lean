import Yulang.GeneralDeclarativeI65I74ExactEndMaskBoundary495
import Yulang.GeneralDeclarativeWitnessOrigins350

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open CommonNominalFullCarrier (Equivalent mask)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarativeHead320 (Equation byMode)
open GeneralDeclarativeOrigins321 (Supported restriction)
open GeneralDeclarativeLowerKnown321 (alias_refl)
open GeneralDeclarativeRecordResidual323 (withTail)
open GeneralDeclarativeRecordSpine330 (Spine)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible_iff)
open Checker408 (Problem)

structure IndexedWidthRead495 where
  row : Nat
  fields : CommonRoleCanonicalRows.Row Expr

def originalIndexedWidthEquation495 (a : RawWhereSpan494) (mode : Mode) (w : IndexedWidthRead495) :
    Equation := ⟨byMode a.tail mode,withTail w.fields (.primitive .emptyRecord [])⟩

def OriginalIndexedWidthRead495 (p : Problem) (a : RawWhereSpan494) (mode : Mode)
    (originsTable : Table) (w : IndexedWidthRead495) : Prop :=
  a.atMode p mode ∧
  p.state.core.current.ordinary.equations[w.row]? = some (originalIndexedWidthEquation495 a mode w) ∧
  originalIndexedWidthEquation495 a mode w ∈ GeneralDeclarativeWitnessOrigins350.visible originsTable

def checkOriginalIndexedWidthRead495 (p : Problem) (a : RawWhereSpan494) (mode : Mode)
    (originsTable : Table) (w : IndexedWidthRead495) : Bool :=
  a.checkAt p mode &&
    (decide (p.state.core.current.ordinary.equations[w.row]? = some (originalIndexedWidthEquation495 a mode w)) &&
     decide (originalIndexedWidthEquation495 a mode w ∈ GeneralDeclarativeWitnessOrigins350.visible originsTable))

theorem check_original_indexed_width_read_exact495 (p : Problem) (a : RawWhereSpan494)
    (mode : Mode) (originsTable : Table) (w : IndexedWidthRead495) :
    checkOriginalIndexedWidthRead495 p a mode originsTable w = true ↔
      OriginalIndexedWidthRead495 p a mode originsTable w := by
  simp only [checkOriginalIndexedWidthRead495,OriginalIndexedWidthRead495,Bool.and_eq_true,
    check_where_span_mode_exact494,decide_eq_true_eq]

theorem checked_indexed_width_read_supplies_its_backed_spine495
    {p : Problem} {a : RawWhereSpan494} {mode : Mode} {originsTable : Table} {w : IndexedWidthRead495}
    (attached : Attached p.state.core.current.ordinary originsTable)
    (read : checkOriginalIndexedWidthRead495 p a mode originsTable w = true) :
    Spine (restriction (support attached)) (byMode a.tail mode) w.fields
      (.primitive .emptyRecord []) := by
  have exact := (check_original_indexed_width_read_exact495 p a mode originsTable w).mp read
  exact .inline (alias_refl _) .width ((visible_iff attached _).mpr exact.2.2)

/-- This only recognizes a direct retained width row under supplied
provenance. Result false does not diagnose the language; a less
literal receipt might use a checked alias-chain or a different term. -/
def checkOriginalIndexedMaskName495 (p : Problem) (a : RawWhereSpan494) (mode : Mode)
    (originsTable : Table) (w : IndexedWidthRead495) : Bool :=
  checkOriginalIndexedWidthRead495 p a mode originsTable w &&
    decide (a.label ∉ w.fields.map Prod.fst)

theorem check_original_indexed_mask_name_exact495 (p : Problem) (a : RawWhereSpan494) (mode : Mode)
    (originsTable : Table) (w : IndexedWidthRead495) :
    checkOriginalIndexedMaskName495 p a mode originsTable w = true ↔
      OriginalIndexedWidthRead495 p a mode originsTable w ∧ a.label ∉ w.fields.map Prod.fst := by
  simp only [checkOriginalIndexedMaskName495,Bool.and_eq_true,decide_eq_true_eq,
    check_original_indexed_width_read_exact495]

/-- Conditional on an exact direct receipt and independently given
Attached provenance, the finite final test is exact for equivalence
at the *original* named tail in every fitting model. -/
theorem actual_indexed_mask_name_check_means_same_original_value495
    {p : Problem} {a : RawWhereSpan494} {mode : Mode} {originsTable : Table} {w : IndexedWidthRead495}
    (attached : Attached p.state.core.current.ordinary originsTable)
    (read : checkOriginalIndexedWidthRead495 p a mode originsTable w = true)
    (m : I72.Model) (fit : Fits p.state m) :
    checkOriginalIndexedMaskName495 p a mode originsTable w = true ↔
      Equivalent (mask [a.label] (m.assignment (byMode a.root mode)).1)
        (m.assignment (byMode a.tail mode)).1 := by
  have raw := (check_original_indexed_width_read_exact495 p a mode originsTable w).mp read
  have semantic := actual_backed_width_tail_matches_parent_mask_iff495 raw.1 _
    (checked_indexed_width_read_supplies_its_backed_spine495 attached read) m fit
  simp only [checkOriginalIndexedMaskName495,read,Bool.true_and,decide_eq_true_eq]
  exact semantic.symm

theorem absent_provenance_rejects_indexed_mask_name495
    {p : Problem} {a : RawWhereSpan494} {mode : Mode} {originsTable : Table} {w : IndexedWidthRead495}
    (notVisible : originalIndexedWidthEquation495 a mode w ∉ GeneralDeclarativeWitnessOrigins350.visible originsTable) :
    checkOriginalIndexedMaskName495 p a mode originsTable w = false := by
  simp [checkOriginalIndexedMaskName495,checkOriginalIndexedWidthRead495,notVisible]

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
