import Yulang.GeneralDeclarativeI65I74WidthMaskName495
import Yulang.GeneralDeclarativeI65I74CorrelatedWhereFrame494
import Yulang.GeneralDeclarativeRecordSpine330

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open CommonNominalFullCarrier (Ty Row Equivalent record mask observeTy)
open CommonNominalFullDemand (Environment ProbeAt ProbeStep MaskedProbeStep producerEq_iff_probe)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (byMode environment)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalCenteredHeadMatExpressions (Expr value primitiveValue values)
open GeneralDeclarativeRecordResidual323 (withTail)
open GeneralDeclarativeRecordSpine330 (Spine was_named head_known ends)
open GeneralDeclarativeOrigins321 (Supported restriction)
open GeneralDeclarativeLowerKnown321 (Knows constructorTag Ready)
open GeneralDeclarativeEndpointRecord336 (mask_equiv)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl eqv_symm eqv_trans record_congr)
open Checker408 (Problem)
open RetainedFull445 (FullProblem)

def actualWidthValues495 (m : Assignment) (fields : CommonRoleCanonicalRows.Row Expr) :
    List (Nat × Ty) :=
  fields.map fun e => (e.1,value (environment m) .actual e.2)

theorem read_width_source_spine_evaluates495 (m : Assignment)
    (fields : CommonRoleCanonicalRows.Row Expr) :
    value (environment m) .actual (withTail fields (.primitive .emptyRecord [])) =
      widthSpineValue495 (actualWidthValues495 m fields) := by
  induction fields with
  | nil => rfl
  | cons r tl ih =>
    rcases r with ⟨k,v⟩
    change record k (value (environment m) .actual v)
      (value (environment m) .actual (withTail tl (.primitive .emptyRecord []))) = _
    rw [ih]
    rfl

theorem backed_raw_width_name_denotes_its_actual_values495
    {s : GeneralDeclarativeHead320.State} {completed : Nat → Prop}
    {support : Supported s completed} {name : Nat} {fields : CommonRoleCanonicalRows.Row Expr}
    (actual : Spine (restriction support) name fields (.primitive .emptyRecord []))
    (m : Assignment) (fit : GeneralDeclarativeHead320.Models s m) :
    Equivalent (m name).1 (widthSpineValue495 (actualWidthValues495 m fields)) := by
  have semantic := GeneralDeclarativeEqualities322.entails (was_named actual) m fit
  change Equivalent (m name).1
    (value (environment m) .actual (withTail fields (.primitive .emptyRecord []))) at semantic
  rwa [read_width_source_spine_evaluates495] at semantic

/-- Uses the real source ordinal for this mode and an independently
supported ordinary width spine at the same raw tail name. It neither
assumes nor proves that a where request was issued. -/
theorem actual_backed_width_tail_matches_parent_mask_iff495
    {p : Problem} {a : RawWhereSpan494} {mode : Mode} (original : a.atMode p mode)
    {completed : Nat → Prop} (support : Supported p.state.core.current.ordinary completed)
    {fields : CommonRoleCanonicalRows.Row Expr}
    (stored : Spine (restriction support) (byMode a.tail mode) fields
      (.primitive .emptyRecord [])) (m : I72.Model) (fit : Fits p.state m) :
    Equivalent (mask [a.label] (m.assignment (byMode a.root mode)).1)
      (m.assignment (byMode a.tail mode)).1 ↔ a.label ∉ fields.map Prod.fst := by
  have known := backed_raw_width_name_denotes_its_actual_values495 stored m.assignment fit.1.1
  have root := fit.1.1.2 _ original.2.1
  have fieldInt := fit.1.1.2 _ original.2.2
  change Equivalent (m.assignment (byMode a.root mode)).1
    (record a.label (m.assignment (byMode a.field mode)).1 (m.assignment (byMode a.tail mode)).1) at root
  change Equivalent (m.assignment (byMode a.field mode)).1 (.base .int) at fieldInt
  have folded := mask_equiv [a.label] (eqv_trans root (record_congr _ fieldInt known))
  have labels : (actualWidthValues495 m.assignment fields).map Prod.fst = fields.map Prod.fst := by
    simp [actualWidthValues495,List.map_map,Function.comp_def]
  have same := masked_parent_is_raw_width_tail_iff495 a.label (.base .int)
    (actualWidthValues495 m.assignment fields)
  rw [labels] at same
  exact ⟨fun eq => same.mp (eqv_trans (eqv_symm folded) (eqv_trans eq known)),
    fun yes => eqv_trans folded (eqv_trans (same.mpr yes) (eqv_symm known))⟩

/-- The real lower source spine exposes a constructor, not a chosen
model value or an assumed readiness bit. This does not select a child. -/
theorem backed_spine_at_the_actual_lower_makes_where_ready495
    (p : FullProblem) (a : RawWhereSpan494)
    {completed : Nat → Prop} (support : Supported p.old.state.core.current.ordinary completed)
    {fields : CommonRoleCanonicalRows.Row Expr} {terminal : Expr}
    (actual : Spine (restriction support) a.tail.lower fields terminal) :
    Ready support (spanWhereQuery494 p a).demand := by
  intro arg seen
  change arg ∈ [a.tail] at seen
  cases List.mem_singleton.mp seen
  cases fields with
  | nil =>
    cases ends actual with
    | width => exact ⟨_,head_known actual rfl⟩
    | exactEnd => exact ⟨_,head_known actual rfl⟩
  | cons row tl =>
    rcases row with ⟨label,val⟩
    exact ⟨_,head_known actual rfl⟩

theorem backed_lower_spine_refutes_a_raw_isolation_receipt495
    {p : FullProblem} {a : RawWhereSpan494} {c : RawTailCandidateClaim493} {w : List410.ExactEscapeWire}
    {completed : Nat → Prop} (support : Supported p.old.state.core.current.ordinary completed)
    {fields : CommonRoleCanonicalRows.Row Expr} {terminal : Expr}
    (actual : Spine (restriction support) a.tail.lower fields terminal) :
    checkOriginalCorrelatedIsolatedTail494 p a c w = false := by
  cases ran : checkOriginalCorrelatedIsolatedTail494 p a c w
  · rfl
  · obtain ⟨tag,known⟩ := backed_spine_at_the_actual_lower_makes_where_ready495 p a support actual
      a.tail List.mem_cons_self
    exact False.elim (checked_span_tail_has_no_available_lower_constructor494 ran support tag known)

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
