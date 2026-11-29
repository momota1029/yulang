import Yulang.GeneralDeclarativeI65I74KnownFieldForOpenWhere494

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (Origin DeepHead)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeOrigins321 (Supported Backed restriction backed_iff)
open GeneralDeclarativeLowerKnown321 (Knows knows_row)
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485)
open GeneralDeclarations (Declaration)

/-- A raw positive locator, not the authority to use its row. A supported
source or an independently completed output can provide that authority. -/
structure OriginalOpenFieldConflictWire494 where
  row : Nat
  scalar : Inference.Base

def originalOpenFieldScalarRow494 (a : RawWhereSpan494) (w : OriginalOpenFieldConflictWire494) :
    Equation := ⟨a.field.center,.primitive (.scalar w.scalar) []⟩

def OriginalOpenFieldConflict494 (p : FullProblem) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) (w : OriginalOpenFieldConflictWire494) : Prop :=
  p.old.root.demand.arguments = [a.root] ∧
  (∃ o : Origin, p.old.state.core.origins[a.origins.center]? = some o ∧
    o.slot = a.root.center ∧ o.endpoint = openTerm a.label a.field.center a.tail.center) ∧
  openRow a.root.center a.label a.field.center a.tail.center ∈ p.old.state.core.current.ordinary.equations ∧
  OriginalRosterTailCandidate493 p (a.names .lower) c ∧
  p.old.state.core.current.ordinary.equations[w.row]? = some (originalOpenFieldScalarRow494 a w) ∧
  w.scalar ≠ .int

def checkOriginalOpenFieldConflict494 (p : FullProblem) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) (w : OriginalOpenFieldConflictWire494) : Bool :=
  originalWhereSpanArg494 p.old a.root &&
    (checkOriginalTailOrigin493 p.old a.origins.center (a.names .actual) &&
     (decide (openRow a.root.center a.label a.field.center a.tail.center ∈
        p.old.state.core.current.ordinary.equations) &&
      (checkOriginalRosterTailCandidate493 p (a.names .lower) c &&
       (decide (p.old.state.core.current.ordinary.equations[w.row]? =
          some (originalOpenFieldScalarRow494 a w)) && decide (w.scalar ≠ .int)))))

theorem check_original_open_field_conflict_exact494 (p : FullProblem) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) (w : OriginalOpenFieldConflictWire494) :
    checkOriginalOpenFieldConflict494 p a c w = true ↔ OriginalOpenFieldConflict494 p a c w := by
  simp only [checkOriginalOpenFieldConflict494,OriginalOpenFieldConflict494,Bool.and_eq_true,
    original_where_span_argument_exact494,checkOriginalTailOrigin493_exact,decide_eq_true_eq,
    checkOriginalRosterTailCandidate493_exact]
  rfl

/-- The exact retained scalar equation is at the checked wired index.
This makes no claim that it can be used in a projected state. -/
theorem checked_original_scalar_row_is_retained_at_its_index494 {p : FullProblem} {a : RawWhereSpan494}
    {c : RawTailCandidateClaim493} {w : OriginalOpenFieldConflictWire494}
    (checked : checkOriginalOpenFieldConflict494 p a c w = true) :
    p.old.state.core.current.ordinary.equations[w.row]? = some (originalOpenFieldScalarRow494 a w) :=
  ((check_original_open_field_conflict_exact494 p a c w).mp checked).2.2.2.2.1

theorem checked_scalar_conflict_with_backing_excludes_its_original_candidate_head494
    {p : FullProblem} {a : RawWhereSpan494} {c : RawTailCandidateClaim493} {w : OriginalOpenFieldConflictWire494}
    (checked : checkOriginalOpenFieldConflict494 p a c w = true)
    {completed : Nat → Prop} (support : Supported p.old.state.core.current.ordinary completed)
    (back : Backed support (originalOpenFieldScalarRow494 a w))
    (m : GeneralDeclarativeI65.I72.Model) (fit : Fits p.old.state m) :
    ∃ d : Declaration, OriginalRosterCell485 p c.index (c.ordinal,d) ∧
      ∀ capture : Nat → Capture, ¬ CommonRoleOutermostResolver.All₂
        (DeepHead p.old.state.core capture) p.old.root.demand.arguments d.head := by
  obtain ⟨args,_,recordRow,⟨d,cell,shape⟩,_,different⟩ :=
    (check_original_open_field_conflict_exact494 p a c w).mp checked
  have known : Knows (restriction support) a.field.center (.primitive (.scalar w.scalar) 0) :=
    knows_row (code := .primitive (.scalar w.scalar) []) ((backed_iff _ _).mpr back) rfl
  exact ⟨d,cell,actual_opposite_open_field_excludes_its_named_head494 args shape recordRow
    support different known m fit⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
