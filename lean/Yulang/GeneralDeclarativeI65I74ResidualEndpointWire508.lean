import Yulang.GeneralDeclarativeI65I74ResidualBackedRows508

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeRecordSpine330 (Spine Terminal)
open GeneralDeclarativeRecordResidual323 (withTail)
open CommonRoleCanonicalRows (Row)

inductive EndpointPath508 where
  | endHere (row : SourceRowRef508) (prefixLength : Nat)
  | nextRows (row : SourceRowRef508) (prefixLength : Nat) (tail : EndpointPath508)

/-- The continuation name comes from the actual RHS and is not data on
the wire. A terminal is taken only from the actual last RHS. -/
def readEndpointPath508 {p : FullProblem} (s : SourceLedger502 p) (atName : Nat) :
    EndpointPath508 → Option (Row Expr × Expr)
  | .endHere row prefixLength => do
    let e ← readAnchoredRhs508 s atName row
    splitOriginalPrefix508 prefixLength e
  | .nextRows row prefixLength tail => do
    let e ← readAnchoredRhs508 s atName row
    let (frontRows,rest) ← splitOriginalPrefix508 prefixLength e
    match rest with
    | .variable next => do
      let (suffix,ending) ← readEndpointPath508 s next tail
      pure (frontRows++suffix,ending)
    | _ => none

theorem replayed_endpoint_path_checks_the_exact_only_authored_route508
    {p : FullProblem} (s : SourceLedger502 p) (name : Nat) (w : EndpointPath508)
    (rows : Row Expr) (ending : Expr) (h : readEndpointPath508 s name w = some (rows,ending)) :
    AuthoredEndpoint508 s name rows ending := by
  induction w generalizing name rows ending with
  | endHere row len =>
    obtain ⟨rhs,got,split⟩ := Option.bind_eq_some_iff.mp h
    have anchored := backed_rhs_receipt_uses_actual_physical_authority508 s name row rhs got
    rw [(split_prefix_returns_exactly_the_original_physical_rhs508 len rhs rows ending split).2] at anchored
    by_cases closed : genuineTerminal508 ending = true
    · obtain ⟨owner,link,stored⟩ := anchored
      exact .known (.inline link ((terminal_bit_never_turns_an_open_rhs_into_a_terminal508 ending).mp closed) stored)
    · exact .front anchored (fun h => closed ((terminal_bit_never_turns_an_open_rhs_into_a_terminal508 ending).mpr h))
  | nextRows row len tail ih =>
    obtain ⟨rhs,got,more⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨frontRows,extra⟩,split,more⟩ := Option.bind_eq_some_iff.mp more
    cases extra <;> try contradiction
    rename_i next
    obtain ⟨⟨suffix,last⟩,following,eq⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨rowEq,endEq⟩ := Prod.mk.inj (Option.some.inj eq)
    subst rows
    subst ending
    have anchored := backed_rhs_receipt_uses_actual_physical_authority508 s name row rhs got
    rw [(split_prefix_returns_exactly_the_original_physical_rhs508 len rhs frontRows (.variable next) split).2] at anchored
    exact .through anchored (ih next suffix last following)

private theorem pathForPhysicalEnd508 {p : FullProblem} (s : SourceLedger502 p) (n : Nat)
    (rows : Row Expr) (ending : Expr)
    (named : GeneralDeclarativeCompoundSources338.Anchored (restriction s.backed) n (withTail rows ending)) :
    ∃ w, readEndpointPath508 s n w = some (rows,ending) := by
  obtain ⟨row,got⟩ := every_actual_anchored_rhs_has_a_backed_physical_receipt508 s n _ named
  exact ⟨.endHere row rows.length,by
    simp [readEndpointPath508,got,any_authored_physical_prefix_has_its_exact_length_cut508]⟩

private theorem pathForPhysicalPrefix508 {p : FullProblem} (s : SourceLedger502 p) (n next : Nat)
    (first last : Row Expr) (ending : Expr) (tail : EndpointPath508)
    (hasTail : readEndpointPath508 s next tail = some (last,ending))
    (named : GeneralDeclarativeCompoundSources338.Anchored (restriction s.backed) n (withTail first (.variable next))) :
    ∃ w, readEndpointPath508 s n w = some (first++last,ending) := by
  obtain ⟨row,got⟩ := every_actual_anchored_rhs_has_a_backed_physical_receipt508 s n _ named
  exact ⟨.nextRows row first.length tail,by
    simp [readEndpointPath508,got,any_authored_physical_prefix_has_its_exact_length_cut508,hasTail]⟩

theorem each_old_closed_spine_constructor_supplies_a_real_wire508
    {p : FullProblem} (s : SourceLedger502 p) {n : Nat} {rows : Row Expr} {ending : Expr}
    (source : Spine (restriction s.backed) n rows ending) :
    ∃ w, readEndpointPath508 s n w = some (rows,ending) := by
  induction source with
  | width link stored => exact pathForPhysicalEnd508 s _ [] _ ⟨_,link,stored⟩
  | exactEnd link stored => exact pathForPhysicalEnd508 s _ [] _ ⟨_,link,stored⟩
  | inline link _ stored => exact pathForPhysicalEnd508 s _ _ _ ⟨_,link,stored⟩
  | @cons root owner key payload next rows ending link stored _ ih =>
    obtain ⟨tail,read⟩ := ih
    exact pathForPhysicalPrefix508 s root next [(key,.variable payload)] rows ending tail read ⟨owner,link,stored⟩
  | @prefixed root owner front next last ending link stored _ ih =>
    obtain ⟨tail,read⟩ := ih
    exact pathForPhysicalPrefix508 s root next front last ending tail read ⟨owner,link,stored⟩

theorem endpoint_path_existence_is_exact_for_open_or_closed_authored_read508
    {p : FullProblem} (s : SourceLedger502 p) (name : Nat) (rows : Row Expr) (ending : Expr) :
    (∃ w, readEndpointPath508 s name w = some (rows,ending)) ↔ AuthoredEndpoint508 s name rows ending := by
  constructor
  · rintro ⟨w,read⟩
    exact replayed_endpoint_path_checks_the_exact_only_authored_route508 s name w rows ending read
  · intro source
    induction source with
    | known h => exact each_old_closed_spine_constructor_supplies_a_real_wire508 s h
    | front h _ => exact pathForPhysicalEnd508 s _ _ _ h
    | through h _ ih =>
      obtain ⟨tail,got⟩ := ih
      exact pathForPhysicalPrefix508 s _ _ _ _ _ tail got h

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
