import Yulang.GeneralDeclarativeI65I74G08FrozenGroupBody521
import Yulang.GeneralDeclarativeI65I74G07TransportOriginal509

set_option maxHeartbeats 42000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open ResidualScope508 (appendExactRows509 appendSourceLedger509 BuiltForest509 moveSelectedForest509
  moving_forest_preserves_original_physical_rows509)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)

/-- Applying B6 rows does not retell the roots, origins, written
patterns or observations. A source receipt can be indexed by the
postwrite problem without borrowing any of its new retained rows. -/
def plainEvidenceAfterOriginalWrites521 {p : FullProblem} {s : SourceLedger502 p} {r : G08PlainReport521}
    (rows : List (RetainedEquation p.state.base)) (j : G08PlainSource521 p s r) :
    G08PlainSource521 (appendExactRows509 p rows) (appendSourceLedger509 rows s) r :=
  ⟨j.decl,j.seat,j.written,j.headAt,j.several,j.arg,j.actual,j.whole,j.origin,j.originPresent,
    j.originalCenter,j.endpoint,j.issuer,j.lower,j.center,j.upper,j.copies,j.rawSafe⟩

def nominalEvidenceAfterOriginalWrites521 {p : FullProblem} {r : G08NominalReport521}
    (rows : List (RetainedEquation p.state.base)) (j : G08NominalSource521 p r) :
    G08NominalSource521 (appendExactRows509 p rows) r :=
  ⟨j.decl,j.seat,j.request,j.written,j.headAt,j.firstBinder,j.lastBinder,j.distinct,j.normalized,
    j.use,j.covariantMode,j.arg,j.actual,j.whole,j.lower,j.center,j.upper,j.copies,j.rawSafe⟩

def moveFrozenGroupAfterOriginalWrites521 {p : FullProblem} {s : SourceLedger502 p}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {vis i report}
    (rows : List (RetainedEquation p.state.base)) :
    G08GroupAtFrame521 s f vis i report →
        G08GroupAtFrame521 (appendSourceLedger509 rows s) f vis i report
  | .plain visible here j attached =>
    .plain visible here (plainEvidenceAfterOriginalWrites521 rows j) attached
  | .nominal visible here j attached =>
    .nominal visible here (nominalEvidenceAfterOriginalWrites521 rows j) attached

def moveFrozenTapeAfterOriginalWrites521 {p : FullProblem} {s : SourceLedger502 p}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    (rows : List (RetainedEquation p.state.base)) {vis i reports} :
    OrderedFrozenGroups521 s f vis i reports →
      OrderedFrozenGroups521 (appendSourceLedger509 rows s) f vis i reports
  | .nil => .nil
  | .cons a t => .cons (moveFrozenGroupAfterOriginalWrites521 rows a)
      (moveFrozenTapeAfterOriginalWrites521 rows t)

theorem mixed_packet_meaning_is_identical_on_both_sides_of_the_original_write_epoch521
    {p : FullProblem} {s : SourceLedger502 p}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {vis i report}
    (rows : List (RetainedEquation p.state.base)) (a : G08GroupAtFrame521 s f vis i report)
    (m : I72.Model) :
    GroupAtFrameMeaning521 (moveFrozenGroupAfterOriginalWrites521 rows a) m ↔ GroupAtFrameMeaning521 a m := by
  cases a <;> rfl


theorem moving_an_ordered_original_tape_across_its_write_epoch_needs_no_new_source_evidence521
    {p : FullProblem} {s : SourceLedger502 p}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    (rows : List (RetainedEquation p.state.base)) {vis i reports}
    (t : OrderedFrozenGroups521 s f vis i reports) :
    ∃ packets : List FrozenGroupWire521, packets.map Prod.fst = reports ∧
      (readOrderedFrozenGroups521 (appendSourceLedger509 rows s) f vis i packets).isSome = true :=
  independently_attached_groups_admit_finite_packets_in_their_complete_written_argument_order521
    (moveFrozenTapeAfterOriginalWrites521 rows t)

theorem ordinary_and_native_finite_source_existence_do_not_change_merely_by_retaining_writes521
    {p : FullProblem} (s : SourceLedger502 p) (rows : List (RetainedEquation p.state.base))
    (plain : G08PlainReport521) (nominal : G08NominalReport521) :
    ((∃ w, checkFinitePlain521 (appendExactRows509 p rows) (appendSourceLedger509 rows s) plain w = true) ↔
      ∃ w, checkFinitePlain521 p s plain w = true) ∧
    ((∃ w, checkFiniteNominal521 (appendExactRows509 p rows) nominal w = true) ↔
      ∃ w, checkFiniteNominal521 p nominal w = true) := by
  simp only [the_finite_plain_clause_is_exact_for_the_fixed_independent_source_without_a_join_row521,
    the_finite_nominal_clause_is_exact_for_the_fixed_independent_original_source521]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨j⟩
    exact ⟨⟨j.decl,j.seat,j.written,j.headAt,j.several,j.arg,j.actual,j.whole,j.origin,j.originPresent,
      j.originalCenter,j.endpoint,j.issuer,j.lower,j.center,j.upper,j.copies,j.rawSafe⟩⟩
  · rintro ⟨j⟩
    exact ⟨plainEvidenceAfterOriginalWrites521 rows j⟩
  · rintro ⟨j⟩
    exact ⟨⟨j.decl,j.seat,j.request,j.written,j.headAt,j.firstBinder,j.lastBinder,j.distinct,j.normalized,
      j.use,j.covariantMode,j.arg,j.actual,j.whole,j.lower,j.center,j.upper,j.copies,j.rawSafe⟩⟩
  · rintro ⟨j⟩
    exact ⟨nominalEvidenceAfterOriginalWrites521 rows j⟩

def moveFrozenBodyAfterOriginalWrites521
    {p : FullProblem} {s : SourceLedger502 p}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {vis reports}
    (rows : List (RetainedEquation p.state.base)) (b : BodyFromFrozenGroups521 s f vis reports) :
      BodyFromFrozenGroups521 (appendSourceLedger509 rows s) f vis reports :=
  ⟨b.nonempty,b.argumentCount,b.headCount,moveFrozenTapeAfterOriginalWrites521 rows b.tape,b.body,b.exactFrame⟩

def moveFrozenWhereAfterOriginalWrites521 {p : FullProblem} {qs : List I72.Request}
    (rows : List (RetainedEquation p.state.base)) (kids : BuiltForest509 p qs) :
    BuiltForest509 (appendExactRows509 p rows) qs := ⟨kids.1,moveSelectedForest509 rows kids.2⟩

theorem moving_the_already_selected_typed_body_does_not_regenerate_or_reorder_any_where_or_B6_row521
    {p : FullProblem} {s : SourceLedger502 p}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root} {vis reports}
    (rows : List (RetainedEquation p.state.base)) (b : BodyFromFrozenGroups521 s f vis reports)
    (kids : BuiltForest509 p b.body.kids) :
    literalPlainRootRows518 (p:=appendExactRows509 p rows) (moveFrozenBodyAfterOriginalWrites521 rows b).body
        (moveFrozenWhereAfterOriginalWrites521 rows kids) =
      literalPlainRootRows518 (p:=p) b.body kids := by
  change (show List (RetainedEquation p.state.base) from b.body.rows) ++
    (show List (RetainedEquation p.state.base) from ResidualScope508.originalForestRows509 (p:=appendExactRows509 p rows) (moveSelectedForest509 rows kids.2)) =
    (show List (RetainedEquation p.state.base) from b.body.rows) ++ ResidualScope508.originalForestRows509 kids.2
  exact congrArg (b.body.rows ++ ·) (moving_forest_preserves_original_physical_rows509 rows kids.2)

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
