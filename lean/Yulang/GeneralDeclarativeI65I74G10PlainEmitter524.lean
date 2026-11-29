import Yulang.GeneralDeclarativeI65I74G10PlainReport524
import Yulang.GeneralDeclarativeI65I74G07OrderedTreeReplay509

namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)
open WholeMerge517
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open ResidualScope508 (ReadActualEvents509 ForestCode509 BuiltForest509 replayOriginalForest509 rawRootBit508)
open GeneralDeclarativeWitnessTree349 (dictionaryTree eq_tree eq_result)
open WhereAssociated432 (compare_writes_exact432)

def exactPlainG10Result524 {p : FullProblem}
    (body : LiteralG08Body518 p.old.state p.old.root) (kids : BuiltForest509 p body.kids) : Checker408.Result :=
  let dictionary := literalPlainRootDictionary518 body kids
  ⟨dictionaryTree dictionary,.selected dictionary,literalPlainRootWrites518 body kids⟩

def emitFromPlainBody524 {p : FullProblem} (read : ReadActualEvents509 p)
    (body : LiteralG08Body518 p.old.state p.old.root) (wire : ForestCode509) : Option Checker408.Result :=
  if rawRootBit508 p then none
  else (replayOriginalForest509 read body.kids wire).map (exactPlainG10Result524 body)

theorem emitted_plain_result_is_exactly_the_report_checked_against_the_same_literal_forest524
    {p : FullProblem} (read : ReadActualEvents509 p) (body : LiteralG08Body518 p.old.state p.old.root)
    (wire : ForestCode509) (r : Checker408.Result) :
    emitFromPlainBody524 read body wire = some r ↔ checkPlainRootWithOriginalWhere518 read body r wire = true := by
  cases raw : rawRootBit508 p
  · cases found : replayOriginalForest509 read body.kids wire with
    | none => simp [emitFromPlainBody524,checkPlainRootWithOriginalWhere518,raw,found]
    | some kids =>
      simp only [emitFromPlainBody524,checkPlainRootWithOriginalWhere518,raw,Bool.false_eq_true,ite_false,
        found,Option.map_some,Option.some.injEq,Bool.and_eq_true,eq_tree,eq_result,compare_writes_exact432]
      constructor
      · rintro rfl
        exact ⟨⟨rfl,rfl⟩,rfl⟩
      · rintro ⟨⟨tree,verdict⟩,writes⟩
        cases r
        simp only at tree verdict writes
        subst_vars
        rfl
  · simp [emitFromPlainBody524,checkPlainRootWithOriginalWhere518,raw]

/-- The selected head, dictionary and physical rows are all produced;
there is no reported winner or proposed RHS in the input. -/
def emitSignedG10Plain524 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (children : ReadActualEvents509 p)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (wire : ForestCode509) : Option Checker408.Result := do
  let chosen ← readSignedG10PlainBody524 read gd pos rel coords permit receipt
  emitFromPlainBody524 children chosen.2.body wire

theorem genuine_signed_g10_report_emission_iff_exact_checked_physical_report524
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (children : ReadActualEvents509 p)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (wire : ForestCode509) (r : Checker408.Result) :
    emitSignedG10Plain524 read children gd pos rel coords permit receipt wire = some r ↔
      checkSignedG10PlainReport524 read children gd pos rel coords permit receipt r wire = true := by
  cases found : readSignedG10PlainBody524 read gd pos rel coords permit receipt with
  | none => simp [emitSignedG10Plain524,checkSignedG10PlainReport524,found]
  | some actual =>
    simpa only [emitSignedG10Plain524,checkSignedG10PlainReport524,found,Bind.bind,Option.bind] using
      emitted_plain_result_is_exactly_the_report_checked_against_the_same_literal_forest524 children actual.2.body wire r

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524
