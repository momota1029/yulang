import Yulang.GeneralDeclarativeI65I74G09SiblingAutomaticEntry523
import Yulang.GeneralDeclarativeI65I74G09SiblingSignedMeaning523

set_option maxHeartbeats 53000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508
open SourceSupport502 (SourceLedger502)
open WholeMerge517
open CandidateTape485
open ObservationAlternatives473 (Positions)
open PreparedDeclarations463 (CheckedTable)

/-- Computed source IDs in original order and the existing no-write
ambiguity result. No reported IDs, verdict, output expectation, or
sibling wire is supplied to this producer. None is not a new verdict. -/
def emitG09AmbiguityFromPhysicalSiblings523 {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (table : List (PhysicalEvent509 p)) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (atFileEnd : Bool) (read : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) : Option (List Nat × Checker408.Result) := do
  let wire ← produceG09SiblingPassFromPhysicalTable523 table owner ownerSlot whereIdx
  let rows ← readG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot whereIdx wire
  let t ← readG09OriginalRoster522 read 0 (visible485 p)
  let epoch := g09EpochFromRetainedRows523 p atFileEnd rows
  let signed := gateOpenRoster519 p gd pos rel coords permit receipt
  if checkStableG09Ambiguity522 t epoch signed t.canonicalIds X6Ambiguous417.report417 then
    some (t.canonicalIds,X6Ambiguous417.report417)
  else none

private theorem g09_stable_emit_iff_exact_verifier523 {p : FullProblem} {s : SourceLedger502 p}
    (t : G09Roster522 s 0 (visible485 p)) (epoch : G09Epoch522)
    (signed : Option PreElection485) (ids : List Nat) (r : Checker408.Result) :
    (if checkStableG09Ambiguity522 t epoch signed t.canonicalIds X6Ambiguous417.report417 then
      some (t.canonicalIds,X6Ambiguous417.report417) else none) = some (ids,r) ↔
    checkStableG09Ambiguity522 t epoch signed ids r = true := by
  constructor
  · intro produced
    cases ok : checkStableG09Ambiguity522 t epoch signed t.canonicalIds X6Ambiguous417.report417 with
    | false => simp [ok] at produced
    | true =>
      have eq := Option.some.inj (by simpa only [ok,ite_true] using produced)
      obtain ⟨ki,rr⟩ := Prod.mk.inj eq
      rw [←ki,←rr]
      exact ok
  · intro accepted
    obtain ⟨_,_,_,_,_,hi,ht,hv,hw⟩ :=
      (stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522 ..).mp accepted
    have same : r = X6Ambiguous417.report417 := by
      cases r
      simp only at ht hv hw
      subst_vars
      rfl
    subst r
    subst ids
    simp [accepted]

theorem the_ordinary_output_free_g09_producer_emits_exactly_the_report_the_source_checker_accepts523
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (table : List (PhysicalEvent509 p)) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (atFileEnd : Bool) (read : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (ids : List Nat) (r : Checker408.Result) :
    emitG09AmbiguityFromPhysicalSiblings523 table owner ownerSlot whereIdx atFileEnd read
       gd pos rel coords permit receipt = some (ids,r) ↔
    checkG09WithPhysicalSiblingTable523 table owner ownerSlot whereIdx atFileEnd read
       gd pos rel coords permit receipt ids r = true := by
  cases built : produceG09SiblingPassFromPhysicalTable523 table owner ownerSlot whereIdx with
  | none => simp [emitG09AmbiguityFromPhysicalSiblings523,checkG09WithPhysicalSiblingTable523,built]
  | some wire =>
    cases rows : readG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot whereIdx wire with
    | none => simp [emitG09AmbiguityFromPhysicalSiblings523,checkG09WithPhysicalSiblingTable523,
        checkG09AfterOriginalSiblingPass523,built,rows]
    | some batch =>
      cases tape : readG09OriginalRoster522 read 0 (visible485 p) with
      | none => simp [emitG09AmbiguityFromPhysicalSiblings523,checkG09WithPhysicalSiblingTable523,
          checkG09AfterOriginalSiblingPass523,checkOriginalSignedG09Ambiguity522,built,rows,tape]
      | some t =>
        simpa [emitG09AmbiguityFromPhysicalSiblings523,checkG09WithPhysicalSiblingTable523,
          checkG09AfterOriginalSiblingPass523,checkOriginalSignedG09Ambiguity522,built,rows,tape] using
          (g09_stable_emit_iff_exact_verifier523 t (g09EpochFromRetainedRows523 p atFileEnd batch)
            (gateOpenRoster519 p gd pos rel coords permit receipt) ids r)

theorem emitted_g09_ambiguity_cannot_set_any_focal_or_sibling_output523
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (table : List (PhysicalEvent509 p)) (owner : I72.Request) (ownerSlot whereIdx : Nat)
    (atFileEnd : Bool) (read : G09OriginalReader522 s)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (ids : List Nat) (r : Checker408.Result)
    (emit : emitG09AmbiguityFromPhysicalSiblings523 table owner ownerSlot whereIdx atFileEnd read
      gd pos rel coords permit receipt = some (ids,r)) :
    r.writes = [] := by
  have ok := (the_ordinary_output_free_g09_producer_emits_exactly_the_report_the_source_checker_accepts523 ..).mp emit
  obtain ⟨_,_,_,_,_,_,_,exactReport⟩ :=
    (the_automatic_g09_sibling_entry_is_exact_for_its_independent_finite_physical_scope523 ..).mp ok
  exact exactReport.2.2.2.2.2.2.2.2

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
