import Yulang.GeneralDeclarativeI65I74OriginalOriginSpans497
import Yulang.GeneralDeclarativeI65I74OriginalWhereRoster497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeWitnessOrigins350 (Table Attached)
open RetainedFull445 (FullProblem)

inductive WhereAvailability497 where
  | delayed
  | ready
  deriving DecidableEq

structure OriginalAvailabilityReceipt497 where
  span : RawWhereSpan494
  claim : RawTailCandidateClaim493
  availability : WhereAvailability497
  digest : OriginalWhereDigest496

def WhereAvailability497.report (state : WhereAvailability497) (site : OriginalWhereDigest496) :
    OriginalWhereReport496 :=
  match state with
  | .delayed => .lowerDelayed site
  | .ready => .lowerReady site

def availabilityReceiptFrom497 (a : RawWhereSpan494) (c : RawTailCandidateClaim493) :
    Option OriginalWhereReport496 → Option OriginalAvailabilityReceipt497
  | some (.lowerDelayed site) => some ⟨a,c,.delayed,site⟩
  | some (.lowerReady site) => some ⟨a,c,.ready,site⟩
  | _ => none

theorem availability_receipt_constructor_exact497 (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) (found : Option OriginalWhereReport496)
    (r : OriginalAvailabilityReceipt497) :
    availabilityReceiptFrom497 a c found = some r ↔
      a = r.span ∧ c = r.claim ∧ found = some (r.availability.report r.digest) := by
  rcases r with ⟨span,claim,status,key⟩
  cases status <;> rcases found with _|out <;>
    try cases out <;> simp [availabilityReceiptFrom497,WhereAvailability497.report,
      OriginalAvailabilityReceipt497.mk.injEq]
  all_goals simp [availabilityReceiptFrom497,WhereAvailability497.report]

def originalAvailabilityAt497 (p : FullProblem) (t : Table) (i : Nat) :
    List OriginalAvailabilityReceipt497 :=
  (originalWhereSpans497 p.old).filterMap fun a => do
    let c ← decodeOriginalTail497 p (a.names .lower) i
    availabilityReceiptFrom497 a c (inspectOriginalTailCell497 p a c t)

def OriginalAvailabilityMeaning497 {p : FullProblem} {t : Table}
    (att : Attached p.old.state.core.current.ordinary t) (i : Nat)
    (r : OriginalAvailabilityReceipt497) : Prop :=
  r.claim.index = i ∧ OriginalRosterTailCandidate493 p (r.span.names .lower) r.claim ∧
  OriginalWhereReportMeaning496 att r.span r.claim (r.availability.report r.digest)

theorem availability_meaning_implies_its_own_full_span497 {p : FullProblem} {t : Table}
    {att : Attached p.old.state.core.current.ordinary t} {i : Nat} {r : OriginalAvailabilityReceipt497}
    (rel : OriginalAvailabilityMeaning497 att i r) : OriginalWhereSpan496 p.old r.span := by
  rcases r with ⟨span,claim,status,digest⟩
  cases status
  all_goals
    have h := rel.2.2
    exact h.1.2.2.2.1

theorem original_availability_enumeration_is_complete_and_exact497 {p : FullProblem} {t : Table}
    (att : Attached p.old.state.core.current.ordinary t) (safe : ¬ RootCycle p.old.state p.old.root)
    (i : Nat) (r : OriginalAvailabilityReceipt497) :
    r ∈ originalAvailabilityAt497 p t i ↔ OriginalAvailabilityMeaning497 att i r := by
  simp only [originalAvailabilityAt497,List.mem_filterMap,original_where_span_reader_is_exact497]
  constructor
  · rintro ⟨a,_,tested⟩
    cases ran : decodeOriginalTail497 p (a.names .lower) i with
    | none => simp [ran] at tested
    | some c =>
      rw [ran] at tested
      obtain ⟨sameA,sameC,result⟩ := (availability_receipt_constructor_exact497 ..).mp tested
      have scope := (decode_original_tail_exact497 ..).mp ran
      rw [original_cell_inspection_is_c496_off_raw_root497 _ _ _ _ safe] at result
      rw [sameA,sameC] at scope result
      exact ⟨scope.1,scope.2,(check_original_where_report_exact496 att ..).mp (decide_eq_true result)⟩
  · intro rel
    have ran := (decode_original_tail_exact497 p (r.span.names .lower) i r.claim).mpr ⟨rel.1,rel.2.1⟩
    have result := of_decide_eq_true ((check_original_where_report_exact496 att ..).mpr rel.2.2)
    refine ⟨r.span,availability_meaning_implies_its_own_full_span497 rel,?_⟩
    rw [ran]
    change availabilityReceiptFrom497 r.span r.claim (inspectOriginalTailCell497 p r.span r.claim t) = some r
    rw [original_cell_inspection_is_c496_off_raw_root497 _ _ _ _ safe]
    exact (availability_receipt_constructor_exact497 ..).mpr ⟨rfl,rfl,result⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
