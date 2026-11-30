import Yulang.GeneralDeclarativeI65I74G15AfterElection529

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)
open CandidateTape485 (PreElection485)
open OriginalElection524 (Seat524 ExactG10Winner524)

structure RootWhereAddress529 where
  root : List Nat
  role : Nat
  declarationOrdinal : Nat
  seat : Seat524
  deriving DecidableEq, Repr

structure SeatedWhereWire529 where
  address : RootWhereAddress529
  whereReport : WhereReport529
  deriving Repr

def ElectedWhereReport529.address {R : SourcePrimitives} {p : FullProblem}
    {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    (o : ElectedWhereReport529 R read) : RootWhereAddress529 :=
  ⟨p.old.root.occurrence,p.old.root.demand.role,o.frame.frame.ordinal,o.seat⟩

def ElectedWhereReport529.wire {R : SourcePrimitives} {p : FullProblem}
    {s : SourceLedger502 p} {read : G09OriginalReader522 s}
    (o : ElectedWhereReport529 R read) : SeatedWhereWire529 :=
  ⟨o.address,o.source.report⟩

def checkSeatedWhere529 {R : SourcePrimitives} {p : FullProblem}
    {s : SourceLedger502 p} (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (cat : WhereCatalogue529 R read) (offered : SeatedWhereWire529) : Bool :=
  match prepareOriginalWhere529 read gate cat with
  | none => false
  | some expected =>
    decide (offered.address = expected.address) &&
      checkWhereReport529 expected.frame.frame expected.source.trees offered.whereReport

theorem the_checked_structural_where_envelope_includes_the_original_root_and_candidate_address529
    {R : SourcePrimitives} {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (cat : WhereCatalogue529 R read) (offered : SeatedWhereWire529) :
    checkSeatedWhere529 read gate cat offered = true ↔
      ∃ expected : ElectedWhereReport529 R read,
        prepareOriginalWhere529 read gate cat = some expected ∧ offered = expected.wire := by
  unfold checkSeatedWhere529
  cases h : prepareOriginalWhere529 read gate cat with
  | none => simp
  | some x =>
    rw [Bool.and_eq_true,decide_eq_true_eq,
      where_report_checker_compares_whole_tape_and_ordered_diagnostic_tree529]
    constructor
    · rintro ⟨address,body⟩
      refine ⟨x,rfl,?_⟩
      cases offered
      simp only [ElectedWhereReport529.wire,SeatedWhereWire529.mk.injEq]
      exact ⟨address,body⟩
    · rintro ⟨other,same,rfl⟩
      cases Option.some.inj same
      exact ⟨rfl,rfl⟩

theorem even_a_clause_free_report_must_match_the_original_root_and_raw_candidate_ordinal529
    {R : SourcePrimitives} {p : FullProblem} {s : SourceLedger502 p}
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (cat : WhereCatalogue529 R read) (r : SeatedWhereWire529)
    (ok : checkSeatedWhere529 read gate cat r = true) :
    r.address.root = p.old.root.occurrence ∧
      ∃ x : ElectedWhereReport529 R read,
        ExactG10Winner524 read gate x.seat ∧ r.address.seat.raw = x.seat.raw := by
  obtain ⟨x,h,rfl⟩ :=
    (the_checked_structural_where_envelope_includes_the_original_root_and_candidate_address529
      read gate cat r).mp ok
  exact ⟨rfl,x,(actual_G15_report_read_reflects_the_same_G10_seat_and_actual_where_catalogue529
    read gate cat x).mp h |>.1,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529
