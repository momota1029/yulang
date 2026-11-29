import Yulang.GeneralDeclarativeI65I74G08LiteralBodyRead518
import Yulang.GeneralDeclarativeI65I74G08SignedGate518

set_option maxHeartbeats 30000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeI65 (frameWhereKids400)
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485

def readElectedPlainBody518 {p : FullProblem} {rows : List Equation}
    (c : SelectedG08Cell518 p rows) : Option (LiteralG08Body518 p.old.state p.old.root) :=
  match c.evidence with
  | .legacy _ => none
  | .wholePlain actual => readLiteralG08Body518 actual.frame actual.ready.identified

theorem after_election_B6_read_does_not_replace_any_literal_source_frame_or_where_address518
    {p rows} (c : SelectedG08Cell518 p rows) (b : LiteralG08Body518 p.old.state p.old.root)
    (yes : readElectedPlainBody518 c = some b) :
    ∃ (a : PlainCandidateAtOriginalSlot518 p rows c.raw c.decl),
      c.evidence = .wholePlain a ∧ b.frame = a.frame ∧ b.kids = frameWhereKids400 a.frame ∧
        b.frame.ordinal = c.raw ∧ b.frame.decl = c.decl := by
  cases kind : c.evidence with
  | legacy _ => simp [readElectedPlainBody518,kind] at yes
  | wholePlain a =>
    have exact := the_body_reader_preserves_original_frame_and_where_requests518 a.frame a.ready.identified b
      (by simpa [readElectedPlainBody518,kind] using yes)
    exact ⟨a,rfl,exact.1,exact.2,(congrArg (·.ordinal) exact.1).trans a.exactOrdinal,
      (congrArg (·.decl) exact.1).trans a.exactDecl⟩

def readActualSelectedPlainBody518 {p : FullProblem} {rows : List Equation} {n : Nat}
    (read : OriginalCandidateReader518 p rows) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) :
    Option (SelectedG08Cell518 p rows × LiteralG08Body518 p.old.state p.old.root) := do
  let tape ← readActualG08Roster518 read 0 (visible485 p)
  let selected ← selectG08WithOriginalSignedReceipt518 tape gd pos rel coords permit receipt
  let body ← readElectedPlainBody518 selected
  some (selected,body)

theorem successful_plain_body_read_connects_exact_full_signed_election_to_literal_B6_and_where518
    {p : FullProblem} {rows : List Equation} {n : Nat}
    (read : OriginalCandidateReader518 p rows) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (c : SelectedG08Cell518 p rows) (body : LiteralG08Body518 p.old.state p.old.root)
    (yes : readActualSelectedPlainBody518 read gd pos rel coords permit receipt = some (c,body)) :
    (∃ t : ActualG08Roster518 p rows 0 (visible485 p),
      HasReadAllActualG08Slots518 read t ∧
      ActualG08UniqueSelection518 t (gateG05FixedReceipt491 p gd pos rel coords permit receipt) c) ∧
    ∃ a : PlainCandidateAtOriginalSlot518 p rows c.raw c.decl,
      c.evidence = .wholePlain a ∧ body.frame = a.frame ∧ body.kids = frameWhereKids400 a.frame ∧
      readLiteralG08Body518 a.frame a.ready.identified = some body := by
  obtain ⟨t,original,yes⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨picked,selected,yes⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨b,ran,exact⟩ := Option.bind_eq_some_iff.mp yes
  have same := Prod.mk.inj (Option.some.inj exact)
  rcases same with ⟨rfl,rfl⟩
  have guard := (g08_unique_selection_is_exactly_full_original_signed_safe_tape_and_single_hit518 t _ _).mp selected
  obtain ⟨a,kind,frame,kids,_,_⟩ :=
    after_election_B6_read_does_not_replace_any_literal_source_frame_or_where_address518 picked b ran
  exact ⟨⟨t,successful_G08_roster_reads_each_actual_candidate_without_substituting_a_diagnostic518
    read t original,guard⟩,a,kind,frame,kids,by simpa [readElectedPlainBody518,kind] using ran⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
