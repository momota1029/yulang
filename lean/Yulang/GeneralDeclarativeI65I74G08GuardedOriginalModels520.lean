import Yulang.GeneralDeclarativeI65I74G08GuardedRosterExact520
import Yulang.GeneralDeclarativeI65Rivals367

set_option maxHeartbeats 26000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeI65 (SourceHead declared_application_not_ordinary rigid_candidate_excludes_a_source_head)
open GeneralNominalCenteredHeadMatExpressions (translate)
open CandidateTape485

/-- Restricted to the two named positive lanes the G08 assessment can
store. The old native/joined rule has a declared constructor, so it
cannot be the normalized ordinary outer code that this receipt checks. -/
theorem a_guarded_outer_rival_excludes_also_the_exact_legacy_named_joined_lane520
    {p : FullProblem} {s : SourceLedger502 p} {i ord d}
    (cell : OriginalRosterCell485 p i (ord,d)) (r : GuardedOuterRival520 s i ord d)
    (m : I72.Model) (fit : Fits p.old.state m) :
    ¬ Nonempty (SourceHead p.old.state.core p.old.root d) := by
  rintro ⟨old⟩
  cases old with
  | ordered captures ordered =>
    exact (guarded_true_outer_rival_excludes_both_legacy_and_new_whole_plain_in_every_old_fit520
      cell r m fit).1 ⟨captures,GeneralDeclarativeI65.deep_heads_sound ordered m fit⟩
  | joined old =>
    have getRaw := r.outer.headAt
    rw [old.head] at getRaw
    cases j : r.key.headArgument with
    | zero =>
      have same : old.written = r.outer.raw := by simpa [j] using getRaw
      have received := r.outer.written
      unfold normalizedOriginalCode520 at received
      rw [←same,old.normalized] at received
      have notOrdinary := declared_application_not_ordinary
        (s:=p.old.state.core) (ps:=[.var old.firstBinder]) (old.co ▸ old.use.sourced)
      simp only [translate.eq_4,translate.eq_5,notOrdinary,bind,Option.bind] at received
      cases received
    | succ n => simp [j] at getRaw

abbrev NoSupportedOriginalNamedCandidate520 (p : FullProblem) (d : Declaration) (ord : Nat) : Prop :=
  ¬ Nonempty (SourceHead p.old.state.core p.old.root d) ∧
    ∀ rows, ¬ Nonempty (PlainCandidateAtOriginalSlot518 p rows ord d)

inductive GuardedCellInRoster520 {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    {j ord d} :
    {i : Nat} → {ds : List Declaration} → GuardedG08Roster520 s rows i ds →
    GuardedG08Assessment520 s rows j ord d → Prop where
  | first {ds} (cell : OriginalRosterCell485 p j (ord,d))
      (atCell : GuardedG08Assessment520 s rows j ord d) (rest : GuardedG08Roster520 s rows (j+1) ds) :
      GuardedCellInRoster520 (.cons cell atCell rest) atCell
  | next {i raw decl ds} {rest : GuardedG08Roster520 s rows (i+1) ds}
      (cell : OriginalRosterCell485 p i (raw,decl)) (one : GuardedG08Assessment520 s rows i raw decl)
      {atCell : GuardedG08Assessment520 s rows j ord d}
      (later : GuardedCellInRoster520 rest atCell) : GuardedCellInRoster520 (.cons cell one rest) atCell

theorem every_listed_rival_has_an_assessment_at_its_exact_original_roster_cell520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation} {i ds}
    (t : GuardedG08Roster520 s rows i ds) (j : Nat) {ord d}
    (whereAt : ds[j]? = some d) (seat : OriginalRosterCell485 p (i+j) (ord,d)) :
    ∃ a : GuardedG08Assessment520 s rows (i+j) ord d, GuardedCellInRoster520 t a := by
  induction t generalizing j with
  | nil => simp at whereAt
  | @cons i raw decl ds found one tail ih =>
    cases j with
    | zero =>
      have sameDecl : decl = d := by simpa using whereAt
      subst decl
      have atOrd : raw = ord := congrArg Prod.fst (Option.some.inj (
        ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr found).symm.trans
          ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr seat)))
      subst raw
      exact ⟨one,.first found _ _⟩
    | succ k =>
      have equal : i + k.succ = (i+1)+k := by omega
      change ∃ a : GuardedG08Assessment520 s rows (i+k.succ) ord d,
        GuardedCellInRoster520 (.cons found one tail) a
      rw [equal]
      obtain ⟨a,member⟩ := ih k (by simpa using whereAt) (equal ▸ seat)
      exact ⟨a,.next found one member⟩

theorem any_actual_positive_is_in_the_checked_summary_with_its_combined_original_coordinates520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation} {i ds j ord d}
    {t : GuardedG08Roster520 s rows i ds} (a : PositiveOriginalCandidate518 p rows ord d)
    {assessed : GuardedG08Assessment520 s rows j ord d}
    (stored : GuardedCellInRoster520 t assessed)
    (identity : assessed = .unchanged (.matched a)) :
    ∃ cell : OriginalRosterCell485 p j (ord,d), ⟨j,ord,d,cell,a⟩ ∈ t.summary.positives := by
  induction stored with
  | first cell verdict tail =>
    cases identity
    exact ⟨cell,List.mem_cons_self⟩
  | next cell one came ih =>
    obtain ⟨exactCell,there⟩ := ih identity
    refine ⟨exactCell,?_⟩
    cases one with
    | guarded => exact there
    | unchanged old =>
      cases old with
      | matched => exact List.mem_cons_of_mem _ there
      | incompatible | waiting => exact there

theorem any_actual_pending_sets_the_same_waiting_flag_in_the_checked_summary520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation} {i ds j ord d}
    {t : GuardedG08Roster520 s rows i ds}
    (a : GeneralDeclarativeI65.PendingCandidate p.old.state.core p.old.root d)
    {assessed : GuardedG08Assessment520 s rows j ord d}
    (stored : GuardedCellInRoster520 t assessed)
    (identity : assessed = .unchanged (.waiting a)) :
    t.summary.waiting = true := by
  induction stored with
  | first => cases identity; rfl
  | next cell one _ ih =>
    have earlier := ih identity
    cases one with
    | guarded => exact earlier
    | unchanged old =>
      cases old with
      | waiting => rfl
      | matched | incompatible => exact earlier

theorem every_nonselected_visible_rival_of_a_guarded_winner_has_a_real_exclusion_in_any_old_fit520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (t : GuardedG08Roster520 s rows 0 (visible485 p)) (gate : Option PreElection485)
    (c : SelectedG08Cell518 p rows) (chosen : electGuardedSummary520 t.summary gate = some c)
    (j ord : Nat) (d : Declaration) (listed : (visible485 p)[j]? = some d)
    (cell : OriginalRosterCell485 p j (ord,d)) (other : j ≠ c.visible)
    (m : I72.Model) (fit : Fits p.old.state m) :
    NoSupportedOriginalNamedCandidate520 p d ord := by
  have seat : OriginalRosterCell485 p (0+j) (ord,d) := by simpa only [Nat.zero_add] using cell
  obtain ⟨a,recorded⟩ := every_listed_rival_has_an_assessment_at_its_exact_original_roster_cell520 t j listed seat
  obtain ⟨_,_,settled,unique⟩ :=
    (the_guarded_summary_selects_exactly_one_actual_positive_after_raw_and_signed_safety520 ..).mp chosen
  cases a with
  | guarded clash =>
    exact ⟨a_guarded_outer_rival_excludes_also_the_exact_legacy_named_joined_lane520 seat clash m fit,
      (guarded_true_outer_rival_excludes_both_legacy_and_new_whole_plain_in_every_old_fit520 seat clash m fit).2⟩
  | unchanged old =>
    cases old with
    | waiting pending =>
      exact False.elim (Bool.noConfusion (settled.symm.trans
        (any_actual_pending_sets_the_same_waiting_flag_in_the_checked_summary520 pending recorded rfl)))
    | matched hit =>
      obtain ⟨pos,found⟩ := any_actual_positive_is_in_the_checked_summary_with_its_combined_original_coordinates520 hit recorded rfl
      rw [unique] at found
      have against : 0+j = c.visible := congrArg SelectedG08Cell518.visible (List.mem_singleton.mp found)
      exact False.elim (other ((Nat.zero_add j).symm.trans against))
    | incompatible native =>
      exact ⟨fun ⟨head⟩ => rigid_candidate_excludes_a_source_head native head m fit,
        fun _ ⟨plain⟩ => verified_whole_plain_candidate_and_an_original_native_miss_at_the_same_row_are_disjoint518
          plain native⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
