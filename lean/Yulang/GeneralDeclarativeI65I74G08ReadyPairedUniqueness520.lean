import Yulang.GeneralDeclarativeI65I74G08ReadyPairedReport520

set_option maxHeartbeats 32000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarations (Declaration)
open CandidateTape485
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)

inductive PairedCellStored520 {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    {j ord d} :
    {i : Nat} → {ds : List Declaration} → ReadyPairedRoster520 s rows i ds →
    PairedAssessment520 s rows j ord d → Prop where
  | here {ds} (atSource : OriginalRosterCell485 p j (ord,d))
      (one : PairedAssessment520 s rows j ord d) (rest : ReadyPairedRoster520 s rows (j+1) ds) :
      PairedCellStored520 (.cons atSource one rest) one
  | there {i raw decl ds} {rest : ReadyPairedRoster520 s rows (i+1) ds}
      (atSource : OriginalRosterCell485 p i (raw,decl))
      (one : PairedAssessment520 s rows i raw decl) {candidate : PairedAssessment520 s rows j ord d}
      (later : PairedCellStored520 rest candidate) :
      PairedCellStored520 (.cons atSource one rest) candidate

theorem the_paired_roster_contains_each_actual_visible_decl_at_its_exact_combined_source_slot520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation} {i ds}
    (t : ReadyPairedRoster520 s rows i ds) (j : Nat) {ord d} (index : ds[j]? = some d)
    (atSource : OriginalRosterCell485 p (i+j) (ord,d)) :
    ∃ a : PairedAssessment520 s rows (i+j) ord d, PairedCellStored520 t a := by
  induction t generalizing j with
  | nil => simp at index
  | @cons i raw decl ds seat one rest ih =>
    cases j with
    | zero =>
      have same : decl = d := by simpa using index
      subst decl
      have atRaw : raw = ord := congrArg Prod.fst (Option.some.inj
        (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr seat).symm.trans
          ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr atSource)))
      subst raw
      exact ⟨one,.here seat _ _⟩
    | succ k =>
      have shifted : i+k.succ = (i+1)+k := by omega
      change ∃ a : PairedAssessment520 s rows (i+k.succ) ord d, PairedCellStored520 (.cons seat one rest) a
      rw [shifted]
      obtain ⟨got,through⟩ := ih k (by simpa using index) (shifted ▸ atSource)
      exact ⟨got,.there seat one through⟩

theorem a_stored_paired_positive_contributes_exactly_its_original_address_to_the_positive_list520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation} {i ds j ord d}
    {t : ReadyPairedRoster520 s rows i ds} {recorded : PairedAssessment520 s rows j ord d}
    (item : PairedCellStored520 t recorded) (actual : PositiveOriginalCandidate518 p rows ord d)
    (category : recorded = .inl (.matched actual)) :
    ∃ atSource : OriginalRosterCell485 p j (ord,d), ⟨j,ord,d,atSource,actual⟩ ∈ t.summary.positives := by
  induction item with
  | here cell one rest => cases category; exact ⟨cell,List.mem_cons_self⟩
  | there cell one _ ih =>
    obtain ⟨actualCell,listed⟩ := ih category
    refine ⟨actualCell,?_⟩
    cases one with
    | inr => exact listed
    | inl previous =>
      cases previous with
      | matched => exact List.mem_cons_of_mem _ listed
      | waiting | incompatible => exact listed

theorem an_original_waiting_paired_cell_retains_the_original_waiting_flag520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation} {i ds j ord d}
    {t : ReadyPairedRoster520 s rows i ds} {recorded : PairedAssessment520 s rows j ord d}
    (item : PairedCellStored520 t recorded)
    (actual : GeneralDeclarativeI65.PendingCandidate p.old.state.core p.old.root d)
    (category : recorded = .inl (.waiting actual)) : t.summary.waiting = true := by
  induction item with
  | here => cases category; rfl
  | there cell one _ ih =>
    have later := ih category
    cases one with
    | inr => exact later
    | inl previous =>
      cases previous with
      | waiting => rfl
      | matched | incompatible => exact later

theorem the_ready_paired_winner_excludes_all_other_actual_named_or_plain_candidates_in_every_old_fit520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (t : ReadyPairedRoster520 s rows 0 (visible485 p)) (gate : Option PreElection485)
    (c : SelectedG08Cell518 p rows) (picked : electGuardedSummary520 t.summary gate = some c)
    (j ord : Nat) (d : Declaration) (cell : OriginalRosterCell485 p j (ord,d)) (different : j ≠ c.visible)
    (m : I72.Model) (fit : Fits p.old.state m) :
    NoSupportedOriginalNamedCandidate520 p d ord := by
  have seat : OriginalRosterCell485 p (0+j) (ord,d) := by simpa only [Nat.zero_add] using cell
  obtain ⟨candidate,recorded⟩ :=
    the_paired_roster_contains_each_actual_visible_decl_at_its_exact_combined_source_slot520 t j cell.1 seat
  obtain ⟨_,_,settled,only⟩ :=
    (the_guarded_summary_selects_exactly_one_actual_positive_after_raw_and_signed_safety520 ..).mp picked
  cases candidate with
  | inr paired => exact every_ready_paired_negative_refutes_the_same_visible_named_candidate_in_every_old_fit520 paired m fit
  | inl old =>
    cases old with
    | incompatible native =>
      exact ⟨fun ⟨source⟩ => GeneralDeclarativeI65.rigid_candidate_excludes_a_source_head native source m fit,
        fun _ ⟨plain⟩ => verified_whole_plain_candidate_and_an_original_native_miss_at_the_same_row_are_disjoint518
          plain native⟩
    | waiting wait =>
      exact False.elim (Bool.noConfusion (settled.symm.trans
        (an_original_waiting_paired_cell_retains_the_original_waiting_flag520 recorded wait rfl)))
    | matched positive =>
      obtain ⟨whereAt,h⟩ :=
        a_stored_paired_positive_contributes_exactly_its_original_address_to_the_positive_list520 recorded positive rfl
      rw [only] at h
      have same : 0+j = c.visible := congrArg SelectedG08Cell518.visible (List.mem_singleton.mp h)
      exact False.elim (different ((Nat.zero_add j).symm.trans same))

theorem raw_structural_K2_always_blocks_the_new_paired_election_not_only_a_missing_or_waiting_packet520
    {p : FullProblem} {s : SourceLedger502 p} {rows : List Equation}
    (t : ReadyPairedRoster520 s rows 0 (visible485 p)) (gate : Option PreElection485)
    (recur : GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand) :
    electGuardedSummary520 t.summary gate = none := by
  have raw := (check_raw_demand_cycle_exact496 ..).mpr recur
  simp [electGuardedSummary520,raw]

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
