import Yulang.GeneralDeclarativeI65I74G17Goal531

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)
open CandidateTape485
open OriginalElection524
open OriginalDefault526
open WholeMerge517
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)

def supportedRequiredHeads531 {R : SourcePrimitives} {s : FullState} {q : Request}
    {allow : PortAuthority531 s.base} {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : PhysicalArgumentScopes531 R s q allow arc) (neededAt : Fin q.demand.arguments.length → Bool) : Bool :=
  (List.finRange q.demand.arguments.length).all fun i =>
    !(neededAt i) || independent531 (a.scope i).w.table (a.scope i).root

theorem required_head_preflight_reads_only_the_given_original_demands531
    {R : SourcePrimitives} {s : FullState} {q : Request}
    {allow : PortAuthority531 s.base} {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : PhysicalArgumentScopes531 R s q allow arc) (neededAt : Fin q.demand.arguments.length → Bool) :
    supportedRequiredHeads531 a neededAt = true ↔
      ∀ i, neededAt i = true → ScopedIndependentReceipt531 (a.scope i) := by
  constructor
  · intro result i yes
    have row := (List.all_eq_true.mp result) i (by simp)
    have mark : independent531 (a.scope i).w.table (a.scope i).root = true := by
      simpa [yes] using row
    exact (independent_mark_reflects_real_receipt_along_an_original_path531 ..).mp
      ((independent_is_authored_or_completed_at_one_original_site531 ..).mp mark)
  · intro source
    apply List.all_eq_true.mpr
    intro i _
    cases r : neededAt i with
    | false => simp
    | true =>
      have mark := (independent_is_authored_or_completed_at_one_original_site531 ..).mpr
        ((independent_mark_reflects_real_receipt_along_an_original_path531 ..).mpr (source i r))
      simp [mark]

/-- Compatibility adapter, not a new compiler entry. It takes the
existing source-required head positions as an input, not every
possible constructor occurrence. The old preflight/election is
unchanged on eligible heads, including the signed veto. -/
def readAfterRequiredHeads531 {R : SourcePrimitives} {p : FullProblem} {s : SourceLedger502 p}
    {allow : PortAuthority531 p.state.base} {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : PhysicalArgumentScopes531 R p.state p.root allow arc)
    (neededAt : Fin p.root.demand.arguments.length → Bool)
    (read : G09OriginalReader522 s) (gate : Option PreElection485) :
      Option ((seat : Seat524) × SelectedOutputFrame526 read seat) :=
  if checkRawDemandCycle496 p.state.base.core.current.ordinary p.root.demand then none else
    if supportedRequiredHeads531 a neededAt then readSelectedOutputFrame526 read gate else none

theorem G17_eligibility_does_not_replace_the_exact_G10_winner531
    {R : SourcePrimitives} {p : FullProblem} {s : SourceLedger502 p}
    {allow : PortAuthority531 p.state.base} {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : PhysicalArgumentScopes531 R p.state p.root allow arc)
    (neededAt : Fin p.root.demand.arguments.length → Bool)
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (seat : Seat524) (old : SelectedOutputFrame526 read seat) :
    readAfterRequiredHeads531 a neededAt read gate = some ⟨seat,old⟩ ↔
      ¬ RootCycle p.state.base p.root ∧
      (∀ i, neededAt i = true → ScopedIndependentReceipt531 (a.scope i)) ∧
      ExactG10Winner524 read gate seat := by
  rw [← required_head_preflight_reads_only_the_given_original_demands531 a neededAt]
  have raw : checkRawDemandCycle496 p.state.base.core.current.ordinary p.root.demand = true ↔
      RootCycle p.state.base p.root := check_raw_demand_cycle_exact496 ..
  cases r : checkRawDemandCycle496 p.state.base.core.current.ordinary p.root.demand <;>
    cases h : supportedRequiredHeads531 a neededAt <;>
    simp_all [readAfterRequiredHeads531,selected_output_frame_reflects_original_complete_head_election526]

theorem an_actual_unfinished_required_head_is_not_a_failed_candidate531
    {R : SourcePrimitives} {p : FullProblem} {s : SourceLedger502 p}
    {allow : PortAuthority531 p.state.base} {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : PhysicalArgumentScopes531 R p.state p.root allow arc)
    (neededAt : Fin p.root.demand.arguments.length → Bool)
    (read : G09OriginalReader522 s) (gate : Option PreElection485)
    (i : Fin p.root.demand.arguments.length) (needed : neededAt i = true)
    (held : rawPending531 p.state.base p.root (a.scope i).w.table (a.scope i).root = .genuinePending) :
    readAfterRequiredHeads531 a neededAt read gate = none := by
  cases h : readAfterRequiredHeads531 a neededAt read gate with
  | none => rfl
  | some result =>
    rcases result with ⟨seat,old⟩
    have offered := (G17_eligibility_does_not_replace_the_exact_G10_winner531 ..).mp h
    have actual := (independent_mark_reflects_real_receipt_along_an_original_path531 ..).mpr (offered.2.1 i needed)
    exact (((raw_safe_genuine_pending_is_not_a_missing_head_observation531 ..).mp held).2.1 actual).elim

theorem a_real_signed_candidate_return_still_excludes_election_after_G17_readiness531
    {R : SourcePrimitives} {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    {allow : PortAuthority531 p.state.base} {arc : PhysicalSite531 → PhysicalSite531 → Prop}
    (a : PhysicalArgumentScopes531 R p.state p.root allow arc)
    (neededAt : Fin p.root.demand.arguments.length → Bool)
    (read : G09OriginalReader522 s) (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    (i : Fin (visible485 p).length) (returns : IndependentOpenReturn519 p gd pos rel coords Allowed i.val) :
    readAfterRequiredHeads531 a neededAt read (gateOpenRoster519 p gd pos rel coords permit receipt) = none := by
  cases h : readAfterRequiredHeads531 a neededAt read (gateOpenRoster519 p gd pos rel coords permit receipt) with
  | none => rfl
  | some result =>
    rcases result with ⟨seat,old⟩
    have chosen := (G17_eligibility_does_not_replace_the_exact_G10_winner531 ..).mp h |>.2.2
    have signed : signedOriginalSeat524 read gd pos rel coords permit receipt = some seat :=
      (original_election_is_exactly_unique_matched_seat_of_complete_independent_list524 ..).mpr chosen
    obtain ⟨_,_,_,_,_,noReturn,_,_⟩ :=
      (g10_election_is_exact_against_independent_signed_K2_on_the_same_complete_source524
        read gd pos rel coords permit receipt Allowed lawful seat).mp signed
    exact (noReturn i returns).elim

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
