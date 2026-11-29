import Yulang.GeneralDeclarativeI65I74G08PairedGuardedRivalModels520
import Yulang.GeneralDeclarativeI65I74G08ProduceReadyOuterRival520

set_option maxHeartbeats 31000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502
open GeneralDeclarations (Declaration)
open GeneralDeclarativeLowerKnown321 (Ready)
open G06Scope498 (G06ConflictKey498)
open CandidateTape485
open GeneralDeclarativeHead320 (Equation)

structure ReadyPairedNegative520 {p : FullProblem} (s : SourceLedger502 p) (i ord : Nat) (d : Declaration) where
  key : G06ConflictKey498
  exactCell : OriginalRosterCell485 p i (ord,d)
  coordinates : key.index = i ∧ key.ordinal = ord
  supported : Ready s.backed p.old.root.demand
  guarded : GuardedSourceClash507 s key

def readReadyPairedNegative520 {p : FullProblem} (s : SourceLedger502 p) {i ord d}
    (cell : OriginalRosterCell485 p i (ord,d)) (key : G06ConflictKey498) (token : List Nat) :
    Option (ReadyPairedNegative520 s i ord d) :=
  if seen : key.index = i ∧ key.ordinal = ord ∧ allOriginalLowersReady520 s = true ∧
      readGuardedSourceClash507 s key token = true then
    some ⟨key,cell,⟨seen.1,seen.2.1⟩,
      (checked_lower_readiness_means_every_original_lower_has_independent_known_support520 s).mp seen.2.2.1,
      ((checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507 s ..).mp seen.2.2.2).1⟩
  else none

theorem the_ready_paired_rival_reads_its_old_guarded_source_key_without_any_auxiliary_outer_coordinates520
    {p : FullProblem} {s : SourceLedger502 p} {i ord d}
    (n : ReadyPairedNegative520 s i ord d) :
    readReadyPairedNegative520 s n.exactCell n.key [] = some n := by
  cases n with
  | mk key actual whereAt ready guard =>
    have low := (checked_lower_readiness_means_every_original_lower_has_independent_known_support520 s).mpr ready
    have yes := (checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507 s key []).mpr ⟨guard,rfl⟩
    simp [readReadyPairedNegative520,whereAt.1,whereAt.2,low,yes]

theorem a_checked_ready_paired_negative_retains_its_exact_source_key_and_empty_original_token520
    {p : FullProblem} {s : SourceLedger502 p} {i ord d}
    (cell : OriginalRosterCell485 p i (ord,d)) {key token}
    {n : ReadyPairedNegative520 s i ord d} (accepted : readReadyPairedNegative520 s cell key token = some n) :
    n.key = key ∧ token = [] := by
  unfold readReadyPairedNegative520 at accepted
  split at accepted
  · rename_i yes
    cases Option.some.inj accepted
    exact ⟨rfl,((checked_clash_receipt_exactly_iff_its_guarded_old_source_meaning507 s ..).mp yes.2.2.2).2⟩
  · contradiction

theorem every_ready_paired_negative_refutes_the_same_visible_named_candidate_in_every_old_fit520
    {p : FullProblem} {s : SourceLedger502 p} {i ord d}
    (n : ReadyPairedNegative520 s i ord d) (m : I72.Model) (fit : Fits p.old.state m) :
    NoSupportedOriginalNamedCandidate520 p d ord := by
  have original : OriginalRosterCell485 p n.key.index (n.key.ordinal,d) := by
    simpa only [n.coordinates.1,n.coordinates.2] using n.exactCell
  simpa only [n.coordinates.2] using
    all_guarded_paired_source_rivals_have_no_old_named_or_new_plain_match_in_any_old_fit520 original n.guarded m fit

def produceReadyPairedNegative520 {p : FullProblem} (s : SourceLedger502 p) {i ord d}
    (cell : OriginalRosterCell485 p i (ord,d)) : Option (ReadyPairedNegative520 s i ord d) :=
  (sourceClashKeySuperset503 s).findSome? fun key => readReadyPairedNegative520 s cell key []

theorem the_finite_paired_rival_producer_is_exact_on_the_actual_ready_I103_guarded_negative_relation520
    {p : FullProblem} (s : SourceLedger502 p) {i ord d} (cell : OriginalRosterCell485 p i (ord,d)) :
    (produceReadyPairedNegative520 s cell).isSome = true ↔ Nonempty (ReadyPairedNegative520 s i ord d) := by
  constructor
  · intro found
    obtain ⟨n,_⟩ := Option.isSome_iff_exists.mp found
    exact ⟨n⟩
  · rintro ⟨n⟩
    simp only [produceReadyPairedNegative520,List.isSome_findSome?,List.any_eq_true]
    have eligible := all_real_source_clashes_have_keys_in_the_finite_pinned_original_catalogue503 s n.key n.guarded.1
    have literal := the_ready_paired_rival_reads_its_old_guarded_source_key_without_any_auxiliary_outer_coordinates520 n
    exact ⟨n.key,eligible,by rw [literal]; rfl⟩

theorem every_ready_direct_outer_rival_is_also_in_the_paired_source_scope520
    {p : FullProblem} {s : SourceLedger502 p} {i ord d}
    (cell : OriginalRosterCell485 p i (ord,d)) (r : GuardedOuterRival520 s i ord d)
    (ready : Ready s.backed p.old.root.demand) :
    ∃ broad : ReadyPairedNegative520 s i ord d, broad.key = r.key ∧
      readReadyPairedNegative520 s cell broad.key [] = some broad := by
  let wide : ReadyPairedNegative520 s i ord d := ⟨r.key,cell,r.sameSlot,ready,r.guarded⟩
  exact ⟨wide,rfl,the_ready_paired_rival_reads_its_old_guarded_source_key_without_any_auxiliary_outer_coordinates520 wide⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
