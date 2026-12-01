import Yulang.GeneralDeclarativeI65I74G08OpenTerminalMeaning519

set_option maxHeartbeats 34000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485

def IndependentOpenReturn519 {n : Nat} (p : FullProblem)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (roots : List (Fin n))
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (i : Nat) : Prop :=
  ∃ ord d, OriginalRosterCell485 p i (ord,d) ∧
    ∃ key, IndependentOpenPlannedKey519 p gd pos rel i 0 roots (Allowed ord) key ∧
      OpenKeyReturns519 p.old.state.core pos key

theorem a_signed_open_candidate_returns_true_iff_an_independent_authorized_original_trail_returns519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    {ord d packet bit} (read : ExactOpenLocal519 p gd pos rel palette coords permit Allowed ord d packet bit) :
    bit = true ↔ IndependentOpenReturn519 p gd pos rel coords Allowed packet.visibleOrdinal := by
  obtain ⟨here,result,bits,compiled,exact,sign⟩ := read
  have seat := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr here
  have keys : ∀ k, k ∈ result.keys ↔ IndependentOpenPlannedKey519 p gd pos rel packet.visibleOrdinal 0 coords (Allowed ord) k := by
    unfold compileOpenCandidate519 at compiled
    simp only [seat,bind,Option.bind] at compiled
    split at compiled
    · cases args : compileOpenArguments519 p gd pos rel palette packet.visibleOrdinal (permit ord) 0 coords with
      | none => simp [args] at compiled
      | some plan =>
        obtain ⟨ks,ws⟩ := plan
        have same : (⟨ord,ks,⟨packet.visibleOrdinal,ws⟩⟩ : ComputedOriginalCandidate486 n) = result :=
          Option.some.inj (by simpa [args] using compiled)
        subst result
        intro k
        exact computed_open_key_plan_covers_iff_the_independent_original_trails_at_all_actual_arguments519
          p gd pos rel palette _ (permit ord) (Allowed ord) (lawful ord) 0 coords k args
    · cases compiled
  rw [←sign,any_open_candidate_sign_is_true_iff_an_exact_planned_key_independently_returns519 exact]
  constructor
  · rintro ⟨k,shows,returns⟩
    exact ⟨ord,d,here,k,(keys k).mp shows,returns⟩
  · rintro ⟨other,otherDecl,otherHere,k,shows,returns⟩
    have atSource := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr otherHere
    have same : other = ord := congrArg Prod.fst (Option.some.inj (atSource.symm.trans seat))
    subst other
    exact ⟨k,(keys k).mpr shows,returns⟩

theorem the_open_signed_roster_is_exact_for_every_independent_original_return519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    {bits} (ran : readOpenSignedRoster519 p gd pos rel coords permit receipt = some bits) :
    G05ExactSignedRoster489 p (IndependentOpenReturn519 p gd pos rel coords Allowed) bits := by
  obtain ⟨length,atEvery⟩ := an_open_signed_result_retains_every_visible_entry_in_order519
    p gd pos rel coords permit receipt Allowed lawful ran
  refine ⟨length,?_⟩
  intro i
  obtain ⟨ord,d,wire,flag,actual,_,index,atBit,checked⟩ := atEvery i
  have result := a_signed_open_candidate_returns_true_iff_an_independent_authorized_original_trail_returns519
    p gd pos rel _ coords permit Allowed lawful checked
  exact ⟨ord,d,flag,actual,atBit,index ▸ result⟩

theorem the_explicit_open_gate_never_overrides_an_independent_required_return519
    {n : Nat} {p : FullProblem} {rows}
    (t : ActualG08Roster518 p rows 0 (visible485 p)) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key)
    (i : Fin (visible485 p).length) (recur : IndependentOpenReturn519 p gd pos rel coords Allowed i.val) :
    selectWithOpenSignedRoster519 t gd pos rel coords permit receipt = none := by
  cases seen : readOpenSignedRoster519 p gd pos rel coords permit receipt with
  | none =>
    exact genuine_required_cycle_absence_or_changed_ordinal_list_never_yields_a_new_selected_candidate518
      t [] _ (.inl (by simp [gateOpenRoster519,seen]))
  | some bits =>
    have scope := the_open_signed_roster_is_exact_for_every_independent_original_return519
      p gd pos rel coords permit receipt Allowed lawful seen
    obtain ⟨ord,d,flag,seat,atBit,fact⟩ := scope.2 i
    have ok : flag = true := fact.mpr recur
    exact open_pre_election_uses_the_unchanged_raw_signed_priority_and_does_not_accept_a_true_visit519
      t gd pos rel coords permit receipt seen ord (List.mem_of_getElem? (ok ▸ atBit))

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
