import Yulang.GeneralDeclarativeI65I74G09StabilityAndOldGate522
import Yulang.GeneralDeclarativeI65I74G09SignedAmbiguity522

set_option maxHeartbeats 54000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open WholeMerge517
open CandidateTape485
open ObservationAlternatives473 (Positions)
open PreparedDeclarations463 (CheckedTable)
open GeneralDeclarativePriority321 (RootRecurs)

private theorem g09_actual_raw_list_has_the_complete_visible_length522
    {p : FullProblem} {s : SourceLedger502 p} {start ds} (t : G09Roster522 s start ds) :
    t.rawOrdinals.length = ds.length := by
  induction t with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

private theorem g09_raw_index_is_the_same_literal_source_position522
    {p : FullProblem} {s : SourceLedger502 p} {start ds} (t : G09Roster522 s start ds)
    (j : Nat) (inside : j < ds.length) :
    t.rawOrdinals[j]? = (rosterCell485 p (start+j)).map Prod.fst := by
  induction t generalizing j with
  | nil => simp at inside
  | @cons i o d ds seat current tail ih =>
    cases j with
    | zero =>
      simp [G09Roster522.rawOrdinals,(roster_cell_reads_exactly_its_two_original_slots485 ..).mpr seat]
    | succ j =>
      have next := ih j (by simpa using inside)
      simpa only [G09Roster522.rawOrdinals,List.getElem?_cons_succ,
        show i+j.succ = i+1+j by omega] using next

/-- From two *independent* reads of the original ordered roster, the
existing G05 gate is safe iff no actually authorized visit has a
return. No fictional allSafe vector is an input to this theorem. -/
theorem the_verified_signed_ambiguity_gate_is_safe_iff_no_actual_candidate_has_an_authorized_return522
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (t : G09Roster522 s 0 (visible485 p)) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (law : ∀ o k, permit o k = true ↔ Allowed o k)
    {bits} (seen : readOpenSignedRoster519 p gd pos rel coords permit receipt = some bits) :
    gateOpenRoster519 p gd pos rel coords permit receipt = some (.allSafe t.rawOrdinals) ↔
      ∀ i : Fin (visible485 p).length, ¬ IndependentOpenReturn519 p gd pos rel coords Allowed i.val := by
  have signs := the_open_signed_roster_is_exact_for_every_independent_original_return519
    p gd pos rel coords permit receipt Allowed law seen
  have aligned : t.rawOrdinals = bits.map Prod.fst := by
    apply List.ext_getElem?
    intro j
    by_cases inside : j < (visible485 p).length
    · let i : Fin (visible485 p).length := ⟨j,inside⟩
      obtain ⟨ord,d,b,seat,flag,_⟩ := signs.2 i
      have loc := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr seat
      rw [g09_raw_index_is_the_same_literal_source_position522 t j inside]
      change rosterCell485 p j = some (ord,d) at loc
      change bits[j]? = some (ord,b) at flag
      simp [loc,List.getElem?_map,flag]
    · have a := g09_actual_raw_list_has_the_complete_visible_length522 t
      have b : (bits.map Prod.fst).length = (visible485 p).length := by simpa only [List.length_map] using signs.1
      rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  simp only [gateOpenRoster519,seen,Option.map_some,Option.some.injEq,
    safe_before_election_means_every_exact_slot_has_negative_result485,aligned,true_and]
  constructor
  · intro no i automatic
    obtain ⟨raw,d,bit,_,loc,sem⟩ := signs.2 i
    exact no raw (List.mem_of_getElem? ((sem.mpr automatic) ▸ loc))
  · intro no targetRaw bad
    obtain ⟨j,jAt,hit⟩ := List.mem_iff_getElem.mp bad
    let i : Fin (visible485 p).length := ⟨j,signs.1 ▸ jAt⟩
    obtain ⟨raw,d,bit,_,loc,sem⟩ := signs.2 i
    have atTrue : bits[j]? = some (targetRaw,true) := by
      rw [List.getElem?_eq_getElem jAt]
      exact congrArg some hit
    have same := congrArg Prod.snd (Option.some.inj (loc.symm.trans atTrue))
    exact no i (sem.mp same)

theorem independent_stable_signed_source_evidence_suffices_for_the_unmodified_g09_ambiguity_report522
    {p : FullProblem} {s : SourceLedger502 p} {n : Nat}
    (read : G09OriginalReader522 s) (t : G09Roster522 s 0 (visible485 p))
    (tape : EveryOriginalG09CellRead522 read t)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (receipt : G05SignedReceipt489 n) (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (law : ∀ o k, permit o k = true ↔ Allowed o k) {bits}
    (seen : readOpenSignedRoster519 p gd pos rel coords permit receipt = some bits)
    (raw : ¬RootRecurs p.old.state.core.current.ordinary p.old.root.demand)
    (ready : t.waiting = false)
    (no : ∀ i : Fin (visible485 p).length, ¬ IndependentOpenReturn519 p gd pos rel coords Allowed i.val)
    (many : ∃ a b, a ∈ t.matchIds ∧ b ∈ t.matchIds ∧ a ≠ b) :
    checkOriginalSignedG09Ambiguity522 read .stableFileEnd gd pos rel coords permit receipt
      t.canonicalIds X6Ambiguous417.report417 = true := by
  have safe := (the_verified_signed_ambiguity_gate_is_safe_iff_no_actual_candidate_has_an_authorized_return522
    t gd pos rel coords permit receipt Allowed law seen).mpr no
  apply (the_signed_g09_entry_is_equivalent_to_complete_original_assessments_and_exact_stable_report522 ..).mpr
  exact ⟨t,tape,rfl,raw,safe,ready,
    (distinct_two_ids_are_exactly_the_threshold_for_nonduplicated_ambiguity522 t.matchIds).mpr many,
    rfl,rfl,rfl,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
