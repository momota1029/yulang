import Yulang.GeneralDeclarativeI65I74G05FixedTapeReader491
import Yulang.GeneralDeclarativeI65I74G05DeferredBoundary489

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open LiteralVisits473 (Checkpoint)
open TypedRootSafety482 (requestRootCheck requestRootCheckSound AllRootSafe)

private theorem fixed_planned_tape_has_its_original_signed_order491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)}
    {plans : List (List (CandidateVisitKey485 n))}
    {permit : Nat → CandidateVisitKey485 n → Bool} {raw : List (Nat × PlannedCandidateWire485 n)}
    {bits : List (Nat × Bool)} {Actual : Nat → Prop}
    (Authorized : Nat → CandidateVisitKey485 n → Prop)
    (sound : ∀ i key, permit i key = true → Authorized i key)
    (coverage : IndependentCoverage485 p pos plans Actual)
    (ran : readTape485 p (readPlannedLocal485 p gd pos rel plans permit) raw = some bits) :
    raw.length = (visible485 p).length ∧ G05ExactSignedRoster489 p Actual bits := by
  let read := readPlannedLocal485 p gd pos rel plans permit
  let meaning : CandidateLocal (PlannedCandidateWire485 n) := fun ord d wire flag => read ord d wire = some flag
  have tape := (read_tape_reflects_the_actual_entire_visible_order485 p read meaning
    (fun _ _ _ _ => Iff.rfl) raw bits).mp ran
  obtain ⟨lenRaw,lenBits,indexed⟩ := whole_tape_has_exact_visible_length_and_original_slot_order485 p meaning tape
  have count : raw.length = (visible485 p).length := lenRaw.trans List.length_range
  refine ⟨count,⟨lenBits.trans List.length_range,?_⟩⟩
  intro i
  have inside : i.val < raw.length := count.symm ▸ i.isLt
  let packet := raw[i.val]'inside
  have atPacket : raw[i.val]? = some packet := List.getElem?_eq_getElem inside
  have atRange : (List.range (visible485 p).length)[i.val]? = some i.val := by simp [i.isLt]
  have zipped : ((List.range (visible485 p).length).zip raw)[i.val]? = some (i.val,packet) :=
    List.getElem?_zip_eq_some.mpr ⟨atRange,atPacket⟩
  obtain ⟨d,bit,origin,ranLocal,atBit⟩ := indexed i.val _ zipped
  obtain ⟨packetOrigin,keys,signs,keyAt,footprint,sign⟩ :=
    finite_local_tape_result_preserves_the_original_authorized_signed_footprint485 Authorized sound ranLocal
  have same := two_visible_slots_cannot_claim_one_original_registry_ordinal485 p packetOrigin origin
  change packet.2.visibleOrdinal = i.val at same
  have found : plans[i.val]? = some keys := by simpa only [same] using keyAt
  refine ⟨packet.1,d,bit,origin,atBit,?_⟩
  rw [←sign]
  exact (signed_footprint_accepts_positive_exactly_for_a_recursive_planned_visit485 footprint).trans
    (coverage i keys found).symm

private theorem no_argument_fixed_g05_roster_has_the_empty_visit_set_at_every_original_slot491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {permit : Nat → CandidateVisitKey485 n → Bool}
    {rows : List (ComputedOriginalCandidate486 n)} {Allowed : Nat → CandidateVisitKey485 n → Prop}
    (built : compileNoArgumentRoster488 p = some rows) :
    IndependentCoverage485 p pos (rows.map ComputedOriginalCandidate486.keys)
      (IndependentScopedReturn487 p gd pos rel [] Allowed) := by
  obtain ⟨canonical,compiled,_,_,slots⟩ := zero_demand_arg_roster_generates_exactly_one_empty_wire_per_visible_slot488
    p gd pos rel permit
  have same := Option.some.inj (compiled.symm.trans built)
  subst rows
  intro i keys atSlot
  obtain ⟨d,ord,original,computed⟩ := slots i
  have empty : keys = [] := Option.some.inj
    (by simpa [List.getElem?_map,computed] using atSlot.symm)
  constructor
  · intro wrong
    exact False.elim (empty_original_g05_coordinates_never_have_an_independent_candidate_recursion489 i.val wrong)
  · rintro ⟨key,member,_,_,_⟩
    simp [empty] at member

theorem a_fixed_g05_tape_carries_exact_original_guarded_roots_full_roster_and_signed_recursions491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {receipt : G05SignedReceipt489 n}
    {computed : List (ComputedOriginalCandidate486 n)} {bits : List (Nat × Bool)}
    (ran : recheckG05FixedTape491 p gd pos rel coords permit receipt = some (computed,bits))
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key) :
    receipt.roots.map Checkpoint.which = coords ∧
    AllRootSafe p.old.state.core pos (p.old.root.demand.arguments.map (·.lower)) coords ∧
    receipt.authoredTape.length = (visible485 p).length ∧
    G05ExactSignedRoster489 p (IndependentScopedReturn487 p gd pos rel coords Allowed) bits := by
  obtain ⟨atRoots,rootOK,built,raw⟩ := fixed_g05_tape_read_is_exactly_root_check_compilation_and_original_tape_replay491.mp ran
  have coverage : IndependentCoverage485 p pos (computed.map ComputedOriginalCandidate486.keys)
      (IndependentScopedReturn487 p gd pos rel coords Allowed) := by
    cases coords with
    | nil =>
      exact no_argument_fixed_g05_roster_has_the_empty_visit_set_at_every_original_slot491
        (gd := gd) (pos := pos) (rel := rel) (permit := permit) built
    | cons first tail =>
      exact compiled_scoped_tape_covers_its_independent_original_recursion_predicate487
        built Allowed lawful
  obtain ⟨len,signs⟩ := fixed_planned_tape_has_its_original_signed_order491
    (IndependentlyAuthorizedAtVisibleSlot487 p Allowed)
    (permit_at_original_slot_only_uses_authority_from_its_actual_original_ordinal487
      (fun ord key => (lawful ord key).mp)) coverage raw
  exact ⟨atRoots,atRoots ▸ requestRootCheckSound p pos rel receipt.roots rootOK,len,signs⟩

theorem two_valid_fixed_g05_tapes_at_the_same_exact_scope_produce_the_same_checked_geometry491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {a b : G05SignedReceipt489 n}
    {first second : G05CheckedTape491 n}
    (one : recheckG05FixedTape491 p gd pos rel coords permit a = some first)
    (two : recheckG05FixedTape491 p gd pos rel coords permit b = some second)
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key) :
    first = second := by
  obtain ⟨rowsA,bitsA⟩ := first
  obtain ⟨rowsB,bitsB⟩ := second
  have compA := (fixed_g05_tape_read_is_exactly_root_check_compilation_and_original_tape_replay491.mp one).2.2.1
  have compB := (fixed_g05_tape_read_is_exactly_root_check_compilation_and_original_tape_replay491.mp two).2.2.1
  have rows := Option.some.inj (compA.symm.trans compB)
  have signA := (a_fixed_g05_tape_carries_exact_original_guarded_roots_full_roster_and_signed_recursions491
    one Allowed lawful).2.2.2
  have signB := (a_fixed_g05_tape_carries_exact_original_guarded_roots_full_roster_and_signed_recursions491
    two Allowed lawful).2.2.2
  exact Prod.ext rows (exact_g05_signed_roster_is_unique_in_original_order489 signA signB)

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
