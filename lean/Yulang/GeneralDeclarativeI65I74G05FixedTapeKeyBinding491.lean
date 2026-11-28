import Yulang.GeneralDeclarativeI65I74G05FixedTapePriority491

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)

private theorem original_g05_footprint_keys_are_read_from_every_path_wire491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {i : Nat} {Allowed : CandidateVisitKey485 n → Prop}
    {keys : List (CandidateVisitKey485 n)} {paths : List (CandidatePathWire485 n)} {bits : List Bool}
    (exact : ExactCandidateFootprint485 p gd pos rel i Allowed keys paths bits) :
    paths.map candidateVisitKey485 = keys := by
  induction exact with
  | nil => rfl
  | cons _ _ _ _ ih => exact congrArg (List.cons _) ih

theorem checked_fixed_g05_packet_binds_the_complete_ordered_visit_keys_at_its_original_slot491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {receipt : G05SignedReceipt489 n}
    {computed : List (ComputedOriginalCandidate486 n)} {bits : List (Nat × Bool)}
    (ran : recheckG05FixedTape491 p gd pos rel coords permit receipt = some (computed,bits)) :
    ∀ i : Fin (visible485 p).length, ∃ packet entry d, receipt.authoredTape[i.val]? = some packet ∧
      computed[i.val]? = some entry ∧ OriginalRosterCell485 p i.val (packet.1,d) ∧
      packet.2.visibleOrdinal = i.val ∧ packet.2.paths.map candidateVisitKey485 = entry.keys := by
  obtain ⟨_,_,_,read⟩ := fixed_g05_tape_read_is_exactly_root_check_compilation_and_original_tape_replay491.mp ran
  let plans := computed.map ComputedOriginalCandidate486.keys
  let readSlot := readPlannedLocal485 p gd pos rel plans (permitAtOriginalVisibleSlot486 p permit)
  let relation : CandidateLocal (PlannedCandidateWire485 n) := fun ord d wire bit => readSlot ord d wire = some bit
  have exact := (read_tape_reflects_the_actual_entire_visible_order485 p readSlot relation
    (fun _ _ _ _ => Iff.rfl) receipt.authoredTape bits).mp read
  obtain ⟨len,_,each⟩ := whole_tape_has_exact_visible_length_and_original_slot_order485 p relation exact
  intro i
  have inside : i.val < receipt.authoredTape.length := by simpa only [len,List.length_range] using i.isLt
  let packet := receipt.authoredTape[i.val]'inside
  have atPacket : receipt.authoredTape[i.val]? = some packet := List.getElem?_eq_getElem inside
  have atRange : (List.range (visible485 p).length)[i.val]? = some i.val := by simp [i.isLt]
  have zipped : ((List.range (visible485 p).length).zip receipt.authoredTape)[i.val]? = some (i.val,packet) :=
    List.getElem?_zip_eq_some.mpr ⟨atRange,atPacket⟩
  obtain ⟨d,bit,source,checkedSlot,_⟩ := each i.val (i.val,packet) zipped
  obtain ⟨packetOrigin,keys,signed,atKeys,physical,_⟩ :=
    finite_local_tape_result_preserves_the_original_authorized_signed_footprint485
      (fun _ _ => True) (fun _ _ _ => True.intro) checkedSlot
  have index := two_visible_slots_cannot_claim_one_original_registry_ordinal485 p packetOrigin source
  change packet.2.visibleOrdinal = i.val at index
  have expected : plans[i.val]? = some keys := by simpa only [index] using atKeys
  cases found : computed[i.val]? with
  | none => simp [plans,List.getElem?_map,found] at expected
  | some entry =>
    have same : entry.keys = keys := Option.some.inj (by simpa [plans,List.getElem?_map,found] using expected)
    exact ⟨packet,entry,d,atPacket,rfl,source,index,
      (original_g05_footprint_keys_are_read_from_every_path_wire491 physical).trans same.symm⟩

/-- A cached packet cannot be interpreted as a different visit list
merely by changing the permission callback. Both reads check all paths. -/
theorem the_same_successful_g05_receipt_cannot_change_any_original_visit_list_between_permissions491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permitA permitB : Nat → CandidateVisitKey485 n → Bool} {receipt : G05SignedReceipt489 n}
    {rowsA rowsB : List (ComputedOriginalCandidate486 n)} {bitsA bitsB : List (Nat × Bool)}
    (readA : recheckG05FixedTape491 p gd pos rel coords permitA receipt = some (rowsA,bitsA))
    (readB : recheckG05FixedTape491 p gd pos rel coords permitB receipt = some (rowsB,bitsB)) :
    ∀ i : Fin (visible485 p).length, ∃ a b, rowsA[i.val]? = some a ∧
      rowsB[i.val]? = some b ∧ a.keys = b.keys := by
  intro i
  obtain ⟨packetA,a,d,atA,computedA,_,_,keysA⟩ :=
    checked_fixed_g05_packet_binds_the_complete_ordered_visit_keys_at_its_original_slot491 readA i
  obtain ⟨packetB,b,e,atB,computedB,_,_,keysB⟩ :=
    checked_fixed_g05_packet_binds_the_complete_ordered_visit_keys_at_its_original_slot491 readB i
  have same := Option.some.inj (atA.symm.trans atB)
  subst packetB
  exact ⟨a,b,computedA,computedB,keysA.symm.trans keysB⟩

/-- When a checked receipt is reused, every independently permitted
actual visit must still be present at each original candidate ordinal,
even if the set of recursive candidates has not changed. -/
theorem a_reusable_g05_receipt_certifies_the_same_independent_visit_set_at_every_original_candidate491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permitA permitB : Nat → CandidateVisitKey485 n → Bool} {receipt : G05SignedReceipt489 n}
    {rowsA rowsB : List (ComputedOriginalCandidate486 n)} {bitsA bitsB : List (Nat × Bool)}
    (readA : recheckG05FixedTape491 p gd pos rel coords permitA receipt = some (rowsA,bitsA))
    (readB : recheckG05FixedTape491 p gd pos rel coords permitB receipt = some (rowsB,bitsB))
    (A B : Nat → CandidateVisitKey485 n → Prop)
    (lawA : ∀ ord key, permitA ord key = true ↔ A ord key)
    (lawB : ∀ ord key, permitB ord key = true ↔ B ord key)
    (i : Fin (visible485 p).length) (ord : Nat) (d : GeneralDeclarations.Declaration)
    (original : OriginalRosterCell485 p i.val (ord,d)) (key : CandidateVisitKey485 n) :
    (∃ root arg, (root,arg) ∈ coords.zipIdx ∧
      ∃ head : OriginalArgumentStart486 p gd pos i.val arg root,
        IndependentScopedVisit487 rel arg head.site (A ord) key) ↔
    (∃ root arg, (root,arg) ∈ coords.zipIdx ∧
      ∃ head : OriginalArgumentStart486 p gd pos i.val arg root,
        IndependentScopedVisit487 rel arg head.site (B ord) key) := by
  cases coords with
  | nil => simp
  | cons first rest =>
    have compiledA := (fixed_g05_tape_read_is_exactly_root_check_compilation_and_original_tape_replay491.mp readA).2.2.1
    have compiledB := (fixed_g05_tape_read_is_exactly_root_check_compilation_and_original_tape_replay491.mp readB).2.2.1
    obtain ⟨a,e,atA,sourceA,_,visitsA⟩ :=
      successful_scoped_roster_reads_every_actual_visible_slot_and_its_exact_independent_visits487
        (by simpa only [compileG05AtCheckedDemand491] using compiledA) i A lawA
    obtain ⟨b,f,atB,sourceB,_,visitsB⟩ :=
      successful_scoped_roster_reads_every_actual_visible_slot_and_its_exact_independent_visits487
        (by simpa only [compileG05AtCheckedDemand491] using compiledB) i B lawB
    obtain ⟨a',b',doneA,doneB,keys⟩ :=
      the_same_successful_g05_receipt_cannot_change_any_original_visit_list_between_permissions491 readA readB i
    have sameA := Option.some.inj (atA.symm.trans doneA)
    have sameB := Option.some.inj (atB.symm.trans doneB)
    subst a'
    subst b'
    have physical := (roster_cell_reads_exactly_its_two_original_slots485 _ _ _).mpr original
    have ordinalA : a.authoredOrdinal = ord := congrArg Prod.fst (Option.some.inj
      (((roster_cell_reads_exactly_its_two_original_slots485 _ _ _).mpr sourceA).symm.trans physical))
    have ordinalB : b.authoredOrdinal = ord := congrArg Prod.fst (Option.some.inj
      (((roster_cell_reads_exactly_its_two_original_slots485 _ _ _).mpr sourceB).symm.trans physical))
    rw [ordinalA] at visitsA
    rw [ordinalB] at visitsB
    have agrees : key ∈ a.keys ↔ key ∈ b.keys := by rw [keys]
    exact (visitsA key).symm.trans (agrees.trans (visitsB key))

theorem one_changed_actual_g05_visit_invalidates_a_previously_valid_fixed_receipt_even_before_local_replay491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permitA permitB : Nat → CandidateVisitKey485 n → Bool} {receipt : G05SignedReceipt489 n}
    {rowsA : List (ComputedOriginalCandidate486 n)} {bitsA : List (Nat × Bool)}
    (readA : recheckG05FixedTape491 p gd pos rel coords permitA receipt = some (rowsA,bitsA))
    (A B : Nat → CandidateVisitKey485 n → Prop)
    (lawA : ∀ ord key, permitA ord key = true ↔ A ord key)
    (lawB : ∀ ord key, permitB ord key = true ↔ B ord key)
    (i : Fin (visible485 p).length) (ord : Nat) (d : GeneralDeclarations.Declaration)
    (original : OriginalRosterCell485 p i.val (ord,d)) (key : CandidateVisitKey485 n)
    (changed : ¬ ((∃ root arg, (root,arg) ∈ coords.zipIdx ∧
      ∃ head : OriginalArgumentStart486 p gd pos i.val arg root,
        IndependentScopedVisit487 rel arg head.site (A ord) key) ↔
      (∃ root arg, (root,arg) ∈ coords.zipIdx ∧
      ∃ head : OriginalArgumentStart486 p gd pos i.val arg root,
        IndependentScopedVisit487 rel arg head.site (B ord) key))) :
    recheckG05FixedTape491 p gd pos rel coords permitB receipt = none ∧
      ∀ test tokens claim, checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permitB test
        (.inr claim) (.inr (addG05LocalTokens491 receipt tokens)) = false := by
  have invalid : recheckG05FixedTape491 p gd pos rel coords permitB receipt = none := by
    cases readB : recheckG05FixedTape491 p gd pos rel coords permitB receipt with
    | none => rfl
    | some data =>
      obtain ⟨rowsB,bitsB⟩ := data
      exact False.elim (changed
        (a_reusable_g05_receipt_certifies_the_same_independent_visit_set_at_every_original_candidate491
          readA readB A B lawA lawB i ord d original key))
  exact ⟨invalid,failed_g05_fixed_receipt_cannot_be_repaired_by_any_local_checker_or_tokens491 invalid⟩

private theorem exact_g05_footprint_replay_depends_only_on_permissions_of_its_checked_plan491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {i : Nat}
    {a b : CandidateVisitKey485 n → Bool}
    (keys : List (CandidateVisitKey485 n)) (paths : List (CandidatePathWire485 n))
    (agreement : ∀ key ∈ keys, a key = b key) :
    readCandidateFootprint485 p gd pos rel i a keys paths =
      readCandidateFootprint485 p gd pos rel i b keys paths := by
  induction keys generalizing paths with
  | nil => cases paths <;> rfl
  | cons head tail ih =>
    cases paths with
    | nil => rfl
    | cons packet rest =>
      simp only [readCandidateFootprint485,agreement head (List.mem_cons_self ..)]
      rw [ih rest (fun key has => agreement key (List.mem_cons_of_mem _ has))]

private theorem original_planned_g05_read_uses_permissions_only_on_actual_plan_lists491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)}
    (plans : List (List (CandidateVisitKey485 n))) {a b : Nat → CandidateVisitKey485 n → Bool}
    (agreement : ∀ j keys, plans[j]? = some keys → ∀ key ∈ keys, a j key = b j key) :
    readPlannedLocal485 p gd pos rel plans a = readPlannedLocal485 p gd pos rel plans b := by
  funext ord d packet
  unfold readPlannedLocal485
  cases rosterCell485 p packet.visibleOrdinal with
  | none => rfl
  | some pair =>
    obtain ⟨origin,body⟩ := pair
    simp only [bind,Option.bind]
    split
    · cases known : plans[packet.visibleOrdinal]? with
      | none => rfl
      | some keys =>
        have same := exact_g05_footprint_replay_depends_only_on_permissions_of_its_checked_plan491
          (p := p) (gd := gd) (pos := pos) (rel := rel) (i := packet.visibleOrdinal)
          keys packet.paths (agreement packet.visibleOrdinal keys known)
        simp [same]
    · rfl

/-- If recompilation returns the same ordered plan keys and the permit
callbacks agree on those keys at their original slots, the same raw
receipt can be replayed even if other permission data changes. -/
theorem fixed_g05_signed_bits_survive_an_off_plan_permission_change_with_the_same_ordered_plan491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permitA permitB : Nat → CandidateVisitKey485 n → Bool} {receipt : G05SignedReceipt489 n}
    {rowsA rowsB : List (ComputedOriginalCandidate486 n)} {bits : List (Nat × Bool)}
    (readA : recheckG05FixedTape491 p gd pos rel coords permitA receipt = some (rowsA,bits))
    (buildB : compileG05AtCheckedDemand491 p gd pos rel coords permitB = some rowsB)
    (samePlans : rowsA.map ComputedOriginalCandidate486.keys = rowsB.map ComputedOriginalCandidate486.keys)
    (agreement : ∀ j keys, (rowsA.map ComputedOriginalCandidate486.keys)[j]? = some keys →
      ∀ key ∈ keys, permitAtOriginalVisibleSlot486 p permitA j key =
        permitAtOriginalVisibleSlot486 p permitB j key) :
    recheckG05FixedTape491 p gd pos rel coords permitB receipt = some (rowsB,bits) := by
  obtain ⟨roots,verified,_,wire⟩ := fixed_g05_tape_read_is_exactly_root_check_compilation_and_original_tape_replay491.mp readA
  have same := original_planned_g05_read_uses_permissions_only_on_actual_plan_lists491
    (p := p) (gd := gd) (pos := pos) (rel := rel) _ agreement
  rw [same,samePlans] at wire
  exact fixed_g05_tape_read_is_exactly_root_check_compilation_and_original_tape_replay491.mpr
    ⟨roots,verified,buildB,wire⟩

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
