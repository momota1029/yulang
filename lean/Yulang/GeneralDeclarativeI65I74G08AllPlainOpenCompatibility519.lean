import Yulang.GeneralDeclarativeI65I74G08WholePlainNoProperHop519

set_option maxHeartbeats 33000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open CandidateTape485
open RetainedFull445 (FullProblem)
open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Declaration)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)

def EntirelyWrittenWholePlain519 (d : Declaration) : Prop :=
  ∀ (j : Nat) (pat : Pattern), d.head[j]? = some pat →
    ∃ tag tree, pat = authoredPlainTagTree517 tag tree

theorem a_whole_plain_candidate_supplies_the_actual_syntax_at_every_declared_argument519
    {p rows ord d} (a : PlainCandidateAtOriginalSlot518 p rows ord d) :
    EntirelyWrittenWholePlain519 d := by
  intro j pat written
  have shape := List.getElem?_eq_some_iff.mp written
  have i : j < a.packets.length := by
    rw [a.completeHead.patternCount,a.exactDecl]
    exact shape.1
  obtain ⟨tag,tree,that⟩ := every_argument_of_a_plain_tape_has_its_literal_written_shape518 a.completeHead.supplied j i
  simp only [Nat.zero_add,a.exactDecl] at that
  exact ⟨tag,tree,Option.some.inj (written.symm.trans that)⟩

private theorem an_all_plain_tape_contains_the_real_whole_head_at_each_source_slot519
    {p rows start ds} {t : ActualG08Roster518 p rows start ds} (all : AllCellsAreActualPlain518 t)
    (j : Nat) (bound : j < ds.length) :
    ∃ ord d, OriginalRosterCell485 p (start+j) (ord,d) ∧ EntirelyWrittenWholePlain519 d := by
  induction all generalizing j with
  | nil => simp at bound
  | @cons i ord d ds scope a tail _ rest ih =>
    cases j with
    | zero => exact ⟨ord,d,scope,a_whole_plain_candidate_supplies_the_actual_syntax_at_every_declared_argument519 a⟩
    | succ j =>
      rw [show i+j.succ = i+1+j by omega]
      exact ih j (by simpa using bound)

theorem the_same_actual_all_plain_roster_has_no_required_open_signed_return_in_any_cell519
    {p rows} (t : ActualG08Roster518 p rows 0 (visible485 p)) (all : AllCellsAreActualPlain518 t)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n)) (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (i : Fin (visible485 p).length) :
    ¬ IndependentOpenReturn519 p gd pos rel coords Allowed i.val := by
  obtain ⟨ord,d,scope,real⟩ := an_all_plain_tape_contains_the_real_whole_head_at_each_source_slot519 all i.val i.isLt
  exact a_whole_plain_candidate_has_no_proper_signed_return_at_any_of_its_original_arguments519
    gd pos rel coords Allowed i.val ord d (by simpa only [Nat.zero_add] using scope) real

private theorem raw_slots_of_the_typed_roster_have_the_original_visible_length519
    {p rows start ds} (t : ActualG08Roster518 p rows start ds) :
    t.rawOrdinals.length = ds.length := by
  induction t with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

private theorem typed_raw_roster_at_each_index_reads_the_exact_original_physical_row519
    {p rows start ds} (t : ActualG08Roster518 p rows start ds)
    (j : Nat) (bound : j < ds.length) :
    t.rawOrdinals[j]? = (rosterCell485 p (start+j)).map Prod.fst := by
  induction t generalizing j with
  | nil => simp at bound
  | @cons i ord d ds scope current tail ih =>
    cases j with
    | zero =>
      have atSource := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr scope
      simp [ActualG08Roster518.rawOrdinals,atSource]
    | succ j =>
      have next := ih j (by simpa using bound)
      simpa only [ActualG08Roster518.rawOrdinals,List.getElem?_cons_succ,
        show i+j.succ = i+1+j by omega] using next

theorem the_open_signed_gate_names_exactly_the_same_raw_rows_in_an_all_plain_tape519
    {p rows} (t : ActualG08Roster518 p rows 0 (visible485 p)) (all : AllCellsAreActualPlain518 t)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (allow : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (law : ∀ o k, allow o k = true ↔ Allowed o k)
    {bits} (seen : readOpenSignedRoster519 p gd pos rel coords allow receipt = some bits) :
    gateOpenRoster519 p gd pos rel coords allow receipt = some (.allSafe t.rawOrdinals) := by
  have signs := the_open_signed_roster_is_exact_for_every_independent_original_return519
    p gd pos rel coords allow receipt Allowed law seen
  have rows : t.rawOrdinals = bits.map Prod.fst := by
    apply List.ext_getElem?
    intro j
    by_cases inside : j < (visible485 p).length
    · let i : Fin (visible485 p).length := ⟨j,inside⟩
      obtain ⟨ord,d,b,seat,flag,_⟩ := signs.2 i
      have literal := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr seat
      rw [typed_raw_roster_at_each_index_reads_the_exact_original_physical_row519 t j inside]
      change rosterCell485 p j = some (ord,d) at literal
      change bits[j]? = some (ord,b) at flag
      simp [literal,List.getElem?_map,flag]
    · have a : t.rawOrdinals.length = (visible485 p).length :=
        raw_slots_of_the_typed_roster_have_the_original_visible_length519 t
      have b : (bits.map Prod.fst).length = (visible485 p).length := by simpa only [List.length_map] using signs.1
      rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  have no : ∀ ord, (ord,true) ∉ bits := by
    intro ord bad
    obtain ⟨j,atIndex,hit⟩ := List.mem_iff_getElem.mp bad
    let i : Fin (visible485 p).length := ⟨j,signs.1 ▸ atIndex⟩
    obtain ⟨o,d,b,_,sign,sem⟩ := signs.2 i
    have sb : bits[j]? = some (ord,true) := by
      rw [List.getElem?_eq_getElem atIndex]
      exact congrArg some hit
    have hb : b = true := congrArg Prod.snd (Option.some.inj (sign.symm.trans sb))
    exact the_same_actual_all_plain_roster_has_no_required_open_signed_return_in_any_cell519
      t all gd pos rel coords Allowed i (sem.mp hb)
  have result := (safe_before_election_means_every_exact_slot_has_negative_result485 bits t.rawOrdinals).mpr ⟨rows,no⟩
  simp [gateOpenRoster519,seen,result]

theorem when_both_are_applicable_the_complete_all_plain_and_open_signed_routes_choose_the_same_cell519
    {p rows} (t : ActualG08Roster518 p rows 0 (visible485 p)) (all : AllCellsAreActualPlain518 t)
    {n : Nat} (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (allow : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (law : ∀ o k, allow o k = true ↔ Allowed o k)
    {bits} (seen : readOpenSignedRoster519 p gd pos rel coords allow receipt = some bits) :
    selectWithOpenSignedRoster519 t gd pos rel coords allow receipt =
      trySelectFromActualGate518 t (readOnlyPlainStructuralGate518 t) := by
  have same := the_open_signed_gate_names_exactly_the_same_raw_rows_in_an_all_plain_tape519
    t all gd pos rel coords allow receipt Allowed law seen
  unfold selectWithOpenSignedRoster519
  rw [same]
  cases raw : OpenTail414.checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand with
  | true => simp [trySelectFromActualGate518,raw]
  | false =>
    have safe : ¬ GeneralDeclarativePriority321.RootRecurs p.old.state.core.current.ordinary p.old.root.demand := by
      intro cyc
      exact Bool.noConfusion (raw.symm.trans ((OpenTail414.check_raw_demand_cycle_exact496 ..).mpr cyc))
    rw [(only_plain_structural_gate_carries_unchanged_raw_safety_and_every_actual_plain_visit518 t).mpr ⟨safe,all⟩]

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
