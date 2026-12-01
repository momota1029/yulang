import Yulang.GeneralDeclarativeI65I74G07ReadOriginalOutputs509
import Yulang.GeneralDeclarativeI65I74G07ProposalTests509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)

abbrev PhysicalOriginalFrame509 (p : FullProblem) := Σ q : I72.Request, OriginalSelectedFrame509 p q

def readPhysicalSelectedFrame509 {p : FullProblem} (rows : List (PhysicalOriginalFrame509 p))
    (q : I72.Request) (slot : Nat) : Option (OriginalSelectedFrame509 p q) :=
  letI := requestEq509
  match rows[slot]? with
  | none => none
  | some ⟨old,f⟩ => if exact : old = q then some (exact ▸ f) else none

theorem a_physical_frame_slot_is_read_only_at_its_exact_original_request509 {p : FullProblem}
    (rows : List (PhysicalOriginalFrame509 p)) (q : I72.Request) (slot : Nat)
    (f : OriginalSelectedFrame509 p q) :
    readPhysicalSelectedFrame509 rows q slot = some f ↔ rows[slot]? = some ⟨q,f⟩ := by
  letI := requestEq509
  cases h : rows[slot]? with
  | none => simp [readPhysicalSelectedFrame509,h]
  | some source =>
    rcases source with ⟨old,g⟩
    by_cases eq : old = q
    · subst old
      simp [readPhysicalSelectedFrame509,h]
    · constructor
      · intro impossible
        simp [readPhysicalSelectedFrame509,h,eq] at impossible
      · intro same
        exact False.elim (eq (congrArg Sigma.fst (Option.some.inj same)))

def readEventFromActualFrameTable509 {p : FullProblem} (rows : List (PhysicalOriginalFrame509 p)) :
    ReadActualEvents509 p := fun q slot =>
  (readPhysicalSelectedFrame509 rows q slot).bind realizeCheckedSelectedFrame509

theorem actual_frame_table_never_accepts_an_unplaced_event509 {p : FullProblem}
    (rows : List (PhysicalOriginalFrame509 p)) (q : I72.Request) (slot : Nat)
    (e : ActualEventCell509 p q) :
    readEventFromActualFrameTable509 rows q slot = some e ↔
      ∃ f : OriginalSelectedFrame509 p q, rows[slot]? = some ⟨q,f⟩ ∧
        realizeCheckedSelectedFrame509 f = some e := by
  unfold readEventFromActualFrameTable509
  simp only [Option.bind_eq_some_iff,a_physical_frame_slot_is_read_only_at_its_exact_original_request509]

namespace Counterexample509

def preparedParentFrame509 : OriginalSelectedFrame509 problem509 root509 :=
  ⟨parentFrame509,parentTape509,selectedParent509.picked,selectedParent509.origin,
    rfl,parentChecked509,fun _ _ => rfl⟩

def preparedLeafFrame509 : OriginalSelectedFrame509 problem509 child509 :=
  ⟨leafFrame509,leafTape509,selectedLeaf509.picked,selectedLeaf509.origin,
    rfl,leafChecked509,fun _ _ => rfl⟩

def genuineFrameTable509 : List (PhysicalOriginalFrame509 problem509) :=
  [⟨root509,preparedParentFrame509⟩,⟨child509,preparedLeafFrame509⟩]

theorem the_actual_parent_frame_recomputes_its_literal_b6_output509 :
    realizeCheckedSelectedFrame509 preparedParentFrame509 = some ⟨parentEvent509,selectedParent509⟩ := by
  have read := the_actual_frame_outputs_create_its_exact_original_catalogue_cell509
    preparedParentFrame509 parentEvent509.outputs
  exact read

theorem the_actual_where_frame_recomputes_its_empty_output_list509 :
    realizeCheckedSelectedFrame509 preparedLeafFrame509 = some ⟨leafEvent509,selectedLeaf509⟩ := by
  have read := the_actual_frame_outputs_create_its_exact_original_catalogue_cell509
    preparedLeafFrame509 leafEvent509.outputs
  exact read

set_option maxHeartbeats 8000000 in
theorem old_nat_packet_can_propose_writes_from_exact_frames_without_preloaded_event_outputs509 :
    (proposeFlatWrites509 ledger509 (readEventFromActualFrameTable509 genuineFrameTable509) site509.key
      originalEndpoint509 originalEndpoint509 actualUse509.key selectedResult509 finalWire509).isSome = true := by
  decide +kernel

end Counterexample509
end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
