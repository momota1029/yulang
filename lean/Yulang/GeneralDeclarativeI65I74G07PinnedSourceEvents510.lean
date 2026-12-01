import Yulang.GeneralDeclarativeI65I74G07PinnedHeadCapture510

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open GeneralDeclarations (Declaration)
open CandidateTape485 (rosterCell485 roster_cell_reads_exactly_its_two_original_slots485)

def originalAssessmentAtPinnedCapture510 (p : FullProblem)
    (checked : CheckedVisible510 p.old.state.core p.old.root) (tables : List (Option BindingRow510))
    (remaining : NonPositiveOriginalReader510 p) : AssessmentReader510 p.old.state.core p.old.root :=
  fun i d => do
    let (ord,_row) ← rosterCell485 p i
    if roster : rosterCell485 p i = some (ord,d) then
      let wanted : Option (PinnedOriginalInputs510 p.old.root i ord d) :=
        (tables[i]?.join).bind (readOriginalBindingRow510 p.old.root i ord d)
      let candidate : Option (AuthoredCandidate p.old.state.core p.old.root d) :=
        wanted.bind fun b => (checkCandidateAtPinnedCapture510 p checked b).map Subtype.val
      match candidate with
      | some c => pure (.matched c)
      | none =>
        (remaining i ord d ((roster_cell_reads_exactly_its_two_original_slots485 ..).mp roster)).map
          fun alternative => match alternative with
          | .inl miss => .incompatible miss
          | .inr wait => .waiting wait
    else none

theorem pinned_route_has_no_existential_head_fallback510 (p : FullProblem)
    (checked : CheckedVisible510 p.old.state.core p.old.root) (tables : List (Option BindingRow510))
    (remaining : NonPositiveOriginalReader510 p) (i ord : Nat) (d : Declaration)
    (atSource : CandidateTape485.OriginalRosterCell485 p i (ord,d))
    (missing : tables[i]?.join = none)
    (noIndependent : remaining i ord d atSource = none) :
    originalAssessmentAtPinnedCapture510 p checked tables remaining i d = none := by
  have atSlot := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr atSource
  simp [originalAssessmentAtPinnedCapture510,atSlot,missing,noIndependent]

structure PinnedFrameInputs510 (p : FullProblem) (q : I72.Request) where
  original : OriginalFrameInputs510 p q
  bindings : List (Option BindingRow510)

def buildFrameFromPinnedSource510 {p : FullProblem} {q : I72.Request}
    (source : PinnedFrameInputs510 p q) : Option (OriginalSelectedFrame509 p q) := do
  let t ← checkVisibleAssessments510
    (originalAssessmentAtPinnedCapture510 (atOriginalRequest510 p q) source.original.valid
      source.bindings source.original.remaining)
  buildOrderedFrameFromTape510 t source.original.placement source.original.valid

abbrev PhysicalPinnedSource510 (p : FullProblem) := Σ q, PinnedFrameInputs510 p q

def loadPinnedPhysicalSource510 {p : FullProblem} (rows : List (PhysicalPinnedSource510 p))
    (q : I72.Request) (slot : Nat) : Option (PinnedFrameInputs510 p q) :=
  letI := requestEq509
  match rows[slot]? with
  | none => none
  | some ⟨old,cell⟩ => if same : old = q then some (same ▸ cell) else none

theorem a_pinned_input_is_only_at_its_exact_original_physical_request510 {p : FullProblem}
    (rows : List (PhysicalPinnedSource510 p)) (q : I72.Request) (slot : Nat)
    (cell : PinnedFrameInputs510 p q) :
    loadPinnedPhysicalSource510 rows q slot = some cell ↔ rows[slot]? = some ⟨q,cell⟩ := by
  letI := requestEq509
  cases h : rows[slot]? with
  | none => simp [loadPinnedPhysicalSource510,h]
  | some r =>
    obtain ⟨old,cell'⟩ := r
    by_cases same : old = q
    · subst old; simp [loadPinnedPhysicalSource510,h]
    · constructor
      · intro impossible
        simp [loadPinnedPhysicalSource510,h,same] at impossible
      · intro claim
        exact False.elim (same (congrArg Sigma.fst (Option.some.inj claim)))

def readEventsFromPinnedInputs510 {p : FullProblem}
    (rows : List (PhysicalPinnedSource510 p)) : ReadActualEvents509 p := fun q i =>
  (loadPinnedPhysicalSource510 rows q i).bind fun source =>
    (buildFrameFromPinnedSource510 source).bind fun f => realizeCheckedSelectedFrame509 f

theorem pinned_event_success_provides_exact_slot_frame_reconstruction_and_outputs510 {p : FullProblem}
    (rows : List (PhysicalPinnedSource510 p)) (q : I72.Request) (slot : Nat) (event : ActualEventCell509 p q) :
    readEventsFromPinnedInputs510 rows q slot = some event ↔
      ∃ source : PinnedFrameInputs510 p q, rows[slot]? = some ⟨q,source⟩ ∧
      ∃ f : OriginalSelectedFrame509 p q, buildFrameFromPinnedSource510 source = some f ∧
        realizeCheckedSelectedFrame509 f = some event := by
  simp only [readEventsFromPinnedInputs510,Option.bind_eq_some_iff,
    a_pinned_input_is_only_at_its_exact_original_physical_request510]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
