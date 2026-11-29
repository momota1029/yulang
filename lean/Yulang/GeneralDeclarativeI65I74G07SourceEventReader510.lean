import Yulang.GeneralDeclarativeI65I74G07SourcePositiveTape510
import Yulang.GeneralDeclarativeI65I74G07ReplayOriginalFrames509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open RetainedFull445 (FullProblem)
open GeneralDeclarativeEmissionForest322 (Placement)

def atOriginalRequest510 (p : FullProblem) (q : I72.Request) : FullProblem := ⟨p.state,q⟩

/-- Static source checks and independently supplied placement, and typed
support only if some candidate cannot be certified by the positive probe. -/
structure OriginalFrameInputs510 (p : FullProblem) (q : I72.Request) where
  placement : Placement
  valid : CheckedVisible510 p.old.state.core q
  remaining : NonPositiveOriginalReader510 (atOriginalRequest510 p q)

def buildFrameFromOriginalSource510 {p : FullProblem} {q : I72.Request}
    (source : OriginalFrameInputs510 p q) : Option (OriginalSelectedFrame509 p q) := do
  let tape ← scanSourceTape510 (atOriginalRequest510 p q) source.valid source.remaining
  buildOrderedFrameFromTape510 tape source.placement source.valid

abbrev PhysicalFrameInput510 (p : FullProblem) := Σ q, OriginalFrameInputs510 p q

def loadFrameInputAtPhysicalSlot510 {p : FullProblem} (rows : List (PhysicalFrameInput510 p))
    (q : I72.Request) (slot : Nat) : Option (OriginalFrameInputs510 p q) :=
  letI := requestEq509
  match rows[slot]? with
  | none => none
  | some ⟨old,source⟩ => if same : old = q then some (same ▸ source) else none

theorem a_physical_source_slot_checks_the_entire_actual_request510 {p : FullProblem}
    (rows : List (PhysicalFrameInput510 p)) (q : I72.Request) (slot : Nat)
    (source : OriginalFrameInputs510 p q) :
    loadFrameInputAtPhysicalSlot510 rows q slot = some source ↔ rows[slot]? = some ⟨q,source⟩ := by
  letI := requestEq509
  cases h : rows[slot]? with
  | none => simp [loadFrameInputAtPhysicalSlot510,h]
  | some row =>
    obtain ⟨old,source'⟩ := row
    by_cases same : old = q
    · subst old
      simp [loadFrameInputAtPhysicalSlot510,h]
    · constructor
      · intro impossible
        simp [loadFrameInputAtPhysicalSlot510,h,same] at impossible
      · intro claim
        exact False.elim (same (congrArg Sigma.fst (Option.some.inj claim)))

def readEventsFromSourceInputs510 {p : FullProblem}
    (rows : List (PhysicalFrameInput510 p)) : ReadActualEvents509 p := fun q slot => do
  let source ← loadFrameInputAtPhysicalSlot510 rows q slot
  let f ← buildFrameFromOriginalSource510 source
  realizeCheckedSelectedFrame509 f

theorem a_source_derived_event_has_only_an_original_slot_tape_capture_and_body510 {p : FullProblem}
    (rows : List (PhysicalFrameInput510 p)) (q : I72.Request) (slot : Nat) (event : ActualEventCell509 p q) :
    readEventsFromSourceInputs510 rows q slot = some event ↔
      ∃ source : OriginalFrameInputs510 p q, rows[slot]? = some ⟨q,source⟩ ∧
      ∃ f : OriginalSelectedFrame509 p q, buildFrameFromOriginalSource510 source = some f ∧
        realizeCheckedSelectedFrame509 f = some event := by
  change (Option.bind _ (fun source => Option.bind _ (fun f => realizeCheckedSelectedFrame509 f))) = _ ↔ _
  simp only [Option.bind_eq_some_iff,a_physical_source_slot_checks_the_entire_actual_request510]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
