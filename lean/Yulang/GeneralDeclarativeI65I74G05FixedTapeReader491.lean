import Yulang.GeneralDeclarativeI65I74G05SignedReceipt489
import Yulang.GeneralDeclarativeI65I74G05CoordinateDispatch488

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open LiteralVisits473 (Checkpoint)
open TypedRootSafety482 (requestRootCheck)

/-- Forget only local receipts; the existing checkpoints and authored tape are unchanged. -/
def eraseG05LocalTokens491 {n : Nat} (wire : G05FiniteWitness487 n) : G05SignedReceipt489 n :=
  ⟨wire.roots,wire.tape⟩

def addG05LocalTokens491 {n : Nat} (receipt : G05SignedReceipt489 n)
    (tokens : List (Option (List Nat))) : G05FiniteWitness487 n :=
  ⟨receipt.roots,receipt.authoredTape,tokens⟩

@[simp] theorem erasing_g05_attached_tokens_keeps_exactly_the_fixed_receipt491
    {n : Nat} (receipt : G05SignedReceipt489 n) (tokens : List (Option (List Nat))) :
    eraseG05LocalTokens491 (addG05LocalTokens491 receipt tokens) = receipt := by
  cases receipt
  rfl

@[simp] theorem attaching_the_original_g05_tokens_reconstructs_the_original_wire491
    {n : Nat} (wire : G05FiniteWitness487 n) :
    addG05LocalTokens491 (eraseG05LocalTokens491 wire) wire.localTokens = wire := by
  cases wire
  rfl

abbrev G05CheckedTape491 (n : Nat) := List (ComputedOriginalCandidate486 n) × List (Nat × Bool)

private def fixedTapePrelude491 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (rootOK : Bool) (compile : Option (List (ComputedOriginalCandidate486 n)))
    (raw : List (Nat × PlannedCandidateWire485 n)) : Option (G05CheckedTape491 n) :=
  if rootOK then do
    let computed ← compile
    let bits ← readTape485 p (readPlannedLocal485 p gd pos rel
      (computed.map ComputedOriginalCandidate486.keys) (permitAtOriginalVisibleSlot486 p permit)) raw
    pure (computed,bits)
  else none

def compileG05AtCheckedDemand491 {n : Nat} (p : FullProblem)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool) :
    Option (List (ComputedOriginalCandidate486 n)) :=
  match coords with
  | [] => compileNoArgumentRoster488 p
  | first::tail => compileScopedRoster487 p gd pos rel (computedOriginalPalette486 p.old.state.core pos rel)
    (first::tail) permit

private def fixedG05RootGate491 {n : Nat} (p : FullProblem)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (roots : List (Checkpoint n)) : Bool :=
  match coords with
  | [] => roots.isEmpty && requestRootCheck p pos rel roots
  | first::tail => decide (roots.map Checkpoint.which = first::tail) && requestRootCheck p pos rel roots

/-- Replay the existing structural half of the full verifier, with its separate zero-root branch. -/
def recheckG05FixedTape491 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) :
    Option (G05CheckedTape491 n) :=
  fixedTapePrelude491 p gd pos rel permit (fixedG05RootGate491 p pos rel coords receipt.roots)
    (compileG05AtCheckedDemand491 p gd pos rel coords permit) receipt.authoredTape

private theorem fixed_g05_root_gate_iff_exact_coordinates_and_old_root_check491
    {n : Nat} (p : FullProblem) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (roots : List (Checkpoint n)) :
    fixedG05RootGate491 p pos rel coords roots = true ↔
    roots.map Checkpoint.which = coords ∧ requestRootCheck p pos rel roots = true := by
  cases coords with
  | nil => cases roots <;> simp [fixedG05RootGate491]
  | cons c tail => simp [fixedG05RootGate491]

theorem fixed_g05_tape_read_is_exactly_root_check_compilation_and_original_tape_replay491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool}
    {receipt : G05SignedReceipt489 n} {computed : List (ComputedOriginalCandidate486 n)}
    {bits : List (Nat × Bool)} :
    recheckG05FixedTape491 p gd pos rel coords permit receipt = some (computed,bits) ↔
      receipt.roots.map Checkpoint.which = coords ∧ requestRootCheck p pos rel receipt.roots = true ∧
      compileG05AtCheckedDemand491 p gd pos rel coords permit = some computed ∧
      readTape485 p (readPlannedLocal485 p gd pos rel (computed.map ComputedOriginalCandidate486.keys)
        (permitAtOriginalVisibleSlot486 p permit)) receipt.authoredTape = some bits := by
  have gate := fixed_g05_root_gate_iff_exact_coordinates_and_old_root_check491 p pos rel coords receipt.roots
  constructor
  · intro ran
    unfold recheckG05FixedTape491 fixedTapePrelude491 at ran
    split at ran
    · rename_i roots
      obtain ⟨coordsOK,rawOK⟩ := gate.mp roots
      cases compilation : compileG05AtCheckedDemand491 p gd pos rel coords permit with
      | none => simp [compilation] at ran
      | some rows =>
        cases replay : readTape485 p (readPlannedLocal485 p gd pos rel (rows.map ComputedOriginalCandidate486.keys)
            (permitAtOriginalVisibleSlot486 p permit)) receipt.authoredTape with
        | none => simp [compilation,replay,Option.bind] at ran
        | some facts =>
          have pair : (rows,facts) = (computed,bits) := Option.some.inj
            (by simpa [compilation,replay,Option.bind] using ran)
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
          exact ⟨coordsOK,rawOK,rfl,replay⟩
    · cases ran
  · rintro ⟨roots,checked,compiled,replayed⟩
    have gateOK := gate.mpr ⟨roots,checked⟩
    simp [recheckG05FixedTape491,fixedTapePrelude491,gateOK,compiled,replayed,Option.bind]

def completeG05FixedTape491 {n : Nat} (p : FullProblem) (test : G05LocalChecker487)
    (stage : Option (G05CheckedTape491 n)) (tokens : List (Option (List Nat))) :
    Option (G05Report487 n) := do
  let (computed,bits) ← stage
  let rows ← readG05OrderedRows487 p test 0 computed bits tokens
  pure ⟨rows,G05PriorityOfRows487 rows⟩

private theorem literal_g05_reader_splits_at_a_checked_fixed_tape491
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (test : G05LocalChecker487) (rootOK : Bool) (compile : Option (List (ComputedOriginalCandidate486 n)))
    (raw : List (Nat × PlannedCandidateWire485 n)) (tokens : List (Option (List Nat))) :
    (if rootOK then do
        let computed ← compile
        let bits ← readTape485 p (readPlannedLocal485 p gd pos rel
          (computed.map ComputedOriginalCandidate486.keys) (permitAtOriginalVisibleSlot486 p permit)) raw
        let rows ← readG05OrderedRows487 p test 0 computed bits tokens
        pure (⟨rows,G05PriorityOfRows487 rows⟩ : G05Report487 n)
      else none) =
      completeG05FixedTape491 p test (fixedTapePrelude491 p gd pos rel permit rootOK compile raw) tokens := by
  cases rootOK with
  | false => rfl
  | true =>
    cases compile with
    | none => rfl
    | some computed =>
      cases h : readTape485 p (readPlannedLocal485 p gd pos rel
          (computed.map ComputedOriginalCandidate486.keys) (permitAtOriginalVisibleSlot486 p permit)) raw <;>
        simp [fixedTapePrelude491,completeG05FixedTape491,Option.bind,h]

theorem g05_full_report_reader_factors_over_read_only_fixed_receipt_for_both_actual_arities491
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (receipt : G05SignedReceipt489 n) (tokens : List (Option (List Nat))) :
    (match coords with
      | [] => readNoArgumentG05Report488 p gd pos rel permit test (addG05LocalTokens491 receipt tokens)
      | first::tail => readG05ScopedReport487 p gd pos rel (first::tail) permit test
          (addG05LocalTokens491 receipt tokens)) =
    completeG05FixedTape491 p test (recheckG05FixedTape491 p gd pos rel coords permit receipt) tokens := by
  cases coords with
  | nil => exact literal_g05_reader_splits_at_a_checked_fixed_tape491 p gd pos rel permit test _ _ _ _
  | cons first tail => exact literal_g05_reader_splits_at_a_checked_fixed_tape491 p gd pos rel permit test _ _ _ _

def testG05ReplayedReport491 {n : Nat} (known : Option (G05Report487 n)) (claim : G05Report487 n) : Bool :=
  match known with
  | none => false
  | some canonical =>
    g05ReportRowsEquivalent488 canonical.rows claim.rows && decide (claim.priority = G05PriorityOfRows487 claim.rows)

theorem existing_g05_tag_equals_two_layer_fixed_tape_replay_on_every_wire_and_report491
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (receipt : G05SignedReceipt489 n) (tokens : List (Option (List Nat))) (claim : G05Report487 n) :
    checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permit test (.inr claim)
      (.inr (addG05LocalTokens491 receipt tokens)) =
    testG05ReplayedReport491
      (completeG05FixedTape491 p test (recheckG05FixedTape491 p gd pos rel coords permit receipt) tokens) claim := by
  rw [←g05_full_report_reader_factors_over_read_only_fixed_receipt_for_both_actual_arities491]
  cases coords <;> rfl

theorem failed_g05_fixed_receipt_cannot_be_repaired_by_any_local_checker_or_tokens491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {receipt : G05SignedReceipt489 n}
    (failed : recheckG05FixedTape491 p gd pos rel coords permit receipt = none) :
    ∀ (test : G05LocalChecker487) tokens claim,
      checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permit test (.inr claim)
        (.inr (addG05LocalTokens491 receipt tokens)) = false := by
  intro test tokens claim
  rw [existing_g05_tag_equals_two_layer_fixed_tape_replay_on_every_wire_and_report491,failed]
  rfl

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
