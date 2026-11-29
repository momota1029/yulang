import Yulang.GeneralDeclarativeI65I74G05FixedTapeReification491

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open LiteralVisits473 (Checkpoint)
open TypedRootSafety482 (requestRootCheck)

def gateG05FixedReceipt491 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) : Option PreElection485 :=
  (recheckG05FixedTape491 p gd pos rel coords permit receipt).map (fun x => gate485 x.2)

private theorem g05_mapM_option_successful_length491 {α β : Type}
    (f : α → Option β) (xs : List α) {ys : List β}
    (ran : xs.mapM (m := Option) f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    have same : [] = ys := Option.some.inj ran
    rw [←same]
    rfl
  | cons x tail ih =>
    cases head : f x with
    | none => simp [List.mapM_cons,head] at ran
    | some y =>
      cases rest : tail.mapM (m := Option) f with
      | none => simp [List.mapM_cons,head,rest] at ran
      | some more =>
        have same : y::more = ys := Option.some.inj (by simpa [List.mapM_cons,head,rest] using ran)
        rw [←same]
        exact congrArg Nat.succ (ih rest)

theorem compiled_fixed_g05_tape_has_exact_original_candidate_count491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {computed : List (ComputedOriginalCandidate486 n)}
    (compiled : compileG05AtCheckedDemand491 p gd pos rel coords permit = some computed) :
    computed.length = (visible485 p).length := by
  cases coords <;>
    first
    | exact (g05_mapM_option_successful_length491 _ _ (by simpa only [compileG05AtCheckedDemand491,
        compileNoArgumentRoster488] using compiled)).trans List.length_range
    | exact (g05_mapM_option_successful_length491 _ _ (by simpa only [compileG05AtCheckedDemand491,
        compileScopedRoster487] using compiled)).trans List.length_range

theorem fixed_g05_gate_agrees_with_existing_nonempty_signed_receipt_on_every_input491
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (first : Fin n) (tail : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) :
    gateG05FixedReceipt491 p gd pos rel (first::tail) permit receipt =
      readG05SignedReceipt489 p gd pos rel (first::tail) permit receipt := by
  cases checked : recheckG05FixedTape491 p gd pos rel (first::tail) permit receipt with
  | none =>
    cases signed : readG05SignedReceipt489 p gd pos rel (first::tail) permit receipt with
    | none => simp [gateG05FixedReceipt491,checked]
    | some out =>
      obtain ⟨roots,yes,compiled,build,run⟩ :=
        signed_g05_receipt_success_rechecks_the_original_roots_and_whole_candidate_plan489 signed
      unfold readPlannedPreElection485 at run
      split at run
      · unfold beforeElection485 at run
        cases tape : readTape485 p (readPlannedLocal485 p gd pos rel
            (compiled.map ComputedOriginalCandidate486.keys)
            (permitAtOriginalVisibleSlot486 p permit)) receipt.authoredTape with
        | none => simp [tape] at run
        | some bits =>
          have impossible := (fixed_g05_tape_read_is_exactly_root_check_compilation_and_original_tape_replay491
            (p := p) (gd := gd) (pos := pos) (rel := rel) (receipt := receipt)
            (coords := first::tail) (permit := permit)).mpr ⟨roots,yes,build,tape⟩
          rw [checked] at impossible
          cases impossible
      · cases run
  | some pair =>
    obtain ⟨compiled,bits⟩ := pair
    obtain ⟨roots,yes,build,run⟩ :=
      fixed_g05_tape_read_is_exactly_root_check_compilation_and_original_tape_replay491.mp checked
    have count := compiled_fixed_g05_tape_has_exact_original_candidate_count491 build
    have made : compileScopedRoster487 p gd pos rel (computedOriginalPalette486 p.old.state.core pos rel)
        (first::tail) permit = some compiled := build
    simp [gateG05FixedReceipt491,checked,readG05SignedReceipt489,roots,yes,made,
      readPlannedPreElection485,count,beforeElection485,run,Option.bind]

theorem every_exact_g05_scope_has_a_bare_checked_tape_even_without_any_local_classification491
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (scope : G05ExactVisitInputs487 p gd pos rel coords permit Allowed) :
    ∃ (receipt : G05SignedReceipt489 n) (checked : G05CheckedTape491 n),
      recheckG05FixedTape491 p gd pos rel coords permit receipt = some checked := by
  cases coords with
  | nil =>
    obtain ⟨rows,compiled,_,read,_⟩ := zero_demand_arg_roster_generates_exactly_one_empty_wire_per_visible_slot488
      p gd pos rel permit
    let receipt : G05SignedReceipt489 n := ⟨[],rows.map (fun x => (x.authoredOrdinal,x.packet))⟩
    have empty := empty_safe_coordinate_list_has_no_hidden_requested_lower488 scope.2.2.1
    have rooted : requestRootCheck p pos rel receipt.roots = true := by
      simp [requestRootCheck,receipt,empty,TypedRootSafety482.noRootReturnBool]
    exact ⟨receipt,(rows,rows.map (fun x => (x.authoredOrdinal,false))),
      fixed_g05_tape_read_is_exactly_root_check_compilation_and_original_tape_replay491.mpr
        ⟨rfl,rooted,compiled,read⟩⟩
  | cons first rest =>
    obtain ⟨out,auto⟩ := original_nonempty_g05_demand_replays_full_preflight_without_any_local_receipts489
      p gd pos rel (first::rest) permit Allowed scope (List.cons_ne_nil first rest)
    obtain ⟨receipt,_,signed⟩ := every_successful_automatic_g05_preflight_reifies_one_local_token_free_signed_receipt489 auto
    have gate := (fixed_g05_gate_agrees_with_existing_nonempty_signed_receipt_on_every_input491
      p gd pos rel first rest permit receipt).trans signed
    cases ran : recheckG05FixedTape491 p gd pos rel (first::rest) permit receipt with
    | none => simp [gateG05FixedReceipt491,ran] at gate
    | some tape => exact ⟨receipt,tape,ran⟩

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
