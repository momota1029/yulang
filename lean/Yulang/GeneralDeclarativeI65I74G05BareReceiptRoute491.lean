import Yulang.GeneralDeclarativeI65I74G05BareReceipt491

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)

abbrev G05LateClaim491 (n : Nat) := G05Report487 n × List (Option (List Nat))

def finishCheckedG05Tape491 {n : Nat} {α : Type} (p : FullProblem) (test : G05LocalChecker487)
    (checked : G05CheckedTape491 n) (supply : Unit → Option (G05LateClaim491 n))
    (next : List (Nat × G05LocalVerdict487) → α) : G05Continuation488 α :=
  match supply () with
  | none => .notReplayed
  | some (r,tokens) =>
    if testG05ReplayedReport491 (completeG05FixedTape491 p test (some checked) tokens) r then
      match r.priority with
      | .recursive hits => .blockedByK2 hits
      | .eligible marks => .continued (next marks)
    else .notReplayed

/-- An optional path for a caller with a retained structural receipt.
This is not the automatic preflight: a malformed receipt is not replayed. -/
def routeG05FromFixedReceipt491 {n : Nat} {α : Type} (p : FullProblem)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n) (rel : List (Fin n × Fin n))
    (coords : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (receipt : G05SignedReceipt489 n) (supply : Unit → Option (G05LateClaim491 n))
    (next : List (Nat × G05LocalVerdict487) → α) : G05Continuation488 α :=
  match recheckG05FixedTape491 p gd pos rel coords permit receipt with
  | none => .notReplayed
  | some ready =>
    match gate485 ready.2 with
    | .recursive hits => .blockedByK2 hits
    | .allSafe _ => finishCheckedG05Tape491 p test ready supply next

def supplyG05FullWireFromReceipt491 {n : Nat} (receipt : G05SignedReceipt489 n)
    (supply : Unit → Option (G05LateClaim491 n)) :
    Unit → Option (G05Report487 n × G05FiniteWitness487 n) := fun u =>
  (supply u).map (fun (r,tokens) => (r,addG05LocalTokens491 receipt tokens))

theorem failed_fixed_g05_receipts_never_claim_k2_or_a_continuation491
    {n : Nat} {α : Type} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {receipt : G05SignedReceipt489 n}
    (bad : recheckG05FixedTape491 p gd pos rel coords permit receipt = none)
    (test : G05LocalChecker487) (supply : Unit → Option (G05LateClaim491 n))
    (next : List (Nat × G05LocalVerdict487) → α) :
    routeG05FromFixedReceipt491 p gd pos rel coords permit test receipt supply next = .notReplayed := by
  simp [routeG05FromFixedReceipt491,bad]

theorem a_checked_positive_g05_fixed_receipt_needs_no_full_report_or_local_tokens491
    {n : Nat} {α : Type} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {receipt : G05SignedReceipt489 n}
    {checked : G05CheckedTape491 n} {hits : List Nat}
    (ready : recheckG05FixedTape491 p gd pos rel coords permit receipt = some checked)
    (positive : gate485 checked.2 = .recursive hits)
    (test : G05LocalChecker487) (supply : Unit → Option (G05LateClaim491 n))
    (next : List (Nat × G05LocalVerdict487) → α) :
    routeG05FromFixedReceipt491 p gd pos rel coords permit test receipt supply next = .blockedByK2 hits := by
  simp [routeG05FromFixedReceipt491,ready,positive]

private theorem finishing_a_checked_g05_tape_replays_the_exact_old_wire_when_local_data_are_supplied491
    {n : Nat} {α : Type} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (receipt : G05SignedReceipt489 n) (checked : G05CheckedTape491 n)
    (ready : recheckG05FixedTape491 p gd pos rel coords permit receipt = some checked)
    (r : G05Report487 n) (tokens : List (Option (List Nat))) (supply : Unit → Option (G05LateClaim491 n))
    (given : supply () = some (r,tokens)) (next : List (Nat × G05LocalVerdict487) → α) :
    finishCheckedG05Tape491 p test checked supply next =
      routeFromCheckedG05Report488 p gd pos rel coords permit test r (addG05LocalTokens491 receipt tokens) next := by
  unfold finishCheckedG05Tape491 routeFromCheckedG05Report488
  rw [existing_g05_tag_equals_two_layer_fixed_tape_replay_on_every_wire_and_report491,ready,given]
  rfl

private theorem a_checked_g05_tape_for_zero_demand_has_no_positive_gate491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {receipt : G05SignedReceipt489 n}
    {checked : G05CheckedTape491 n} {hits : List Nat}
    (ready : recheckG05FixedTape491 p gd pos rel [] permit receipt = some checked)
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (lawful : ∀ ord key, permit ord key = true ↔ Allowed ord key) :
    gate485 checked.2 ≠ .recursive hits := by
  intro wrong
  obtain ⟨_,_,_,signs⟩ := a_fixed_g05_tape_carries_exact_original_guarded_roots_full_roster_and_signed_recursions491
    ready Allowed lawful
  obtain ⟨eq,nonempty⟩ := signed_gate_recursive_iff_it_returns_the_nonempty_exact_positive_subsequence489.mp wrong
  cases hits with
  | nil => exact nonempty rfl
  | cons first tail =>
    have member : first ∈ positiveOrdinals485 checked.2 := eq ▸ (List.mem_cons_self : first ∈ first::tail)
    obtain ⟨i,_,recurs⟩ := (an_original_ordinal_is_positive_exactly_when_its_visible_slot_really_recurs489 signs first).mp member
    exact empty_original_g05_coordinates_never_have_an_independent_candidate_recursion489 i.val recurs

theorem checked_fixed_g05_route_matches_automatic_preflight_and_full_replay_on_the_same_exact_input491
    {n : Nat} {α : Type} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (receipt : G05SignedReceipt489 n) (checked : G05CheckedTape491 n)
    (ready : recheckG05FixedTape491 p gd pos rel coords permit receipt = some checked)
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (scope : G05ExactVisitInputs487 p gd pos rel coords permit Allowed)
    (supply : Unit → Option (G05LateClaim491 n)) (next : List (Nat × G05LocalVerdict487) → α) :
    routeG05FromFixedReceipt491 p gd pos rel coords permit test receipt supply next =
      routeG05WithDeferredLocal489 p gd pos rel coords permit test
        (supplyG05FullWireFromReceipt491 receipt supply) next := by
  have finish :
      finishCheckedG05Tape491 p test checked supply next =
      match supplyG05FullWireFromReceipt491 receipt supply () with
      | none => .notReplayed
      | some (r,w) => routeFromCheckedG05Report488 p gd pos rel coords permit test r w next := by
    cases provided : supply () with
    | none => simp [finishCheckedG05Tape491,supplyG05FullWireFromReceipt491,provided]
    | some data =>
      obtain ⟨r,tokens⟩ := data
      simpa [supplyG05FullWireFromReceipt491,provided] using
        finishing_a_checked_g05_tape_replays_the_exact_old_wire_when_local_data_are_supplied491
          p gd pos rel coords permit test receipt checked ready r tokens supply provided next
  unfold routeG05FromFixedReceipt491 routeG05WithDeferredLocal489
  rw [ready]
  change (match gate485 checked.2 with
    | .recursive hits => (@G05Continuation488.blockedByK2 α hits)
    | .allSafe _ => finishCheckedG05Tape491 p test checked supply next) = _
  cases coords with
  | nil =>
    cases how : gate485 checked.2 with
    | recursive hits =>
      exact False.elim (a_checked_g05_tape_for_zero_demand_has_no_positive_gate491 ready Allowed scope.1 how)
    | allSafe ords =>
      cases old : readG05Preflight489 p gd pos rel [] permit with
      | none => exact finish
      | some out =>
        cases out with
        | recursive hits =>
          exact False.elim (empty_coordinates_never_create_an_early_positive_g05_classification489 hits old)
        | allSafe _ => exact finish
  | cons first tail =>
    have received : readG05SignedReceipt489 p gd pos rel (first::tail) permit receipt =
        some (gate485 checked.2) := by
      rw [←fixed_g05_gate_agrees_with_existing_nonempty_signed_receipt_on_every_input491 p gd pos rel first tail permit receipt]
      simp [gateG05FixedReceipt491,ready]
    have scanned := (nonempty_original_g05_preflight_result_is_iff_existence_of_a_matching_checked_signed_receipt489
      p gd pos rel (first::tail) permit Allowed scope (List.cons_ne_nil first tail) (gate485 checked.2)).mpr
      ⟨receipt,received⟩
    rw [scanned]
    cases gate485 checked.2 with
    | recursive _ => rfl
    | allSafe _ => exact finish

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
