import Yulang.GeneralDeclarativeI65I74G05FixedTapePriority491

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open LiteralVisits473 (Checkpoint)
open TypedRootSafety482 (requestRootCheck)

/-- Build and verify original roots and candidate geometry only.
This has no local token emitter, local matcher, report, or verdict input. -/
def buildG05BareReceipt491 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) : Option (G05SignedReceipt489 n) := do
  let roots ← computedOriginalRootCertificates487 p.old.state.core pos rel
    (p.old.root.demand.arguments.map (·.lower))
  let compiled ← compileG05AtCheckedDemand491 p gd pos rel coords permit
  let receipt : G05SignedReceipt489 n := ⟨roots,compiled.map fun x => (x.authoredOrdinal,x.packet)⟩
  let _ ← recheckG05FixedTape491 p gd pos rel coords permit receipt
  pure receipt

theorem a_built_g05_bare_receipt_replays_without_any_additional_input491
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {receipt : G05SignedReceipt489 n}
    (success : buildG05BareReceipt491 p gd pos rel coords permit = some receipt) :
    ∃ checked, recheckG05FixedTape491 p gd pos rel coords permit receipt = some checked := by
  unfold buildG05BareReceipt491 at success
  cases foundRoots : computedOriginalRootCertificates487 p.old.state.core pos rel
      (p.old.root.demand.arguments.map (·.lower)) with
  | none => simp [foundRoots] at success
  | some roots =>
    cases ready : compileG05AtCheckedDemand491 p gd pos rel coords permit with
    | none => simp [foundRoots,ready,Option.bind] at success
    | some compiled =>
      cases replayed : recheckG05FixedTape491 p gd pos rel coords permit
          ⟨roots,compiled.map fun x => (x.authoredOrdinal,x.packet)⟩ with
      | none => simp [foundRoots,ready,replayed,Option.bind] at success
      | some checked =>
        have eq : (⟨roots,compiled.map fun x => (x.authoredOrdinal,x.packet)⟩ : G05SignedReceipt489 n) =
            receipt := Option.some.inj
          (by simpa [foundRoots,ready,replayed,Option.bind] using success)
        exact ⟨checked,eq ▸ replayed⟩

theorem g05_bare_builder_succeeds_under_the_independent_original_visit_inputs_for_every_arity491
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool)
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (scope : G05ExactVisitInputs487 p gd pos rel coords permit Allowed) :
    ∃ receipt, buildG05BareReceipt491 p gd pos rel coords permit = some receipt := by
  cases coords with
  | nil =>
    have empty := empty_safe_coordinate_list_has_no_hidden_requested_lower488 scope.2.2.1
    have roots : computedOriginalRootCertificates487 p.old.state.core pos rel
        (p.old.root.demand.arguments.map (·.lower)) = some [] := by
      rw [empty]
      rfl
    obtain ⟨rows,compiled,_,raw,_⟩ := zero_demand_arg_roster_generates_exactly_one_empty_wire_per_visible_slot488
      p gd pos rel permit
    let receipt : G05SignedReceipt489 n := ⟨[],rows.map (fun x => (x.authoredOrdinal,x.packet))⟩
    have rooted : requestRootCheck p pos rel receipt.roots = true := by
      simp [requestRootCheck,receipt,empty,TypedRootSafety482.noRootReturnBool]
    have ran : recheckG05FixedTape491 p gd pos rel [] permit receipt =
        some (rows,rows.map fun x => (x.authoredOrdinal,false)) :=
      fixed_g05_tape_read_is_exactly_root_check_compilation_and_original_tape_replay491.mpr
        ⟨rfl,rooted,compiled,raw⟩
    have replay : recheckG05FixedTape491 p gd pos rel [] permit
        ⟨[],rows.map (fun x => (x.authoredOrdinal,x.packet))⟩ =
        some (rows,rows.map fun x => (x.authoredOrdinal,false)) := ran
    exact ⟨receipt,by
      simp [buildG05BareReceipt491,roots,compileG05AtCheckedDemand491,compiled,receipt,replay,Option.bind]⟩
  | cons first rest =>
    obtain ⟨out,auto⟩ := original_nonempty_g05_demand_replays_full_preflight_without_any_local_receipts489
      p gd pos rel (first::rest) permit Allowed scope (List.cons_ne_nil first rest)
    unfold readG05Preflight489 at auto
    cases h : computedOriginalRootCertificates487 p.old.state.core pos rel
        (p.old.root.demand.arguments.map (·.lower)) with
    | none => simp [h] at auto
    | some roots =>
      simp only [h,bind,Option.bind] at auto
      split at auto
      · rename_i exactRoots
        obtain ⟨_,rows,compiled,replayed⟩ := scoped_election_checks_unchanged_safe_original_roots_and_full_packet_tape487 auto
        have safe : requestRootCheck p pos rel roots = true :=
          computed_original_roots_pass_unmodified_ordered_request_root_check487 _ _ _ _ _ h
        let receipt : G05SignedReceipt489 n := ⟨roots,rows.map (fun x => (x.authoredOrdinal,x.packet))⟩
        have built := exactRoots ▸ compiled
        have signed : readG05SignedReceipt489 p gd pos rel (first::rest) permit receipt = some out := by
          simp [readG05SignedReceipt489,receipt,exactRoots,safe,built,replayed]
        have gate := (fixed_g05_gate_agrees_with_existing_nonempty_signed_receipt_on_every_input491
          p gd pos rel first rest permit receipt).trans signed
        cases ran : recheckG05FixedTape491 p gd pos rel (first::rest) permit receipt with
        | none => simp [gateG05FixedReceipt491,ran] at gate
        | some result =>
          have replay : recheckG05FixedTape491 p gd pos rel (first::rest) permit
              ⟨roots,rows.map (fun x => (x.authoredOrdinal,x.packet))⟩ = some result := ran
          exact ⟨receipt,by
            simp [buildG05BareReceipt491,h,compileG05AtCheckedDemand491,built,receipt,replay,Option.bind]⟩
      · cases auto

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
