import Yulang.GeneralDeclarativeI65I74G08SignedGate518
import Yulang.GeneralDeclarativeI65I74G08LiteralWhereFixture518

set_option maxHeartbeats 35000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable readPrecheckedHead prechecked_reader_never_renumbers_the_visible_roster)
open CandidateTape485
open ObservationAlternatives473 (Positions)
open GeneralDeclarativeWhere319 (Capture)
open TypedRootSafety482 (requestRootCheckSound)

theorem the_old_prechecked_head_cannot_read_an_original_nonpoint_argument518
    {p : FullProblem} (gd : CheckedTable p.old.state.core.current)
    (i j : Nat) (a : Capture) (atArg : p.old.root.demand.arguments[j]? = some a)
    (nonpoint : ¬ (a.lower = a.center ∧ a.center = a.upper)) :
    readPrecheckedHead (p := p.old) gd ⟨i,j⟩ = none := by
  cases result : readPrecheckedHead (p := p.old) gd ⟨i,j⟩ with
  | none => rfl
  | some head =>
    have location := prechecked_reader_never_renumbers_the_visible_roster result
    have atHead := head.orig.actualArgument
    rw [location] at atHead
    have eq : head.orig.capture = a := Option.some.inj (atHead.symm.trans atArg)
    exact False.elim (nonpoint (eq ▸ head.point))

theorem an_old_scoped_candidate_cannot_catalogue_an_actual_nonpoint_argument518
    {p : FullProblem} (gd : CheckedTable p.old.state.core.current)
    {n : Nat} (pos : Positions n) (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (i offset j : Nat) (roots : List (Fin n)) (permit : CandidateVisitKey485 n → Bool)
    (here : j < roots.length) (a : Capture) (atArg : p.old.root.demand.arguments[offset+j]? = some a)
    (openArg : ¬ (a.lower = a.center ∧ a.center = a.upper)) :
    compileScopedArguments487 p gd pos rel palette i permit offset roots = none := by
  induction roots generalizing offset j with
  | nil => simp at here
  | cons root rest ih =>
    cases j with
    | zero =>
      have no := the_old_prechecked_head_cannot_read_an_original_nonpoint_argument518 gd i offset a
        (by simpa only [Nat.add_zero] using atArg) openArg
      have first : readOriginalArgumentStart486 p gd pos i offset root = none := by
        unfold readOriginalArgumentStart486
        split <;> simp [no,Option.bind]
      simp [compileScopedArguments487,first,Option.bind]
    | succ k =>
      have readLater : p.old.root.demand.arguments[offset+1+k]? = some a := by
        rwa [show offset+1+k = offset+k.succ by omega]
      have restNo := ih (offset+1) k (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using here) readLater
      simp only [compileScopedArguments487]
      cases first : readOriginalArgumentStart486 p gd pos i offset root with
      | none => rfl
      | some head =>
        cases plan : compileScopedFootprint487 rel palette offset head.site permit with
        | none => simp [plan,Option.bind]
        | some keys => simp [plan,restNo,Option.bind]

theorem nonempty_old_signed_roster_compilation_fails_on_an_actual_nonpoint_demand518
    {p : FullProblem} (gd : CheckedTable p.old.state.core.current)
    {n : Nat} (pos : Positions n) (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (roots : List (Fin n)) (permit : Nat → CandidateVisitKey485 n → Bool)
    (visibleSome : 0 < (visible485 p).length) (a : Capture) (j : Nat)
    (atArg : p.old.root.demand.arguments[j]? = some a)
    (openArg : ¬ (a.lower = a.center ∧ a.center = a.upper)) :
    compileScopedRoster487 p gd pos rel palette roots permit = none := by
  have no (i : Nat) : compileScopedCandidate487 p gd pos rel palette roots permit i = none := by
    unfold compileScopedCandidate487
    cases source : rosterCell485 p i with
    | none => rfl
    | some pair =>
      obtain ⟨ord,d⟩ := pair
      by_cases arity : d.head.length = p.old.root.demand.arguments.length ∧
          roots.length = p.old.root.demand.arguments.length
      · have rootHas : j < roots.length :=
          arity.2.symm ▸ (List.getElem?_eq_some_iff.mp atArg).1
        have noneArgs := an_old_scoped_candidate_cannot_catalogue_an_actual_nonpoint_argument518
          gd pos rel palette i 0 j roots (permit ord) rootHas a
          (by simpa only [Nat.zero_add] using atArg) openArg
        simp [Option.bind,arity,noneArgs]
      · simp [Option.bind,arity]
  unfold compileScopedRoster487
  cases slots : List.range (visible485 p).length with
  | nil =>
    have n := congrArg List.length slots
    simp only [List.length_range,List.length_nil] at n
    omega
  | cons i rest => simp [List.mapM_cons,no,Option.bind]

/-- The old reader requires point input; a nonempty genuine open demand
has no legacy signed receipt, irrespective of the supplied graph, allow
policy, or numeric tokens. This is not a language rejection. -/
theorem no_old_fixed_signed_receipt_attests_an_open_original_request_with_a_visible_candidate518
    {p : FullProblem} (gd : CheckedTable p.old.state.core.current)
    {n : Nat} (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n)
    (visibleSome : 0 < (visible485 p).length) (a : Capture) (j : Nat)
    (atArg : p.old.root.demand.arguments[j]? = some a)
    (openArg : ¬ (a.lower = a.center ∧ a.center = a.upper)) :
    gateG05FixedReceipt491 p gd pos rel coords permit receipt = none := by
  unfold gateG05FixedReceipt491
  suffices recheckG05FixedTape491 p gd pos rel coords permit receipt = none by simp [this]
  cases checked : recheckG05FixedTape491 p gd pos rel coords permit receipt with
  | none => rfl
  | some out =>
    obtain ⟨computed,bits⟩ := out
    obtain ⟨rootList,rootOK,compiled,_⟩ :=
      fixed_g05_tape_read_is_exactly_root_check_compilation_and_original_tape_replay491.mp checked
    cases coords with
    | nil =>
      have all := requestRootCheckSound p pos rel receipt.roots rootOK
      rw [rootList] at all
      have empty := empty_safe_coordinate_list_has_no_hidden_requested_lower488 all
      rw [empty] at atArg
      simp at atArg
    | cons root tail =>
      have no := nonempty_old_signed_roster_compilation_fails_on_an_actual_nonpoint_demand518
        gd pos rel (computedOriginalPalette486 p.old.state.core pos rel)
          (root::tail) permit visibleSome a j atArg openArg
      simp [compileG05AtCheckedDemand491,no] at compiled

namespace Fixture

theorem the_actual_positive_plain_body_with_open_original_bounds_has_no_old_signed_receipt518
    (gd : CheckedTable literalPlainProblem518.old.state.core.current)
    {n : Nat} (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) :
    gateG05FixedReceipt491 literalPlainProblem518 gd pos rel coords permit receipt = none := by
  exact no_old_fixed_signed_receipt_attests_an_open_original_request_with_a_visible_candidate518
    gd pos rel coords permit receipt (by decide +kernel) ⟨10,11,12⟩ 0 rfl (by decide +kernel)

end Fixture
end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
