import Yulang.GeneralDeclarativeI65I74G10ActualMixedInputs524
import Yulang.GeneralDeclarativeI65I74G08ComputeOpenReceipt519

set_option maxHeartbeats 50000000
set_option maxRecDepth 45000
namespace Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture

open WholeMerge517 WholeMerge517.Fixture
open ObservationAlternatives473
open ObservationRawAlias471
open GeneralDeclarativeHead320 (Equation)
open PreparedDeclarations463 (CheckedTable)
open List410 (ExactEscapeWire)

def cutActualMixedNames524 : ExactEscapeWire :=
  ⟨(List.range 91).map (fun j => if j = 20 ∨ j = 22 ∨ j = 23 then 1 else 0),[0,1]⟩

theorem no_original_ordinary_equation_is_at_the_native_lower_alias_class_in_the_actual_mixed_fixture524
    (row : Equation) (same : row ∈ frozenMixedCore521.current.ordinary.equations) :
    ¬ GeneralDeclarativeLowerKnown321.Alias frozenMixedCore521.current.ordinary 22 row.left := by
  have sites : row.left = 10 ∨ row.left = 11 ∨ row.left = 12 := by
    change row ∈ normalizedPlainRows521 at same
    simp only [normalizedPlainRows521,wholeFixtureRows517,List.take_succ_cons,List.take_zero,
      List.mem_cons,List.not_mem_nil,or_false] at same
    rcases same with rfl|rfl|rfl <;> decide +kernel
  have cut {x : Nat} (yes : checkRefutesAlias frozenMixedCore521.current.ordinary 22 x cutActualMixedNames524 = true) :
      ¬ GeneralDeclarativeLowerKnown321.Alias frozenMixedCore521.current.ordinary 22 x :=
    (raw_no_alias_iff_finite_side_cut.mp ⟨_,yes⟩)
  rcases sites with h|h|h
  · rw [h]; exact cut (by decide +kernel)
  · rw [h]; exact cut (by decide +kernel)
  · rw [h]; exact cut (by decide +kernel)

theorem no_c519_ordinary_geometry_can_invent_a_source_term_at_this_real_native_lower524
    {n : Nat} (pos : Positions n) (j : Fin n)
    (atNative : oldPosition pos j = .logical 22) :
    readTermAt frozenMixedCore521 pos j = none := by
  unfold readTermAt
  change (pos.cells.get j).tag = .logical 22 at atNative
  cases rowAt : frozenMixedCore521.current.ordinary.equations[(pos.cells.get j).oldOrdinal]? with
  | none => simp [rowAt]
  | some row =>
    simp only [rowAt,Bind.bind,Option.bind,atNative]
    split
    · rename_i checked
      obtain ⟨cut,entered⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨whole,actual⟩ := Bool.and_eq_true_iff.mp cut
      have entered : row.left ∈ connectedKeys (pos.classes.get j) := of_decide_eq_true actual
      have alias := (checked_class_is_exact_for_every_name whole row.left).mp entered
      exact False.elim (no_original_ordinary_equation_is_at_the_native_lower_alias_class_in_the_actual_mixed_fixture524
        row (List.mem_of_getElem? rowAt) alias)
    · rfl

theorem actual_mixed_named_input_is_valid_but_cannot_use_the_old_ordinary_only_signed_arg_reader524
    {n : Nat} (pos : Positions n) (j : Fin n)
    (gd : CheckedTable frozenMixedCore521.current) (vis : Nat) :
    (producedRealMixedWires524 true).isSome = true ∧
    readOriginalOpenStart519 frozenMixedProblem521 gd pos vis 1 j = none := by
  refine ⟨by decide +kernel,?_⟩
  cases old : readOriginalOpenStart519 frozenMixedProblem521 gd pos vis 1 j with
  | none => rfl
  | some seen =>
    have arg := seen.head.actualArgument
    rw [seen.address] at arg
    have actual : (⟨22,20,23⟩ : GeneralDeclarativeWhere319.Capture) = seen.head.capture :=
      Option.some.inj arg
    have atSlot : oldPosition pos j = .logical 22 := by
      rw [seen.root,←actual]
    have no := no_c519_ordinary_geometry_can_invent_a_source_term_at_this_real_native_lower524 pos j atSlot
    have result := seen.exactTerm
    change readTermAt frozenMixedCore521 pos j = some seen.term at result
    rw [no] at result
    cases result

open CandidateTape485
open TypedRootSafety482 (AllRootSafe)

theorem the_original_ordinary_only_compiler_cannot_cover_both_arguments_in_the_real_mixed_fixture524
    {n : Nat} (pos : Positions n) (gd : CheckedTable frozenMixedCore521.current)
    (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (first second : Fin n) (permit : Nat → CandidateVisitKey485 n → Bool) (i : Nat) :
    compileOpenCandidate519 frozenMixedProblem521 gd pos rel palette [first,second] permit i = none := by
  have secondBlocked := (actual_mixed_named_input_is_valid_but_cannot_use_the_old_ordinary_only_signed_arg_reader524
    pos second gd i).2
  have fullCompile (ord : Nat) :
      compileOpenArguments519 frozenMixedProblem521 gd pos rel palette i (permit ord) 0 [first,second] = none := by
    cases start : readOriginalOpenStart519 frozenMixedProblem521 gd pos i 0 first with
    | none => simp [compileOpenArguments519,start]
    | some origin =>
      cases reach : compileScopedFootprint487 rel palette 0 origin.site (permit ord) with
      | none => simp [compileOpenArguments519,start,reach]
      | some data =>
        cases data
        simp [compileOpenArguments519,start,secondBlocked]
  unfold compileOpenCandidate519
  cases actual : rosterCell485 frozenMixedProblem521 i with
  | none => rfl
  | some both =>
    obtain ⟨ord,d⟩ := both
    simp only [bind,Option.bind]
    split <;> simp [fullCompile]

theorem no_old_ordinary_only_signed_tape_can_be_accepted_for_the_proved_real_mixed_input524
    {n : Nat} (pos : Positions n) (gd : CheckedTable frozenMixedCore521.current)
    (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (receipt : G05SignedReceipt489 n) :
    readOpenSignedRoster519 frozenMixedProblem521 gd pos rel coords permit receipt = none := by
  cases ran : readOpenSignedRoster519 frozenMixedProblem521 gd pos rel coords permit receipt with
  | none => rfl
  | some bits =>
    have guard := (an_open_signed_roster_cannot_skip_or_replace_an_original_requested_root519
      frozenMixedProblem521 gd pos rel coords permit receipt ran).2.2
    have just : ∃ a b, coords = [a,b] := by
      change AllRootSafe frozenMixedCore521 pos [10,22] coords at guard
      rcases coords with _|⟨a,_|⟨b,rest⟩⟩
      · contradiction
      · exact guard.2.2.elim
      · cases rest with
        | nil => exact ⟨a,b,rfl⟩
        | cons => exact guard.2.2.2.2.elim
    obtain ⟨a,b,rfl⟩ := just
    obtain ⟨_,roster⟩ := an_open_signed_result_retains_every_visible_entry_in_order519
      frozenMixedProblem521 gd pos rel [a,b] permit receipt (fun raw key => permit raw key = true)
      (fun _ _ => Iff.rfl) ran
    let i : Fin (visible485 frozenMixedProblem521).length := ⟨0,by decide +kernel⟩
    obtain ⟨_,_,_,_,_,_,_,_,localRun⟩ := roster i
    obtain ⟨_,_,_,h,_,_⟩ := localRun
    rw [the_original_ordinary_only_compiler_cannot_cover_both_arguments_in_the_real_mixed_fixture524] at h
    cases h

end Yulang.GeneralDeclarativeI65.I72.OriginalElection524.Fixture
