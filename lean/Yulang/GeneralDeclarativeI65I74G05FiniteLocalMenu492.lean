import Yulang.GeneralDeclarativeI65I74G05WireEvidence492
import Yulang.GeneralDeclarativeI65I74G05StagedWitness491

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open GeneralDeclarations (Declaration)

/-- A finite caller-supplied list of candidate encodings for a local
verdict. Searching it encodes a requested verdict; it does not match a body. -/
abbrev G05LocalTokenMenu492 := Nat → Nat → Declaration → List (List Nat)

def restrictG05LocalCheckerToMenu492 (test : G05LocalChecker487)
    (menu : G05LocalTokenMenu492) : G05LocalChecker487 :=
  fun i ord d token => if token ∈ menu i ord d then test i ord d token else none

def emitG05LocalTokenFromMenu492 (test : G05LocalChecker487)
    (menu : G05LocalTokenMenu492) : G05LocalTokenEmitter491 :=
  fun i ord d v => (menu i ord d).find? fun token => decide (test i ord d token = some v)

theorem restricted_g05_codec_decodes_iff_original_success_and_actual_menu_membership492
    (test : G05LocalChecker487) (menu : G05LocalTokenMenu492) (i ord : Nat)
    (d : Declaration) (token : List Nat) (v : G05LocalVerdict487) :
    restrictG05LocalCheckerToMenu492 test menu i ord d token = some v ↔
      token ∈ menu i ord d ∧ test i ord d token = some v := by
  by_cases h : token ∈ menu i ord d <;> simp [restrictG05LocalCheckerToMenu492,h]

theorem a_successful_g05_menu_emission_is_in_the_menu_and_decodes_as_the_requested_verdict492
    {test : G05LocalChecker487} {menu : G05LocalTokenMenu492} {i ord : Nat}
    {d : Declaration} {token : List Nat} {v : G05LocalVerdict487}
    (emits : emitG05LocalTokenFromMenu492 test menu i ord d v = some token) :
    token ∈ menu i ord d ∧ test i ord d token = some v := by
  let predicate : List Nat → Bool := fun input => decide (test i ord d input = some v)
  have checked : (menu i ord d).find? predicate = some token := emits
  have yes : predicate token = true := List.find?_some checked
  exact ⟨List.mem_of_find?_eq_some checked,of_decide_eq_true yes⟩

theorem g05_finite_menu_emitter_succeeds_iff_a_checked_token_is_in_the_given_menu492
    (test : G05LocalChecker487) (menu : G05LocalTokenMenu492) (i ord : Nat)
    (d : Declaration) (v : G05LocalVerdict487) :
    (∃ emitted, emitG05LocalTokenFromMenu492 test menu i ord d v = some emitted) ↔
      ∃ token ∈ menu i ord d, test i ord d token = some v := by
  constructor
  · rintro ⟨tok,ok⟩
    exact ⟨tok,a_successful_g05_menu_emission_is_in_the_menu_and_decodes_as_the_requested_verdict492 ok⟩
  · rintro ⟨tok,member,decodes⟩
    have available : (emitG05LocalTokenFromMenu492 test menu i ord d v).isSome := by
      exact List.find?_isSome.mpr ⟨tok,member,decide_eq_true decodes⟩
    cases out : emitG05LocalTokenFromMenu492 test menu i ord d v with
    | none => simp [out] at available
    | some wire => exact ⟨wire,rfl⟩

theorem every_verdict_decoded_by_a_restricted_g05_checker_can_be_reemitted_from_its_menu492
    (test : G05LocalChecker487) (menu : G05LocalTokenMenu492) :
    G05EmitterCoversDecodedVerdicts491 (restrictG05LocalCheckerToMenu492 test menu)
      (emitG05LocalTokenFromMenu492 test menu) := by
  intro i ord d tok v read
  let spec := restricted_g05_codec_decodes_iff_original_success_and_actual_menu_membership492 test menu
  obtain ⟨wire,emits⟩ := (g05_finite_menu_emitter_succeeds_iff_a_checked_token_is_in_the_given_menu492
    test menu i ord d v).mpr ⟨tok,(spec i ord d tok v).mp read⟩
  exact ⟨wire,emits,(spec i ord d wire v).mpr
    (a_successful_g05_menu_emission_is_in_the_menu_and_decodes_as_the_requested_verdict492 emits)⟩

theorem g05_menu_emission_is_exactly_the_first_matching_payload_in_its_given_order492
    (test : G05LocalChecker487) (menu : G05LocalTokenMenu492) (i ord : Nat)
    (d : Declaration) (v : G05LocalVerdict487) (token : List Nat) :
    emitG05LocalTokenFromMenu492 test menu i ord d v = some token ↔
      test i ord d token = some v ∧
      ∃ earlierEntries laterEntries, menu i ord d = earlierEntries ++ token::laterEntries ∧
        ∀ earlier ∈ earlierEntries, test i ord d earlier ≠ some v := by
  unfold emitG05LocalTokenFromMenu492
  rw [List.find?_eq_some_iff_append]
  simp

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
