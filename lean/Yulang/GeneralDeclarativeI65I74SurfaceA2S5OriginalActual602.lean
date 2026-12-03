import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Check602
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Actual602
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5Ingress602

/-! Checked original-byte applications of the actual runner to the
specific authored positive, negative and empty-roster controls.
This uses actual computation and grammar witnesses, not the frozen
universal roster's membership conclusion. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Examples
open SurfaceA2Goal594 SurfaceA2Goal594.Actual
open S1 S1.File596
open S5
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

private theorem prepared_declaration_rows_are_computed
    {b : ByteArray} {q : Nat} {p : S4.Prepared}
    (ran : S4.prepareOriginal b q = some p) :
    S3.lowerOriginal b = some p.declarations := by
  unfold S4.prepareOriginal at ran
  cases hor : S1.Frame597.recoverLexicalTransfer b with
  | none => simp [hor] at ran
  | some origins =>
    cases hdec : S3.lowerOriginal b with
    | none => simp [hor,hdec] at ran
    | some rows =>
      cases hscheme : S4.lowerOriginal b q with
      | none => simp [hor,hdec,hscheme] at ran
      | some scheme =>
        cases hmodel : S4.solveAssignment scheme S4.bottomParams with
        | none => simp [hor,hdec,hscheme,hmodel] at ran
        | some model =>
          simp [hor,hdec,hscheme,hmodel] at ran
          subst p
          rfl

private theorem actual_original_view
    {f : File} {q : Nat} {c : Call} {seats : List Seat}
    (scope : SyntaxScope f) (call : CallAt f q c)
    (expected : authoredSeatView f c = some seats) :
    ∃ p, rosterOriginal f.text.toByteArray q = some (p,seats) ∧ KnownListLower p q := by
  have auth := authored_scope_has_exact_range scope
  obtain ⟨p,run,prep⟩ := S4.one_original_input_prepares_all_four_stages_without_selection auth call
  have tbl := prepared_declaration_rows_are_computed run
  have recovered := (original_file_decoder_iff_actual_written_file _ _).mpr auth
  unfold S3.lowerOriginal at tbl
  rw [recovered] at tbl
  change S3.typedRows f = some p.declarations at tbl
  have compiled : collect f c p.declarations = seats := by
    unfold authoredSeatView at expected
    rw [tbl] at expected
    exact Option.some.inj expected
  refine ⟨p,?_,successful_exact_preparation_exposes_known_list_lower run prep⟩
  unfold rosterOriginal
  change atStmt f q = some (.call c) at call
  simp [run,prep.fromSource.1,call,compiled]

theorem original_spare_controls_select_only_applicable_roles :
    checkOriginalRoster spareAbsent602.text.toByteArray 12 [mainSeat] = true ∧
    checkOriginalRoster spareRigid602.text.toByteArray 13 [mainSeat] = true ∧
    checkOriginalRoster spareList602.text.toByteArray 13 [mainSeat,spareSeat] = true := by
  have scope := SurfaceA2Goal594.I116.Examples.spare_controls_well_scoped
  have checks := typed_roster_controls_keep_every_matching_physical_seat
  obtain ⟨p,a,_⟩ := actual_original_view (q:=12) scope.1 rfl checks.1
  obtain ⟨r,b,_⟩ := actual_original_view (q:=13) scope.2.1 rfl checks.2.1
  obtain ⟨s,c,_⟩ := actual_original_view (q:=13) scope.2.2 rfl checks.2.2.1
  exact ⟨roster_file_checker_requires_the_exact_ordered_computation.mpr ⟨p,a⟩,
    roster_file_checker_requires_the_exact_ordered_computation.mpr ⟨r,b⟩,
    roster_file_checker_requires_the_exact_ordered_computation.mpr ⟨s,c⟩⟩

theorem original_same_role_rivals_cannot_be_shortened_to_one_seat :
    checkOriginalRoster sameRole.text.toByteArray 12 [mainSeat,otherLabelSeat] = true ∧
    checkOriginalRoster sameRole.text.toByteArray 12 [mainSeat] = false ∧
    checkOriginalRoster sameRole.text.toByteArray 12 [otherLabelSeat,mainSeat] = false := by
  obtain ⟨p,run,_⟩ := actual_original_view (q:=12) same_role_and_no_list_are_authored.1 rfl
    typed_roster_controls_keep_every_matching_physical_seat.2.2.2.1
  exact ⟨roster_file_checker_requires_the_exact_ordered_computation.mpr ⟨p,run⟩,
    roster_file_checker_rejects_any_different_claim run (by decide),
    roster_file_checker_rejects_any_different_claim run (by decide)⟩

theorem original_empty_roster_differs_from_an_invalid_call_position :
    checkOriginalRoster missingList.text.toByteArray 10 [] = true ∧
    checkOriginalRoster missingList.text.toByteArray 0 [] = false := by
  obtain ⟨p,run,_⟩ := actual_original_view (q:=10) same_role_and_no_list_are_authored.2 rfl
    typed_roster_controls_keep_every_matching_physical_seat.2.2.2.2
  refine ⟨roster_file_checker_requires_the_exact_ordered_computation.mpr ⟨p,run⟩,?_⟩
  unfold checkOriginalRoster rosterOriginal
  cases got : S4.prepareOriginal missingList.text.toByteArray 0 with
  | none => rfl
  | some p =>
    have scope := same_role_and_no_list_are_authored.2
    have decoder := (original_file_decoder_iff_actual_written_file _ _).mpr
      (authored_scope_has_exact_range scope)
    have at0 : atStmt missingList 0 = some (.enum "seed" "one") := rfl
    have noLower : S4.lowerOriginal missingList.text.toByteArray 0 = none := by
      simp [S4.lowerOriginal,decoder,at0]
    unfold S4.prepareOriginal at got
    cases ht : S1.Frame597.recoverLexicalTransfer missingList.text.toByteArray <;>
      cases hw : S3.lowerOriginal missingList.text.toByteArray <;>
      simp [ht,hw,noLower] at got

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Examples
