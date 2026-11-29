import Yulang.GeneralDeclarativeI65I74G05FiniteLocalMenu492
import Yulang.GeneralDeclarativeI65I74G05ReaderExtension492

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open GeneralDeclarations (Declaration)

def G05ReportedMenuCoverage492 {n : Nat} (p : FullProblem) (test : G05LocalChecker487)
    (menu : G05LocalTokenMenu492) (r : G05Report487 n) : Prop :=
  ∀ (i : Fin (visible485 p).length) (row : G05CandidateRow487 n) (d : Declaration) v,
    r.rows[i.val]? = some row → OriginalRosterCell485 p i.val (row.ordinal,d) →
    row.mark = .nonrecursive v →
    ∃ token ∈ menu i.val row.ordinal d, test i.val row.ordinal d token = some v

def buildG05MenuWitness492 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (menu : G05LocalTokenMenu492) (r : G05Report487 n) : Option (G05FiniteWitness487 n) :=
  buildG05StagedWire491 p gd pos rel coords permit (restrictG05LocalCheckerToMenu492 test menu)
    (emitG05LocalTokenFromMenu492 test menu) r

/-- Every emitted menu byte is accepted without alteration by the
existing unrestricted dispatcher as well. -/
theorem emitted_g05_menu_wire_also_checks_with_the_original_unrestricted_decoder492
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {test : G05LocalChecker487}
    {menu : G05LocalTokenMenu492} {r : G05Report487 n} {wire : G05FiniteWitness487 n}
    (emitted : buildG05MenuWitness492 p gd pos rel coords permit test menu r = some wire) :
    checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permit test (.inr r) (.inr wire) = true := by
  have read := (staged_g05_builder_preserves_the_original_finite_receipt_and_unchanged_acceptance491 emitted).2
  exact a_g05_decoder_extension_preserves_accepted_reports_without_rewriting_any_local_token492
    (fun i ord d token v ran =>
      ((restricted_g05_codec_decodes_iff_original_success_and_actual_menu_membership492 test menu
        i ord d token v).mp ran).2) read

theorem accepting_a_g05_wire_under_a_menu_supplies_every_reported_nonrecursive_menu_case492
    {n : Nat} {p : FullProblem} {gd : CheckedTable p.old.state.core.current}
    {pos : Positions n} {rel : List (Fin n × Fin n)} {coords : List (Fin n)}
    {permit : Nat → CandidateVisitKey485 n → Bool} {test : G05LocalChecker487}
    {menu : G05LocalTokenMenu492} {r : G05Report487 n} {wire : G05FiniteWitness487 n}
    (read : checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permit
      (restrictG05LocalCheckerToMenu492 test menu) (.inr r) (.inr wire) = true) :
    G05ReportedMenuCoverage492 p test menu r := by
  intro i row d v atRow atOrig tag
  obtain ⟨actual,decl,token,stored,origin,_,mark⟩ :=
    g05_report_marks_depend_on_exact_local_tokens_not_default_classifications488
      p gd pos rel coords permit (restrictG05LocalCheckerToMenu492 test menu) read i
  have theRow := Option.some.inj (stored.symm.trans atRow)
  subst actual
  have theDecl : decl = d := congrArg Prod.snd (Option.some.inj
    (((roster_cell_reads_exactly_its_two_original_slots485 _ _ _).mpr origin).symm.trans
      ((roster_cell_reads_exactly_its_two_original_slots485 _ _ _).mpr atOrig)))
  subst decl
  rw [tag] at mark
  obtain ⟨payload,_,checked⟩ := mark
  exact ⟨payload,(restricted_g05_codec_decodes_iff_original_success_and_actual_menu_membership492 test menu
    i.val row.ordinal d payload v).mp checked⟩

/-- The finite menu only needs to cover the actual reported local
verdicts, and a missing entry never defaults to another verdict. -/
theorem g05_finite_menu_produces_a_wire_iff_the_report_is_exact_and_its_own_slots_are_covered492
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (menu : G05LocalTokenMenu492) (r : G05Report487 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (meaning : G05LocalMeaning487)
    (scope : G05ExactVisitInputs487 p gd pos rel coords permit Allowed)
    (localSound : ∀ i ord d token v, test i ord d token = some v → meaning i ord d v) :
    (∃ wire, buildG05MenuWitness492 p gd pos rel coords permit test menu r = some wire) ↔
      G05ExactCandidateReport487 p gd pos rel coords Allowed meaning r ∧
      G05ReportedMenuCoverage492 p test menu r := by
  let restricted := restrictG05LocalCheckerToMenu492 test menu
  let emit := emitG05LocalTokenFromMenu492 test menu
  constructor
  · rintro ⟨w,ran⟩
    have restrictedChecks : checkFlatWithDemandScopedG05Tag488 p gd pos rel coords permit
        restricted (.inr r) (.inr w) = true :=
      (staged_g05_builder_preserves_the_original_finite_receipt_and_unchanged_acceptance491 ran).2
    have originalChecks := emitted_g05_menu_wire_also_checks_with_the_original_unrestricted_decoder492 ran
    exact ⟨(g05_accepted_wire_is_sound_from_only_the_local_decoder_soundness_direction492
      Allowed scope meaning localSound (fun _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ => True.intro) originalChecks).2.1,
      accepting_a_g05_wire_under_a_menu_supplies_every_reported_nonrecursive_menu_case492 restrictedChecks⟩
  · rintro ⟨exactReport,localCoverage⟩
    have rDecodes := g05_report_local_meaning_can_transport_only_at_its_actual_nonrecursive_rows492
      (b := g05DecodedVerdict492 restricted) exactReport (fun i row d v atRow atOrig tag _ => by
        obtain ⟨token,inMenu,decoded⟩ := localCoverage i row d v atRow atOrig tag
        exact ⟨token,(restricted_g05_codec_decodes_iff_original_success_and_actual_menu_membership492
          test menu i.val row.ordinal d token v).mpr ⟨inMenu,decoded⟩⟩)
    have ready : ∀ i ord d v, g05DecodedVerdict492 restricted i ord d v →
        ∃ token, emit i ord d v = some token ∧ restricted i ord d token = some v := by
      intro i ord d v available
      obtain ⟨t,read⟩ := available
      exact every_verdict_decoded_by_a_restricted_g05_checker_can_be_reemitted_from_its_menu492
        test menu i ord d t v read
    exact (executable_staged_g05_witness_exists_exactly_for_independently_exact_claims491
      p gd pos rel coords permit restricted emit r Allowed (g05DecodedVerdict492 restricted) scope
      (g05_decoder_range_has_both_formal_protocol_directions492 restricted) ready).mpr rDecodes

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
