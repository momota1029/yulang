import Yulang.GeneralDeclarativeI65I74G05MenuReportReification492

namespace Yulang.GeneralDeclarativeI65.I72.CandidateTape485
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open GeneralDeclarations (Declaration)

def G05ReportedMenuGap492 {n : Nat} (p : FullProblem) (test : G05LocalChecker487)
    (menu : G05LocalTokenMenu492) (r : G05Report487 n) : Prop :=
  ∃ (i : Fin (visible485 p).length) (row : G05CandidateRow487 n) (d : Declaration) (v : G05LocalVerdict487),
    r.rows[i.val]? = some row ∧ OriginalRosterCell485 p i.val (row.ordinal,d) ∧
    row.mark = .nonrecursive v ∧
    ∀ token ∈ menu i.val row.ordinal d, test i.val row.ordinal d token ≠ some v

/-- For a report already known exact, a missing wire means lack of a
token at an original slot, not a different classification of the slot. -/
theorem an_exact_g05_report_fails_a_finite_menu_iff_an_original_reported_local_slot_has_a_gap492
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487) (menu : G05LocalTokenMenu492)
    (r : G05Report487 n) (Allowed : Nat → CandidateVisitKey485 n → Prop) (meaning : G05LocalMeaning487)
    (scope : G05ExactVisitInputs487 p gd pos rel coords permit Allowed)
    (localSound : ∀ i ord d token v, test i ord d token = some v → meaning i ord d v)
    (exactReport : G05ExactCandidateReport487 p gd pos rel coords Allowed meaning r) :
    buildG05MenuWitness492 p gd pos rel coords permit test menu r = none ↔ G05ReportedMenuGap492 p test menu r := by
  classical
  let completeness := g05_finite_menu_produces_a_wire_iff_the_report_is_exact_and_its_own_slots_are_covered492
    p gd pos rel coords permit test menu r Allowed meaning scope localSound
  constructor
  · intro failed
    by_cases gap : G05ReportedMenuGap492 p test menu r
    · exact gap
    · have coverage : G05ReportedMenuCoverage492 p test menu r := by
        intro i row d v atRow original mark
        by_cases ready : ∃ token ∈ menu i.val row.ordinal d, test i.val row.ordinal d token = some v
        · exact ready
        · exact False.elim (gap ⟨i,row,d,v,atRow,original,mark,
            fun token member read => ready ⟨token,member,read⟩⟩)
      obtain ⟨w,built⟩ := completeness.mpr ⟨exactReport,coverage⟩
      rw [failed] at built
      cases built
  · rintro ⟨i,row,d,v,atRow,original,mark,missing⟩
    cases built : buildG05MenuWitness492 p gd pos rel coords permit test menu r with
    | none => rfl
    | some witness =>
      have cov := (completeness.mp ⟨witness,built⟩).2
      obtain ⟨token,member,passed⟩ := cov i row d v atRow original mark
      exact False.elim (missing token member passed)

theorem enlarging_g05_menus_preserves_the_existence_of_a_wire_for_the_same_report492
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (a b : G05LocalTokenMenu492) (r : G05Report487 n)
    (Allowed : Nat → CandidateVisitKey485 n → Prop) (meaning : G05LocalMeaning487)
    (scope : G05ExactVisitInputs487 p gd pos rel coords permit Allowed)
    (localSound : ∀ i ord d token v, test i ord d token = some v → meaning i ord d v)
    (includeMenu : ∀ i ord d token, token ∈ a i ord d → token ∈ b i ord d)
    (old : ∃ wire, buildG05MenuWitness492 p gd pos rel coords permit test a r = some wire) :
    ∃ wire, buildG05MenuWitness492 p gd pos rel coords permit test b r = some wire := by
  obtain ⟨exactReport,oldCover⟩ :=
    (g05_finite_menu_produces_a_wire_iff_the_report_is_exact_and_its_own_slots_are_covered492
      p gd pos rel coords permit test a r Allowed meaning scope localSound).mp old
  refine (g05_finite_menu_produces_a_wire_iff_the_report_is_exact_and_its_own_slots_are_covered492
    p gd pos rel coords permit test b r Allowed meaning scope localSound).mpr ⟨exactReport,?_⟩
  intro i row d v pos original mark
  obtain ⟨token,member,accepted⟩ := oldCover i row d v pos original mark
  exact ⟨token,includeMenu i.val row.ordinal d token member,accepted⟩

theorem a_g05_report_with_only_required_cycles_needs_no_local_menu_tokens492
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (permit : Nat → CandidateVisitKey485 n → Bool) (test : G05LocalChecker487)
    (r : G05Report487 n) (Allowed : Nat → CandidateVisitKey485 n → Prop) (meaning : G05LocalMeaning487)
    (scope : G05ExactVisitInputs487 p gd pos rel coords permit Allowed)
    (localSound : ∀ i ord d token v, test i ord d token = some v → meaning i ord d v)
    (exactReport : G05ExactCandidateReport487 p gd pos rel coords Allowed meaning r)
    (allCycle : ∀ row ∈ r.rows, row.mark = .requiredCycle) :
    ∃ wire, buildG05MenuWitness492 p gd pos rel coords permit test (fun _ _ _ => []) r = some wire := by
  refine (g05_finite_menu_produces_a_wire_iff_the_report_is_exact_and_its_own_slots_are_covered492
    p gd pos rel coords permit test (fun _ _ _ => []) r Allowed meaning scope localSound).mpr ⟨exactReport,?_⟩
  intro i row d v stored original mark
  have wrong := (allCycle row (List.mem_of_getElem? stored)).symm.trans mark
  cases wrong

end Yulang.GeneralDeclarativeI65.I72.CandidateTape485
