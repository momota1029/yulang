import Yulang.GeneralDeclarativeI65I74G08CompileOpenRoster519

set_option maxHeartbeats 26000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable)
open ObservationAlternatives473 (Positions)
open CandidateTape485

def IndependentOpenPlannedKey519 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (i offset : Nat)
    (roots : List (Fin n)) (Allowed : CandidateVisitKey485 n → Prop) (key : CandidateVisitKey485 n) : Prop :=
  ∃ j root, roots[j]? = some root ∧
    ∃ s : OriginalOpenStart519 p gd pos i (offset+j) root,
      IndependentScopedVisit487 rel (offset+j) s.site Allowed key

private theorem transferScopedArgument519 {n p gd pos rel i j x y Allow key}
    (e : x = y) (s : @OriginalOpenStart519 n p gd pos i x j)
    (fact : IndependentScopedVisit487 rel x s.site Allow key) :
    IndependentScopedVisit487 rel y (e ▸ s : OriginalOpenStart519 p gd pos i y j).site Allow key := by
  cases e
  exact fact

theorem computed_open_key_plan_covers_iff_the_independent_original_trails_at_all_actual_arguments519
    {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (rel : List (Fin n × Fin n)) (palette : SignedPalette486 n)
    (i : Nat) (permit : CandidateVisitKey485 n → Bool) (Allowed : CandidateVisitKey485 n → Prop)
    (lawful : ∀ k, permit k = true ↔ Allowed k) (offset : Nat) (roots : List (Fin n))
    (key : CandidateVisitKey485 n) {keys wires}
    (run : compileOpenArguments519 p gd pos rel palette i permit offset roots = some (keys,wires)) :
    key ∈ keys ↔ IndependentOpenPlannedKey519 p gd pos rel i offset roots Allowed key := by
  induction roots generalizing offset keys wires with
  | nil =>
    cases Option.some.inj run
    simp [IndependentOpenPlannedKey519]
  | cons root tail ih =>
    obtain ⟨start,atStart,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨firstKeys,firstWires⟩,first,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨laterKeys,laterWires⟩,later,done⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨rfl,rfl⟩ : firstKeys++laterKeys = keys ∧ firstWires++laterWires = wires :=
      Prod.mk.inj (Option.some.inj done)
    have head := successful_scoped_footprint_covers_exactly_independent_prefix_authorized_old_visits487
      first Allowed lawful key
    have rest := ih (offset+1) later
    rw [List.mem_append,head,rest]
    constructor
    · rintro (one|⟨j,jroot,there,s,hit⟩)
      · exact ⟨0,root,rfl,start,by simpa only [Nat.add_zero] using one⟩
      · have step : offset+1+j = offset+j.succ := by omega
        exact ⟨j.succ,jroot,there,step ▸ s,transferScopedArgument519 step s hit⟩
    · rintro ⟨j,jroot,there,s,hit⟩
      cases j with
      | zero =>
        have agree : root = jroot := Option.some.inj there
        subst jroot
        change OriginalOpenStart519 p gd pos i offset root at s
        have exact : start = s := Option.some.inj (atStart.symm.trans
          (every_independent_original_open_start_reads_back_without_changing_its_three_coordinates519 s))
        subst s
        exact .inl hit
      | succ j =>
        have step : offset+j.succ = offset+1+j := by omega
        exact .inr ⟨j,jroot,there,step ▸ s,transferScopedArgument519 step s hit⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
