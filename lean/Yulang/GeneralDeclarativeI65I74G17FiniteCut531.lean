import Yulang.GeneralDeclarativeI65I74G17Conjunctive531

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531

/-- Witnesses a lack of finite head grounds without deleting any raw
equation. Every alternative still has at least one unavailable
premise, and no independent root is in the cut. -/
def NoGroundCut531 (g : ConjunctiveTable531) (cut : List Nat) : Prop :=
  (∀ n ∈ cut, g.grounded n = false) ∧
  ∀ r ∈ g.rules, r.target ∈ cut → ∃ a ∈ r.needs, a ∈ cut

theorem any_closed_unsupported_cut_refutes_finite_grounding531
    (g : ConjunctiveTable531) {cut : List Nat} (proof : NoGroundCut531 g cut)
    {n : Nat} (known : GroundProof531 g n) : n ∉ cut := by
  induction known with
  | base _ independent =>
    intro member
    have contradiction := proof.1 _ member
    rw [independent] at contradiction
    cases contradiction
  | rule inBook _ _ ih =>
    intro there
    obtain ⟨n,needed,held⟩ := proof.2 _ inBook there
    exact ih n needed held

def finiteUngrounded531 (g : ConjunctiveTable531) : List Nat :=
  g.originalSites.filter fun n => !(finiteGrounds531 g).contains n

theorem finite_ungrounded_cut_keeps_the_exact_available_input_boundary531
    (g : ConjunctiveTable531) (n : Nat) :
    n ∈ finiteUngrounded531 g ↔ n ∈ g.originalSites ∧ ¬ GroundProof531 g n := by
  simp [finiteUngrounded531,finite_ground_check_iff_inductive_proof_using_all_required_sources531]

theorem every_alternative_for_an_ungrounded_head_has_a_real_missing_premise531
    (g : ConjunctiveTable531)
    (coverage : ∀ r ∈ g.rules, ∀ a ∈ r.needs, a ∈ g.originalSites) :
    NoGroundCut531 g (finiteUngrounded531 g) := by
  classical
  constructor
  · intro n atN
    obtain ⟨site,missing⟩ := (finite_ungrounded_cut_keeps_the_exact_available_input_boundary531 ..).mp atN
    cases h : g.grounded n with
    | false => rfl
    | true => exact (missing (.base site h)).elim
  · intro r atR fail
    obtain ⟨site,missing⟩ := (finite_ungrounded_cut_keeps_the_exact_available_input_boundary531 ..).mp fail
    by_cases found : ∃ a ∈ r.needs, a ∈ finiteUngrounded531 g
    · exact found
    · exfalso
      apply missing
      refine .rule atR site ?_
      intro a atA
      by_cases ground : GroundProof531 g a
      · exact ground
      · exact (found ⟨a,atA,(finite_ungrounded_cut_keeps_the_exact_available_input_boundary531 ..).mpr
          ⟨coverage r atR a atA,ground⟩⟩).elim

def checkNoGroundCut531 (g : ConjunctiveTable531) (cut : List Nat) : Bool :=
  cut.all (fun n => !(g.grounded n)) &&
    g.rules.all (fun r => !cut.contains r.target || r.needs.any cut.contains)

theorem check_cut_requires_no_seed_and_a_missing_prerequisite_of_every_alternative531
    (g : ConjunctiveTable531) (cut : List Nat) :
    checkNoGroundCut531 g cut = true ↔ NoGroundCut531 g cut := by
  unfold checkNoGroundCut531 NoGroundCut531
  simp only [Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',List.contains_iff_mem,
    Bool.or_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨seed,kept⟩
    refine ⟨seed,?_⟩
    intro r haveR goal
    exact (kept r haveR).resolve_left (by simp [goal])
  · rintro ⟨seed,kept⟩
    refine ⟨seed,?_⟩
    intro r haveR
    by_cases inside : r.target ∈ cut
    · exact .inr (kept r haveR inside)
    · exact .inl (by simp [inside])

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
