import Yulang.GeneralDeclarativeI65I74G17Conjunctive531

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
open OpenTail414.FiniteClosure496 (Walk)

def singletonSourceRules531 (g : SupportTable531) : List SupportRule531 :=
  g.sites.flatMap fun i => (g.sites.filter fun j => g.edge i j).map fun j => ⟨i,[j]⟩

def embedSingletonGrounds531 (g : SupportTable531) : ConjunctiveTable531 :=
  ⟨g.sites,fun i => g.authored i || g.completed i,singletonSourceRules531 g⟩

private theorem singleton_uses_exact_edge531 (g : SupportTable531) {i j : Nat} (edge : g.edge i j = true) :
    (⟨i,[j]⟩ : SupportRule531) ∈ singletonSourceRules531 g := by
  exact List.mem_flatMap.mpr ⟨i,(g.bounded i j edge).1,
    List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨(g.bounded i j edge).2,edge⟩,rfl⟩⟩

private theorem every_singleton_rule_has_exact_edge531 (g : SupportTable531) {r : SupportRule531}
    (inBook : r ∈ singletonSourceRules531 g) :
    ∃ i j, r = ⟨i,[j]⟩ ∧ g.edge i j = true := by
  obtain ⟨i,_,within⟩ := List.mem_flatMap.mp inBook
  obtain ⟨j,hits,exact⟩ := List.mem_map.mp within
  exact ⟨i,j,exact.symm,(List.mem_filter.mp hits).2⟩

private theorem lift_positive_walk531 (g : SupportTable531) {i j : Nat} (p : Walk g.edge i j) :
    GroundProof531 (embedSingletonGrounds531 g) j → GroundProof531 (embedSingletonGrounds531 g) i := by
  induction p with
  | @step a b edge =>
    intro known
    refine GroundProof531.rule (g := embedSingletonGrounds531 g) (r := ⟨a,[b]⟩)
      (singleton_uses_exact_edge531 g edge) (g.bounded _ _ edge).1 ?_
    intro k seen
    have eq := List.mem_singleton.mp seen
    exact eq.symm ▸ known
  | along _ _ hfirst hlast =>
    exact fun known => hfirst (hlast known)

private theorem predecessor_of_ground_path531 (g : SupportTable531) {i j : Nat} (adj : g.edge i j = true)
    {v : Nat} (p : Path531 g j v) : Path531 g i v := by
  rcases p with rfl|walk
  · exact .inr (.step adj)
  · exact .inr (.along (.step adj) walk)

theorem original_single_dependency_rules_are_exactly_the_old_reachable_receipts531
    (g : SupportTable531) (r : Nat) :
    r ∈ finiteGrounds531 (embedSingletonGrounds531 g) ↔ Independent531 g r := by
  rw [finite_ground_check_iff_inductive_proof_using_all_required_sources531]
  constructor
  · intro finite
    induction finite with
    | base seen has =>
      have seed := has
      change (_ || _) = true at seed
      simp only [Bool.or_eq_true] at seed
      rcases seed with authored|complete
      · exact .inl ⟨_,seen,.inl rfl,authored⟩
      · exact .inr ⟨_,seen,.inl rfl,complete⟩
    | rule inBook _ _ ih =>
      obtain ⟨i,j,rfl,adj⟩ := every_singleton_rule_has_exact_edge531 g inBook
      rcases ih j List.mem_cons_self with ⟨v,inScope,path,seed⟩|⟨v,inScope,path,seed⟩
      · exact .inl ⟨v,inScope,predecessor_of_ground_path531 g adj path,seed⟩
      · exact .inr ⟨v,inScope,predecessor_of_ground_path531 g adj path,seed⟩
  · intro ready
    have seedRule : ∀ v ∈ g.sites, (g.authored v = true ∨ g.completed v = true) →
        GroundProof531 (embedSingletonGrounds531 g) v :=
      fun v site seed => .base site (by simpa only [embedSingletonGrounds531,Bool.or_eq_true] using seed)
    rcases ready with ⟨v,atV,p,h⟩|⟨v,atV,p,h⟩
    · rcases p with rfl|walk
      · exact seedRule _ atV (.inl h)
      · exact lift_positive_walk531 g walk (seedRule _ atV (.inl h))
    · rcases p with rfl|walk
      · exact seedRule _ atV (.inr h)
      · exact lift_positive_walk531 g walk (seedRule _ atV (.inr h))

def cycleWithAnIndependentSide531 (finished : Bool) : ConjunctiveTable531 :=
  ⟨[0,1,2,3],fun i => decide (i = 3) || (finished && decide (i = 1)),
    [⟨0,[1,2]⟩,⟨1,[0]⟩,⟨2,[3]⟩]⟩

def sameEdgesWithoutTheRequiredConjunction531 : ConjunctiveTable531 :=
  ⟨[0,1,2,3],fun i => decide (i = 3),[⟨0,[1]⟩,⟨0,[2]⟩,⟨1,[0]⟩,⟨2,[3]⟩]⟩

theorem one_real_seed_cannot_replace_all_required_prerequisites531 :
    ¬ GroundProof531 (cycleWithAnIndependentSide531 false) 0 ∧
    GroundProof531 (sameEdgesWithoutTheRequiredConjunction531) 0 ∧
    GroundProof531 (cycleWithAnIndependentSide531 true) 0 := by
  refine ⟨fun no => ?_,(finite_ground_check_iff_inductive_proof_using_all_required_sources531 ..).mp
    (by decide +kernel),(finite_ground_check_iff_inductive_proof_using_all_required_sources531 ..).mp
    (by decide +kernel)⟩
  have missing : 0 ∉ finiteGrounds531 (cycleWithAnIndependentSide531 false) := by decide +kernel
  exact missing ((finite_ground_check_iff_inductive_proof_using_all_required_sources531 ..).mpr no)

end Yulang.GeneralDeclarativeI65.I72.ExactUnfinished531
