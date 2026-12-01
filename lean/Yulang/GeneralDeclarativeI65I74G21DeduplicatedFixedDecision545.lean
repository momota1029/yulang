import Yulang.GeneralDeclarativeI65I74G21ExecutableJointEffectFailures545

namespace Yulang.G21OriginalKind535.FixedEffect545

def compactRosterFlags (c : Constraints) (q : Term × Term) :=
  enumerateUnionFlags541 (batchNames c [q])

def feasibleCompact (ps : List Bits) (c : Constraints) (q : Term × Term) : Bool :=
  ps.all (fun y => (compactRosterFlags c q).any (fun x => passes c x y))

def uniformCompact (ps : List Bits) (c : Constraints) (q : Term × Term) : Bool :=
  ps.all (fun y => (compactRosterFlags c q).all (fun x => !passes c x y || claim x y q))

def decideRowsCompact (ps : List Bits) (c : Constraints) (q : Term × Term) : Answer :=
  if feasibleCompact ps c q then
     if uniformCompact ps c q then .implied else .refuted
  else .noModel

theorem the_deduplicated_roster_has_a_copy_of_every_boolean_assignment
    (c : Constraints) (q : Term × Term) (x y : Bits) :
    ∃ z ∈ compactRosterFlags c q, passes c z y = passes c x y ∧ claim z y q = claim x y q := by
  obtain ⟨z,hz,eq⟩ := every_flag_assignment_has_an_enumerated_copy_on_the_given_roster541 (batchNames c [q]) x
  exact ⟨z,hz,agreement_on_batch_names_preserves_local_feasibility eq,
    agreement_on_batch_names_preserves_every_claim eq q (List.mem_append_right _ (List.Mem.head _))⟩

theorem eliminating_repeated_row_names_preserves_the_full_feasibility_answer
    (ps : List Bits) (c : Constraints) (q : Term × Term) : feasibleCompact ps c q = feasible ps c q := by
  apply Bool.eq_iff_iff.mpr
  simp only [feasibleCompact,feasible,List.all_eq_true,List.any_eq_true]
  constructor <;> intro all y hy
  · obtain ⟨x,_,yes⟩ := all y hy
    obtain ⟨z,hz,eq,_⟩ := checked_copy c q x y
    exact ⟨z,hz,eq.trans yes⟩
  · obtain ⟨x,_,yes⟩ := all y hy
    obtain ⟨z,hz,eq,_⟩ := the_deduplicated_roster_has_a_copy_of_every_boolean_assignment c q x y
    exact ⟨z,hz,eq.trans yes⟩

theorem eliminating_repeated_row_names_preserves_the_full_entailment_answer
    (ps : List Bits) (c : Constraints) (q : Term × Term) : uniformCompact ps c q = uniform ps c q := by
  apply Bool.eq_iff_iff.mpr
  simp only [uniformCompact,uniform,List.all_eq_true]
  constructor <;> intro all y hy x _
  · obtain ⟨z,hz,base,question⟩ := the_deduplicated_roster_has_a_copy_of_every_boolean_assignment c q x y
    simpa only [base,question] using all y hy z hz
  · obtain ⟨z,hz,base,question⟩ := checked_copy c q x y
    simpa only [base,question] using all y hy z hz

theorem deduplicated_fixed_effect_decision_preserves_all_three_checked_verdicts
    (ps : List Bits) (c : Constraints) (q : Term × Term) : decideRowsCompact ps c q = decideRows ps c q := by
  simp only [decideRowsCompact,decideRows,eliminating_repeated_row_names_preserves_the_full_feasibility_answer,
    eliminating_repeated_row_names_preserves_the_full_entailment_answer]

end Yulang.G21OriginalKind535.FixedEffect545
