import Yulang.GeneralDeclarativeI65I74G07C415ReifyBodies511

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open ClosedResidual415 (ClosedRows ClosedParent ClosedChild ExactCandidate readCandidate415 readParent415 readChild415)
open List410 (ExactEscapeWire checkExactEscape)

private theorem directly_checked_candidate_stays_at_given_ordinal511 {s q j} {d : ExactCandidate s q}
    (found : readCandidate415 s q j = some d) : d.ordinal = j := by
  unfold readCandidate415 at found
  dsimp only at found
  split at found <;> try contradiction
  split at found <;> try contradiction
  split at found <;> try contradiction
  split at found <;> try contradiction
  split at found <;> try contradiction
  split at found <;> try contradiction
  cases Option.some.inj found
  rfl

theorem old_closed_parent_read_never_renumbers_the_declaration511
    {s q} {a : ClosedRows s q} {j : Nat} {w : ExactEscapeWire} {v : ClosedParent a}
    (ran : readParent415 a j w = some v) : v.candidate.ordinal = j := by
  unfold readParent415 at ran
  obtain ⟨c,physical,chosen⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at chosen
  by_cases safe : checkExactEscape s.core.current.ordinary a.intSlot w = true
  · rw [dite_eq_left safe] at chosen
    split at chosen <;> try contradiction
    split at chosen <;> try contradiction
    split at chosen <;> try contradiction
    cases Option.some.inj chosen
    exact directly_checked_candidate_stays_at_given_ordinal511 physical
  · rw [dite_eq_right safe] at chosen
    contradiction

theorem old_closed_child_read_never_renumbers_the_declaration511
    {s q} {a : ClosedRows s q} {p : ClosedParent a} {j : Nat} {w : ExactEscapeWire} {v : ClosedChild p}
    (ran : readChild415 p j w = some v) : v.candidate.ordinal = j := by
  unfold readChild415 at ran
  obtain ⟨c,physical,chosen⟩ := Option.bind_eq_some_iff.mp ran
  dsimp only at chosen
  by_cases safe : checkExactEscape s.core.current.ordinary a.strSlot w = true
  · rw [dite_eq_left safe] at chosen
    split at chosen <;> try contradiction
    split at chosen <;> try contradiction
    split at chosen <;> try contradiction
    split at chosen <;> try contradiction
    cases Option.some.inj chosen
    exact directly_checked_candidate_stays_at_given_ordinal511 physical
  · rw [dite_eq_right safe] at chosen
    contradiction

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
