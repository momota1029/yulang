import Yulang.GeneralDeclarativeI65I74G07TransportOriginal509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarationPatterns (Pattern ConservativeSmaller normalize normalizeArgs counted lowerArgs lower
  encodeArgs)
open GeneralDeclarations (Clause)

/-- The older arbitrary-substitution certificate drops the record tail.
It cannot by itself justify a literal where that only knows its binder
from that tail. This is a proof interface gap, not a language rejection. -/
theorem conservative_goal_drops_a_tail_only_where_binder509
    (label binder : Nat) (payload tail : Pattern)
    (nowhere : Roles.Term.occurrences binder (lower (normalize payload)) = 0) :
    ¬ ConservativeSmaller [.record label payload tail] [.var binder] := by
  intro accepted
  have occurs := ((CheckedRoles.checkCondition_exact _ _).mp accepted).2 binder
  change Roles.argsOccurrences binder (counted [.var binder]) ≤
    Roles.argsOccurrences binder (lowerArgs (normalizeArgs [.record label payload tail])) at occurs
  change (if binder = binder then 1 else 0) ≤
    Roles.Term.occurrences binder (lower (normalize payload)) at occurs
  rw [ite_eq_left rfl,nowhere] at occurs
  exact Nat.not_succ_le_zero 0 occurs


theorem old_general_node_needs_more_than_a_tail_only_where_binder509
    {s : I72.State} {q : I72.Request} (e : Event s q) (c : Clause)
    (inBody : c ∈ e.frame.decl.requirements) (label binder : Nat) (payload tail : Pattern)
    (authored : e.frame.decl.head = [.record label payload tail])
    (written : c.arguments = [.var binder])
    (nowhere : Roles.Term.occurrences binder (lower (normalize payload)) = 0) :
    ¬ GeneralNode e := by
  intro node
  have h := node.checked.conservative c inBody
  rw [authored,written] at h
  exact conservative_goal_drops_a_tail_only_where_binder509 label binder payload tail nowhere h

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
