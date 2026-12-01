import Yulang.GeneralDeclarativeI65I74G15WhereAt529

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529

open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400)
open GeneralDeclarations (Clause Declaration)
open CommonRoleOutermostResolver (Tree)

/-- Neither values inferred during resolution nor an unrelated change
of the source state affects the emitter once the original lexical
requirements, original address and exact lexical demands agree. -/
theorem G15_literal_emission_depends_only_on_original_address_and_the_actual_clause_demands529
    {s t : GeneralDeclarativeI65.State} {q r : Request}
    (a : AuthoredBodyFrame393 s q) (b : AuthoredBodyFrame393 t r)
    (atRoot : q.occurrence = r.occurrence) (atDecl : a.ordinal = b.ordinal)
    (decl : a.decl = b.decl)
    (lexical : ∀ (i : Nat) (c : Clause), a.decl.requirements[i]? = some c →
      (a.whereFor c).demand = (b.whereFor c).demand) :
    originalClauseTape529 a = originalClauseTape529 b := by
  apply List.ext_getElem?
  intro i
  rw [clause_tape_uses_the_exact_literal_clause_at_each_physical_ordinal529,
    clause_tape_uses_the_exact_literal_clause_at_each_physical_ordinal529]
  unfold readOriginalClause529
  have same := congrArg Declaration.requirements decl
  rw [←same]
  cases pos : a.decl.requirements[i]? with
  | none => rfl
  | some c =>
    change some (wireOfOriginalClause529 a i c) = some (wireOfOriginalClause529 b i c)
    unfold wireOfOriginalClause529
    rw [lexical i c pos,atRoot,atDecl]

theorem same_original_lexical_diagnoses_are_invariant_under_unrelated_state_changes529
    {s t : GeneralDeclarativeI65.State} {q r : Request}
    (a : AuthoredBodyFrame393 s q) (b : AuthoredBodyFrame393 t r)
    (atRoot : q.occurrence = r.occurrence) (atDecl : a.ordinal = b.ordinal)
    (decl : a.decl = b.decl)
    (lexical : ∀ (i : Nat) (c : Clause), a.decl.requirements[i]? = some c →
      (a.whereFor c).demand = (b.whereFor c).demand)
    (trees : List Tree) : makeWhereReport529 a trees = makeWhereReport529 b trees := by
  have tape := G15_literal_emission_depends_only_on_original_address_and_the_actual_clause_demands529
    a b atRoot atDecl decl lexical
  have id := congrArg Declaration.id decl
  unfold makeWhereReport529
  rw [tape,id]

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529
