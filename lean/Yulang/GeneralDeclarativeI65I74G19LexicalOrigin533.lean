import Yulang.GeneralDeclarativeI65I74G19OriginalClass533

set_option backward.isDefEq.respectTransparency false
namespace Yulang.MergedChild533
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeI65.I72 (FullState)
open GeneralDeclarations (Clause)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeSourceEmission322 (exact_at source_var)

theorem actual_where_binder_supplies_the_whole_original_capture533
    {pre q} (c : OriginalClass533 pre q) (i : WhereAt533 c.frame)
    (clause : Clause) (literal : c.frame.decl.requirements[i.val]? = some clause)
    (j : Nat) {p : Pattern} {name : Nat} (arg : clause.arguments[j]? = some p)
    (same : normalize p = .var name) :
    (originalKid533 c.frame i).demand.arguments[j]? = some (c.frame.names.input name) := by
  rw [written_original_clause_supplies_its_physical_member533 c i clause literal]
  have capture := exact_at c.frame.names (c.frame.placement.compound clause) 0 clause.arguments j arg
  change (GeneralDeclarativeSourceEmission322.inputs c.frame.names
    (c.frame.placement.compound clause) 0 clause.arguments)[j]? = _
  rw [capture,source_var _ _ _ same]

/-- The certificate is not an arbitrary centre guess, model equality
after merge, or an equality of lower and upper endpoints. It uses the
actual written lexical variable at the original clause and input slots. -/
def LexicallyGrounded533 {pre q} (c : OriginalClass533 pre q) (i : WhereAt533 c.frame) : Prop :=
  ∀ j : Fin (originalKid533 c.frame i).demand.arguments.length,
    ∃ clause : Clause, ∃ p : Pattern, ∃ name : Nat,
      c.frame.decl.requirements[i.val]? = some clause ∧
      clause.arguments[j.val]? = some p ∧ normalize p = .var name ∧
      (c.view i).inputOrigin j = some (.source (c.frame.names.input name).center)

theorem lexical_ground_is_the_inherited_original_center_not_merely_the_endpoint533
    {pre q} (c : OriginalClass533 pre q) (i : WhereAt533 c.frame)
    (ground : LexicallyGrounded533 c i)
    (j : Fin (originalKid533 c.frame i).demand.arguments.length) :
    (c.view i).inputOrigin j = some (.source (originalKid533 c.frame i).demand.arguments[j].center) := by
  obtain ⟨clause,p,name,atClause,arg,word,origin⟩ := ground j
  have eq := actual_where_binder_supplies_the_whole_original_capture533 c i clause atClause j.val arg word
  rw [List.getElem?_eq_getElem j.isLt] at eq
  exact origin.trans (congrArg (fun cap : GeneralDeclarativeWhere319.Capture => some (GeneralNominalRecursiveInspection.Origin.source cap.center))
    (Option.some.inj eq).symm)

end Yulang.MergedChild533
