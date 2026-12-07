import Yulang.I143RepeatedPartial680

namespace Yulang.I143.C680.RepeatedPartialAudit
open CommonEffectFormula (Formula)
open Core.PresenceGeneration (TyTerm)

private def exampleAtom : RepeatedPartial.Atom 2 Empty := ⟨0,1,by decide,.empty,.empty,.base .unit,.top⟩

private def candidate : Formula 1 (Empty ⊕ Fin 2) :=
  .core (.tyLe exampleAtom.sides.1 exampleAtom.sides.2)

private def sameAxis : TyTerm (Empty ⊕ Fin 2) :=
  AxesUpper.sourceSide (0 : Fin 2) 0 0 .empty .empty (.base .unit)

private def freeResult : TyTerm (Empty ⊕ Fin 2) :=
  AxesUpper.sourceSide (0 : Fin 2) 1 1 .empty .empty (.base .unit)

private def rowEscape : TyTerm (Empty ⊕ Fin 2) :=
  match exampleAtom.sides.1 with
  | .arrow a _ b out => .arrow a (.var (.inr 0)) b out
  | other => other

private def boundEscape : TyTerm (Empty ⊕ Fin 2) := .var (.inr 1)

def arity {α : Type} : Formula 1 α → Nat
  | .forallTypes n _ => n
  | _ => 0

theorem actual_shaped_atom_arity_reduced : arity (RepeatedPartial.rebuild 2 candidate) = 1 := by cbv

theorem repeated_result_kept : (RepeatedPartial.recognise sameAxis exampleAtom.sides.2).isNone = true := by cbv

theorem different_inner_axes_not_identified :
    (RepeatedPartial.recognise freeResult exampleAtom.sides.2).isNone = true := by cbv

theorem bound_escape_kept : (RepeatedPartial.recognise exampleAtom.sides.1 boundEscape).isNone = true := by cbv

theorem row_escape_kept : (RepeatedPartial.recognise rowEscape exampleAtom.sides.2).isNone = true := by cbv

end Yulang.I143.C680.RepeatedPartialAudit

#print axioms Yulang.I143.C680.RepeatedPartial.independent_lowering
#print axioms Yulang.I143.C680.RepeatedPartial.Atom.exact
#print axioms Yulang.I143.C680.RepeatedPartial.actual_repeated
#print axioms Yulang.I143.C680.RepeatedPartial.recognise_exact
#print axioms Yulang.I143.C680.RepeatedPartial.rebuild_exact
#print axioms Yulang.I143.C680.RepeatedPartialAudit.actual_shaped_atom_arity_reduced
#print axioms Yulang.I143.C680.RepeatedPartialAudit.repeated_result_kept
#print axioms Yulang.I143.C680.RepeatedPartialAudit.different_inner_axes_not_identified
#print axioms Yulang.I143.C680.RepeatedPartialAudit.bound_escape_kept
#print axioms Yulang.I143.C680.RepeatedPartialAudit.row_escape_kept
