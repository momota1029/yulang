import Yulang.GeneralDeclarativeI65I74GD1Positive558

namespace Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557
open GeneralDeclarationPatterns
open GeneralDeclarations (Declaration)
open GeneralSourceMetadataBundle291 (SourceBundle)
open GeneralSourceMetadataRoles291 (RoleRow)

private def namedRole : RoleRow := ⟨201,1,[],by intro _ _ h; cases h⟩

private def goodDecl : Declaration :=
  ⟨10,201,[.app 20 [.app 20 [.var 7]]],
    [⟨3,201,[.app 20 [.var 7]],[]⟩,⟨4,201,[.var 7],[]⟩],[],[]⟩

private def sameIdDifferentDecl : Declaration :=
  {goodDecl with head := [.app 20 [.app 20 [.app 20 [.var 7]]]]}

private def badArityDecl : Declaration :=
  ⟨12,201,[.app 20 []],[],[],[]⟩

private def badScopeDecl : Declaration :=
  {goodDecl with id := 13, requirements := [⟨3,201,[.var 8],[]⟩]}

private def lateDecl : Declaration :=
  ⟨14,201,[.join (.variant 3 (.var 0)) (.variant 3 (.app 99 []))],
    [⟨5,201,[.variant 3 (.app 99 [])],[]⟩],[],[]⟩

private def sourceFixture : SourceBundle :=
  let t : GeneralSourceMetadataRows291.Source :=
    ⟨.identityEmptyLayout,[⟨20,some ⟨[.type],20⟩,.unclassified⟩]⟩
  ⟨t,t,⟨0,[namedRole]⟩,[goodDecl,sameIdDifferentDecl,badArityDecl,badScopeDecl,lateDecl]⟩

example : verifyPositive558 sourceFixture goodDecl ⟨0,[7],[0,1]⟩ = true := by decide
example : verifyPositive558 sourceFixture goodDecl ⟨0,[],[0,1]⟩ = false := by decide
example : verifyPositive558 sourceFixture goodDecl ⟨0,[7,7],[0,1]⟩ = false := by decide
example : verifyPositive558 sourceFixture goodDecl ⟨0,[7],[1,0]⟩ = false := by decide
example : verifyPositive558 sourceFixture goodDecl ⟨0,[7],[0]⟩ = false := by decide
example : verifyPositive558 sourceFixture sameIdDifferentDecl ⟨0,[7],[0,1]⟩ = false := by decide
example : verifyPositive558 sourceFixture sameIdDifferentDecl ⟨1,[7],[0,1]⟩ = true := by decide
example : checkNamedTypeConstructor558 sourceFixture 67 = false := by decide
example : checkRawFiniteShell558 sourceFixture badArityDecl = true := by decide
example : verifyPositive558 sourceFixture badArityDecl ⟨2,[],[]⟩ = false := by decide
example : checkRawFiniteShell558 sourceFixture badScopeDecl = true := by decide
example : verifyPositive558 sourceFixture badScopeDecl ⟨3,[7,8],[0]⟩ = false := by decide

private def genuineLateCapture : BadCaptureWire := ⟨4,0,[(0,.app 99 [])]⟩

#guard checkWrittenDeclarationDescent558 lateDecl
example : checkRawFiniteShell558 sourceFixture lateDecl = false := by decide
example : verifyBadCapture558 sourceFixture lateDecl genuineLateCapture = true := by decide
example : verifyBadCapture558 sourceFixture lateDecl ⟨4,1,[(0,.app 99 [])]⟩ = false := by decide
example : verifyBadCapture558 sourceFixture lateDecl ⟨0,0,[(0,.app 99 [])]⟩ = false := by decide
example : verifyBadCapture558 sourceFixture lateDecl ⟨4,0,[]⟩ = false := by decide
#guard !verifyBadCapture558 sourceFixture lateDecl ⟨4,0,[(0,.app 98 [])]⟩
example : verifyBadCapture558 sourceFixture goodDecl ⟨0,0,[(7,.app 99 [])]⟩ = false := by decide

#print axioms verify_bad_capture_exact558
#print axioms original_bad_capture_refutes_ready558
#print axioms verify_bad_capture_section558
#print axioms occurrence_after_subst_term558
#print axioms occurrence_after_subst_args558
#print axioms written_count_term_after_capture558
#print axioms written_count_args_after_capture558
#print axioms smaller_stable_on_written_type_args558
#print axioms written_type_descent_check_exact558
#print axioms named_type_constructor_exact558
#print axioms named_output_free_role_exact558
#print axioms written_type_pattern_exact558
#print axioms written_type_args_exact558
#print axioms raw_finite_shell_exact558
#print axioms original_positive_wire_exact558
#print axioms output_free_signature_exact558
#print axioms output_free_lexical_exact558
#print axioms check_plain_pattern_arity_exact558
#print axioms check_plain_args_arity_exact558
#print axioms output_free_body_arities_exact558
#print axioms written_declaration_descent_exact558
#print axioms verify_positive_exact558
#print axioms verify_positive_complete558
#print axioms fixed_GD1_goal_holds558

end Yulang.GeneralDeclarativeI65.I72.GD1FixedGoal557
