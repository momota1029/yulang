import Yulang.GeneralDeclarativeI65I74SurfaceS1Positive573

set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.MethodRivals573
open SurfaceA1Goal570.Positive

def actualCall : Call := {seedCall with site := ⟨503,527⟩,item := ⟨⟨504,513⟩,seedCall.item.value⟩}
def fileWithTwoMethodRoles : File :=
  ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nrole Spare 'a:\n    our x.show_pack: () -> str\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].show_pack ()\n",seedFile.statements.take 9 ++ [
    ⟨⟨410,455⟩,.role "Spare" "a" "x" "show_pack" ⟨429,455⟩⟩,
    ⟨⟨457,489⟩,.recursive ⟨"loop","n",⟨475,489⟩,"next","loop","n"⟩⟩,
    ⟨⟨491,527⟩,.invocation actualCall⟩]⟩

theorem both_written_roles_are_in_scope_before_selection :
    SyntaxScope fileWithTwoMethodRoles ∧ CallAt fileWithTwoMethodRoles 11 actualCall ∧
       methodRoles fileWithTwoMethodRoles actualCall = [(5,"ShowPack"),(9,"Spare")] :=
  ⟨by decide +kernel,rfl,rfl⟩

/-- A positive exact source event need not come with a positive final
election. This is the frozen reference predicate, not a Rust diagnostic. -/
theorem the_reference_positive_selection_has_no_choice_here (e : Election) :
    ¬ Selects fileWithTwoMethodRoles actualCall e := by
  intro h
  change False at h
  exact h

theorem both_method_role_references_must_be_retained (t : Tape) (h : ExactTape fileWithTwoMethodRoles 11 actualCall t) :
    (⟨11,.methodRole,5⟩ : Link) ∈ t.links ∧ (⟨11,.methodRole,9⟩ : Link) ∈ t.links := by
  apply And.intro
  · apply (h.allLinks _).mpr
    exact ⟨actualCall,"ShowPack",rfl,"a","x",⟨213,239⟩,rfl⟩
  · apply (h.allLinks _).mpr
    exact ⟨actualCall,"Spare",rfl,"a","x",⟨429,455⟩,rfl⟩

theorem a_rival_method_source_reaches_the_frozen_goal (goal : SurfaceS1Goal573) :
    ∃ (emit : File → Nat → Option Tape) (t : Tape),
      emit fileWithTwoMethodRoles 11 = some t ∧ ExactTape fileWithTwoMethodRoles 11 actualCall t ∧
      (⟨11,.methodRole,5⟩ : Link) ∈ t.links ∧ (⟨11,.methodRole,9⟩ : Link) ∈ t.links := by
  obtain ⟨emit,claims⟩ := goal
  obtain ⟨t,r,e⟩ := claims _ _ _ both_written_roles_are_in_scope_before_selection.1
    both_written_roles_are_in_scope_before_selection.2.1
  exact ⟨emit,t,r,e,both_method_role_references_must_be_retained t e⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.MethodRivals573
