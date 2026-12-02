import Yulang.GeneralDeclarativeI65I74SurfaceLexicalFrontierActual592
import Yulang.GeneralDeclarativeI65I74SurfaceLinkErasureBoundary592
import Yulang.GeneralDeclarativeI65I74SurfaceLinkFieldCheck592

/-! Removing one genuine link or swapping its endpoint leaves independently
computed successful prefix and stage intact. It does not preserve the
exact link field, and supplies no counterexample to the real File gate. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Lexical592

open SurfaceA1Goal570.Positive S2 S2.S3

def seedTape : Tape := Emit574.emittedTape seedFile 10
def seedBinderLink : Link := ⟨6,.whereBinder,6⟩
def wrongSeedBinderLink : Link := ⟨6,.whereBinder,5⟩

def dropSeedBinder : Tape :=
  {seedTape with links := seedTape.links.filter fun e => decide (e ≠ seedBinderLink)}

def redirectSeedBinder : Tape :=
  {seedTape with links := seedTape.links.map fun e => if e = seedBinderLink then wrongSeedBinderLink else e}

theorem seed_binder_link_is_written_and_redirected_record_is_not :
    OriginalLink seedFile seedBinderLink ∧ ¬ OriginalLink seedFile wrongSeedBinderLink := by
  refine ⟨⟨seedImpl2,⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩,rfl,rfl,rfl,rfl⟩,?_⟩
  intro falseLink
  obtain ⟨_,_,_,_,_,endpoints⟩ := falseLink
  exact (by decide : (5 : Nat) ≠ 6) endpoints

theorem seed_binder_mutations_preserve_successful_lowering_but_fail_the_link_field_check :
    checkLinkField seedFile seedTape = true ∧
    checkLinkField seedFile dropSeedBinder = false ∧
    checkLinkField seedFile redirectSeedBinder = false ∧
    ∃ p s, Lower576.lower seedTape = some p ∧ Lower578.lower seedTape = some s ∧
      Lower576.lower dropSeedBinder = some p ∧ Lower578.lower dropSeedBinder = some s ∧
      Lower576.lower redirectSeedBinder = some p ∧ Lower578.lower redirectSeedBinder = some s ∧
      ¬ ExactTape seedFile 10 seedCall dropSeedBinder ∧
      ¬ ExactTape seedFile 10 seedCall redirectSeedBinder := by
  have auth : ExactTape seedFile 10 seedCall seedTape :=
    Emit574.executable_tape_has_every_original_field seed_scope seed_call
  have real := seed_binder_link_is_written_and_redirected_record_is_not
  have old := (auth.allLinks seedBinderLink).mpr real.1
  have missing : seedBinderLink ∉ dropSeedBinder.links := by
    intro hit
    exact (of_decide_eq_true (List.mem_filter.mp hit).2) rfl
  have added : wrongSeedBinderLink ∈ redirectSeedBinder.links := by
    exact List.mem_map.mpr ⟨seedBinderLink,old,by simp⟩
  have cut := losing_one_actual_link_preserves_both_lowerer_outputs_but_not_exact_source
    seedBinderLink old missing auth
  have wrong : ¬ ExactTape seedFile 10 seedCall redirectSeedBinder :=
    fun ex => real.2 ((ex.allLinks wrongSeedBinderLink).mp added)
  obtain ⟨p,s,pre,_,stage,_⟩ := Lower578.exact_lower_of_source seed_scope seed_call auth
  exact ⟨authentic_tape_passes_the_link_field_check auth,deleting_a_written_link_fails_the_link_check real.1 missing,
    supplying_a_nonwritten_link_fails_the_link_check added real.2,p,s,pre,stage,
    cut.1.trans pre,cut.2.1.trans stage,
    (prefix_does_not_read_link_field seedTape redirectSeedBinder.links).trans pre,
    (static_stage_does_not_read_link_field seedTape redirectSeedBinder.links).trans stage,
    cut.2.2,wrong⟩

end Lexical592
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
