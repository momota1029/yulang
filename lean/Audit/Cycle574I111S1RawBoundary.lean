import Yulang.GeneralDeclarativeI65I74SurfaceS1Emitter574
import Yulang.GeneralDeclarativeI65I74SurfaceA1Positive570

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574
open SurfaceA1Goal570.Positive

/-- An alleged interpolation name not written as an input binder.
This only distinguishes raw syntax/selection from actual typing. -/
def rawZImpl : Impl := {seedImpl2 with rhs := ⟨⟨313,319⟩,"%{z}"⟩}
def rawZFile : File :=
  ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"%{z}\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].show_pack ()\n",
    seedFile.statements.take 6 ++ [⟨⟨240,319⟩,.implementation rawZImpl⟩] ++
      seedFile.statements.drop 7⟩

theorem raw_z_does_not_come_from_a_written_member_binder :
    rawZImpl.receiverBinder ≠ "z" ∧ rawZImpl.argumentBinder ≠ "z" := by decide

theorem same_span_raw_z_fulfills_every_old_final_antecedent :
    SyntaxScope rawZFile ∧ CallAt rawZFile 10 seedCall ∧
      SelectsDictionary rawZFile seedCall seedDictionary := by
  refine ⟨by decide +kernel,rfl,seedElection,?_,6,rawZImpl,rfl,?_⟩
  · exact seed_independent_selection
  · exact ⟨3,seedImpl0,rfl,rfl⟩

theorem exact_raw_tape_keeps_z_not_a_checked_interpolation :
    let t := emittedTape rawZFile 10
    let p := childRow rawZFile 6 (.memberQuoted "%{z}") ⟨313,319⟩
    ExactTape rawZFile 10 seedCall t ∧ p ∈ t.children ∧
    p.raw.bytes = (quoted "%{z}").toUTF8.data.toList := by
  dsimp only
  have ok : ExactTape rawZFile 10 seedCall (emittedTape rawZFile 10) :=
    executable_tape_has_every_original_field same_span_raw_z_fulfills_every_old_final_antecedent.1
      same_span_raw_z_fulfills_every_old_final_antecedent.2.1
  refine ⟨ok,(ok.childrenExact _).2 ?_,by decide +kernel⟩
  exact ⟨⟨⟨⟨240,319⟩,.implementation rawZImpl⟩,rfl,rfl,rfl⟩,rfl⟩

#print axioms raw_z_does_not_come_from_a_written_member_binder
#print axioms same_span_raw_z_fulfills_every_old_final_antecedent
#print axioms exact_raw_tape_keeps_z_not_a_checked_interpolation

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574
