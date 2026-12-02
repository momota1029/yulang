import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereOperand579
import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereExamples579

/-! A second full source input contrasts the actual enum owner and
raw constructor without changing the literal parent where. -/
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
open SurfaceA1Goal570.Positive

def stoneCall : Call := ⟨"result","show_pack",⟨456,484⟩,⟨⟨457,470⟩,.variant "stone" "pebble"⟩⟩

def stoneFile : File :=
  ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [stone::pebble].show_pack ()\n",
    seedFile.statements.take 10 ++ [⟨⟨444,484⟩,.invocation stoneCall⟩]⟩

theorem stone_is_actual_in_scope : SyntaxScope stoneFile ∧ CallAt stoneFile 10 stoneCall :=
  ⟨by decide +kernel,rfl⟩

theorem second_written_enum_changes_value_not_parent :
    read (Emit574.emittedTape stoneFile 10) = some [seedReceipt] ∧
      (Lower576.lower (Emit574.emittedTape stoneFile 10)).bind readEnumOperand =
          some ⟨1,43,1,key 1⟩ := by
  have sc := stone_is_actual_in_scope.1
  have co := stone_is_actual_in_scope.2
  constructor
  · rw [read_emitted_tape_formula sc co]
    decide +kernel
  · have ht := Emit574.executable_tape_has_every_original_field sc co
    have hi : Items576.itemOrigin stoneFile 10 stoneCall = some (.writtenEnum 1 "stone" "pebble") := by
      decide +kernel
    rw [Coherence576.lower_exact_tape_read_formula ht,hi]
    have found : WrittenItem stoneFile 10 stoneCall (.writtenEnum 1 "stone" "pebble") :=
      ⟨rfl,rfl,rfl,Items576.enum_source_item (show EnumAt stoneFile 1 "stone" "pebble" from rfl)⟩
    exact written_enum_operand_is_read_from_original_lowering sc found

theorem enum_operand_rejects_a_different_constructor_at_the_same_raw_slot :
    let p := {Seed577.typedPrefix with equations :=
      [RootRow 10,NamedItemRow 10 1,NamedItemRow 10 0]}
    readEnumOperand p = none := rfl

theorem enum_operand_rejects_the_correct_constructor_at_the_wrong_value_slot :
    let p := {Seed577.typedPrefix with equations :=
      [RootRow 10,⟨44,.nominal (key 0) []⟩,NamedItemRow 10 0]}
    readEnumOperand p = none := rfl

def stoneElection : Election := ⟨2,some 1⟩
def stoneDictionary : CommonRoleOutermostResolver.Dictionary := .node (key 6) [.node (key 4) []]

/-- Only the independently defined source relation is evaluated here.
No S4 resolver output or check=true is presented. -/
theorem the_independent_reference_has_a_different_stone_child :
    SelectsDictionary stoneFile stoneCall stoneDictionary ∧ stoneDictionary ≠ seedDictionary := by
  have selects : Selects stoneFile stoneCall stoneElection := by decide +kernel
  refine ⟨⟨stoneElection,selects,6,seedImpl2,rfl,4,seedImpl1,rfl,rfl⟩,?_⟩
  intro h
  have child := congrArg (fun d : CommonRoleOutermostResolver.Dictionary =>
    match d with
    | .node _ (.node k _ :: _) => k
    | _ => 0) h
  change 20 = 19 at child
  omega

#print axioms stone_is_actual_in_scope
#print axioms second_written_enum_changes_value_not_parent
#print axioms the_independent_reference_has_a_different_stone_child
#print axioms enum_operand_rejects_a_different_constructor_at_the_same_raw_slot
#print axioms enum_operand_rejects_the_correct_constructor_at_the_wrong_value_slot

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
