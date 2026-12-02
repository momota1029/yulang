import Yulang.GeneralDeclarativeI65I74SurfaceSolvedWhereExamples583
import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveInference583

/-! With two actual written literal clauses, each lexical parent must
stay distinct even when both source positions ask about one solved
payload. This is not a candidate tie-break or a role resolution result. -/
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace SolvedWhere583

open S3.NominalWhere579

def recursiveRivalCall : Call :=
  {twiceWhereCall with site := ⟨539,560⟩, item := ⟨⟨540,546⟩,.recCall "loop" 0⟩}

def recursiveRivalFile : File :=
  ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nimpl ShowPack (list 'b):\n    where 'b: ShowAtom\n    our xs.show_pack u = \"shadow\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [loop 0].show_pack ()\n",
    twiceWhereFile.statements.set 11 ⟨⟨527,560⟩,.invocation recursiveRivalCall⟩⟩

theorem both_real_where_parents_share_one_written_recursive_operand :
    SyntaxScope recursiveRivalFile ∧ CallAt recursiveRivalFile 11 recursiveRivalCall :=
  ⟨by decide +kernel,rfl⟩


theorem real_recursive_rivals_apply_the_entire_fixed_goal
    (goal : SurfaceSolvedWhereGoal583) :
    ∃ (scan : Tape → Option (ValueComponent × List Probe)) (a : ValueComponent) (xs : List Probe),
      scan (Emit574.emittedTape recursiveRivalFile 11) = some (a,xs) ∧
      read (Emit574.emittedTape recursiveRivalFile 11) = some (xs.map Probe.receipt) := by
  obtain ⟨scope,call⟩ := both_real_where_parents_share_one_written_recursive_operand
  let t := Emit574.emittedTape recursiveRivalFile 11
  have ht := Emit574.executable_tape_has_every_original_field scope call
  have operand : recursiveRivalCall.item.value = .recCall "loop" 0 := rfl
  obtain ⟨p,r,complete⟩ :=
    every_in_scope_recursive_operand_yields_the_entire_written_payload scope call ht operand
  obtain ⟨scan,total⟩ := goal
  have emitted : Emit574.emit recursiveRivalFile 11 = some t := rfl
  obtain ⟨a,s,xs,result,_,_,_,_,_,_,receipts,_⟩ :=
    total recursiveRivalFile 11 recursiveRivalCall t p r scope call emitted complete
  exact ⟨scan,a,xs,result,receipts⟩

end SolvedWhere583
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
