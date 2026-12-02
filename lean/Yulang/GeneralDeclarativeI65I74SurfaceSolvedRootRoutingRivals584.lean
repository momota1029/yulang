import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoutingActual584

/-! A real safe rival alongside the authored where branch. This fixes a
nontrivial input to the next theorem, not a future execution outcome. -/
set_option maxRecDepth 19000
set_option maxHeartbeats 16000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open SolvedWhere583

def mixedRivalCall : Call :=
  {recursiveRivalCall with site := ⟨516,537⟩, item := ⟨⟨517,523⟩,.recCall "loop" 0⟩}

def mixedRivalFile : File :=
  ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nimpl ShowPack (list 'b):\n    our xs.show_pack u = \"shadow\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [loop 0].show_pack ()\n",
    recursiveRivalFile.statements.take 9 ++ [
      ⟨⟨410,468⟩,.implementation
        ⟨"ShowPack",.list "b",none,"show_pack","xs","u",⟨⟨460,468⟩,"shadow"⟩⟩⟩,
      ⟨⟨470,502⟩,.recursive ⟨"loop","n",⟨488,502⟩,"next","loop","n"⟩⟩,
      ⟨⟨504,537⟩,.invocation mixedRivalCall⟩]⟩

theorem actual_where_parent_and_safe_rival_are_in_scope :
    SyntaxScope mixedRivalFile ∧ CallAt mixedRivalFile 11 mixedRivalCall ∧
      RootRole mixedRivalFile mixedRivalCall 5 "ShowPack" :=
  ⟨by decide +kernel,rfl,rfl⟩

theorem mixed_rival_actual_call_applies_the_entire_next_goal
    (target : SurfaceSolvedRootRoutingGoal584) :
    ∃ (route : Tape → Option Routing) (out : Routing),
      route (Emit574.emittedTape mixedRivalFile 11) = some out ∧ OutcomeFits out.outcome out.rows := by
  obtain ⟨sc,ca,root⟩ := actual_where_parent_and_safe_rival_are_in_scope
  let t := Emit574.emittedTape mixedRivalFile 11
  have ht := Emit574.executable_tape_has_every_original_field sc ca
  have op : mixedRivalCall.item.value = .recCall "loop" 0 := rfl
  obtain ⟨p,r,raw⟩ := every_in_scope_recursive_operand_yields_the_entire_written_payload sc ca ht op
  obtain ⟨route,all⟩ := target
  have et : Emit574.emit mixedRivalFile 11 = some t := rfl
  obtain ⟨_,_,_,_,out,got,_,_,_,_,_,_,_,_,fits⟩ :=
    all mixedRivalFile 11 mixedRivalCall t p r 5 "ShowPack" sc ca et root raw
  exact ⟨route,out,got,fits⟩

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
