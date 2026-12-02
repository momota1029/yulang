import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveInference583
import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveSolvedView583

/-! Independent written-field regression: change both real bytes and
the recursive statement without changing any offsets. The decoder must
read `tail` from the fresh computation, not a hard-coded `next` . -/
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
open Third575 Positive575

def tailFile : File :=
  ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nmy loop(n: int) = {tail: loop n}\n\nmy result = [loop 0].show_pack ()\n",
    thirdFile.statements.set 9 ⟨⟨410,442⟩,.recursive {writtenLoop with field := "tail"}⟩⟩

def tailComponent : ValueComponent := ⟨36,37,43,labelKey "tail"⟩

theorem real_tail_source_is_in_scope : SyntaxScope tailFile ∧ CallAt tailFile 10 thirdCall :=
  ⟨by decide +kernel,rfl⟩

theorem tail_uses_the_real_source_and_solver :
    inferWrittenRecursiveScheme (Emit574.emittedTape tailFile 10) =
      some (tailComponent,fromKnownCache tailComponent) := by
  obtain ⟨scope,call⟩ := real_tail_source_is_in_scope
  have exactTape := Emit574.executable_tape_has_every_original_field scope call
  have orig : Items576.itemOrigin tailFile 10 thirdCall = some (.earlierReturn 9 "loop" "n" 0) := by
    decide +kernel
  have src : lowerWrittenRecursiveComponent (Emit574.emittedTape tailFile 10) = some tailComponent := by
    unfold lowerWrittenRecursiveComponent
    rw [Coherence576.lower_exact_tape_read_formula exactTape,orig]
    rfl
  unfold inferWrittenRecursiveScheme
  rw [src]
  change (RegularSchemeInference.infer rowCheck tailComponent.graph originalEdges itemNode).bind
      (fun s => some (tailComponent,s)) = _
  rw [(actual_solver_gives_the_regular_principal_solution tailComponent).actualInference]
  rfl

theorem tail_does_not_reuse_the_original_next_edge :
    SolvedView583.graphOf (fromKnownCache tailComponent) itemNode =
      .structural (labelKey "tail") [retNode] ∧
    SolvedView583.graphOf (fromKnownCache tailComponent) itemNode ≠
      .structural (labelKey "next") [retNode] := by
  have used := SolvedView583.all_actual_solved_nodes_read_the_same_written_field tailComponent itemNode
  refine ⟨used,?_⟩
  intro bad
  exact (show labelKey "tail" ≠ labelKey "next" from by decide)
    (CommonRoleRegularGraph.Node.structural.inj (used.symm.trans bad)).1

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
