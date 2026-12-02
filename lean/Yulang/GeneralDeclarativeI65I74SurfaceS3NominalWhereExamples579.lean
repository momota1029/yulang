import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereRead579
import Yulang.GeneralDeclarativeI65I74SurfaceS3Replay578

set_option maxHeartbeats 18000000
set_option maxRecDepth 24000

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
open SurfaceA1Goal570.Positive Seed577 Third575 MethodRivals573

def readAtSource (f : File) (q : Nat) (c : Call) : Option (List Receipt) := do
  let a ← Items576.itemOrigin f q c
  let rows ← Registry578.rowsOf f
  let p := Lower576.fromOrigin f q c a
  atStages p (Shell578.stage f q c p rows)

theorem read_emitted_tape_formula {f : File} {q : Nat} {c : Call}
    (sc : SyntaxScope f) (hc : CallAt f q c) :
    read (Emit574.emittedTape f q) = readAtSource f q c := by
  have ht := Emit574.executable_tape_has_every_original_field sc hc
  have hs := Replay578.actual_tape_computation_formula f q c sc hc
  change Lower578.lower (Emit574.emittedTape f q) = _ at hs
  obtain ⟨a,hit,_⟩ := Items576.itemOrigin_exact sc hc
  simp [read,readAtSource,Coherence576.lower_exact_tape_read_formula ht,
    Replay578.afterOriginalRead,hs,hit]
  cases Registry578.rowsOf f <;> rfl

def seedReceipt : Receipt := ⟨originalWhere,key 5,0,0,0,42,43,[10,0]⟩

theorem seed_receipt_is_written :
    Original seedFile 10 seedCall seedReceipt := by
  refine ⟨(actual_where_seeds _).mp List.mem_cons_self,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨seedImpl2,5,rfl,⟨"a","x",⟨213,239⟩,rfl⟩,rfl,rfl⟩

theorem seed_read_has_the_actual_nominal_receipt :
    read (Emit574.emittedTape seedFile 10) = some [seedReceipt] := by
  rw [read_emitted_tape_formula seed_scope seed_call]
  decide +kernel

theorem three_original_sources_erase_no_pending_where :
    read (Emit574.emittedTape seedFile 10) = some [seedReceipt] ∧
    read (Emit574.emittedTape captureFile 10) = some [] ∧
    read (Emit574.emittedTape thirdFile 10) = some [seedReceipt] := by
  refine ⟨seed_read_has_the_actual_nominal_receipt,?_,?_⟩
  · rw [read_emitted_tape_formula capture_scope capture_call]
    decide +kernel
  · rw [read_emitted_tape_formula third_has_actual_syntax_and_call.1 third_has_actual_syntax_and_call.2]
    decide +kernel

/-- Simultaneous, genuinely positive actual input for the fixed goal.
This uses the entire source-syntax premise, not a hand-built packet
or a supplied set of elected candidates. -/
theorem seed_applies_the_entire_fixed_goal (target : SurfaceNominalWhereGoal579) :
    ∃ (lower : Tape → Option (List Receipt)) (t : Tape) (xs : List Receipt),
      (∀ f q c, SyntaxScope f → CallAt f q c →
        ∃ t' ys, Emit574.emit f q = some t' ∧ ExactTape f q c t' ∧ lower t' = some ys ∧
          ∀ x, x ∈ ys ↔ Original f q c x) ∧
      Emit574.emit seedFile 10 = some t ∧ ExactTape seedFile 10 seedCall t ∧
      lower t = some xs ∧ seedReceipt ∈ xs := by
  obtain ⟨lower,all⟩ := target
  obtain ⟨t,xs,eq,exactTape,built,characterize⟩ := all _ _ _ seed_scope seed_call
  exact ⟨lower,t,xs,all,eq,exactTape,built,(characterize _).mpr seed_receipt_is_written⟩

/-- The old problem's unique root recovery has not been smuggled into
the input of the new, purely lexical receipt. -/
theorem method_ambiguity_does_not_erase_the_written_where :
    read (Emit574.emittedTape fileWithTwoMethodRoles 11) =
      some [{seedReceipt with receiverSlot := 46, pointSlot := 47, childPath := [11,0]}] := by
  rw [read_emitted_tape_formula both_written_roles_are_in_scope_before_selection.1
    both_written_roles_are_in_scope_before_selection.2.1]
  decide +kernel

def twiceWhereCall : Call :=
  ⟨"result","show_pack",⟨539,563⟩,⟨⟨540,549⟩,.variant "seed" "one"⟩⟩

/-- Two parent implementations with the same written nominal shape and
the same child occurrence path still yield two distinct source receipts. -/
def twiceWhereFile : File :=
  ⟨"enum seed = one\nenum stone = pebble\n\nrole ShowAtom 'a:\n    our x.show_atom: () -> str\nimpl ShowAtom seed:\n    our x.show_atom u = \"seed\"\nimpl ShowAtom stone:\n    our x.show_atom u = \"stone\"\n\nrole ShowPack 'a:\n    our x.show_pack: () -> str\nimpl ShowPack (list 'a):\n    where 'a: ShowAtom\n    our xs.show_pack u = \"pack\"\n\nrole Keep 'a:\n    our x.keep: () -> str\nimpl Keep (list 'a):\n    our xs.keep u = \"kept\"\n\nimpl ShowPack (list 'b):\n    where 'b: ShowAtom\n    our xs.show_pack u = \"shadow\"\n\nmy loop(n: int) = {next: loop n}\n\nmy result = [seed::one].show_pack ()\n",seedFile.statements.take 9 ++ [
    ⟨⟨410,491⟩,.implementation
      ⟨"ShowPack",.list "b",some ⟨⟨439,457⟩,⟨"b","ShowAtom"⟩⟩,
        "show_pack","xs","u",⟨⟨483,491⟩,"shadow"⟩⟩⟩,
    ⟨⟨493,525⟩,.recursive ⟨"loop","n",⟨511,525⟩,"next","loop","n"⟩⟩,
    ⟨⟨527,563⟩,.invocation twiceWhereCall⟩]⟩


def firstRival : Receipt :=
  {seedReceipt with receiverSlot := 46, pointSlot := 47, childPath := [11,0]}

def secondRival : Receipt :=
  {firstRival with parent := ⟨4,9,⟨439,457⟩,2,key 9⟩}

theorem twice_where_is_a_real_in_scope_input :
    SyntaxScope twiceWhereFile ∧ CallAt twiceWhereFile 11 twiceWhereCall := by
  exact ⟨by decide +kernel,rfl⟩

theorem both_original_rivals_satisfy_the_relation :
    Original twiceWhereFile 11 twiceWhereCall firstRival ∧
      Original twiceWhereFile 11 twiceWhereCall secondRival := by
  constructor
  · refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨seedImpl2,⟨⟨269,287⟩,⟨"a","ShowAtom"⟩⟩,rfl,rfl,rfl,
        ⟨"show_atom","a","x",⟨59,85⟩,rfl⟩,rfl,rfl⟩
    · exact ⟨seedImpl2,5,rfl,⟨"a","x",⟨213,239⟩,rfl⟩,rfl,rfl⟩
  · let i : Impl := ⟨"ShowPack",.list "b",some ⟨⟨439,457⟩,⟨"b","ShowAtom"⟩⟩,
        "show_pack","xs","u",⟨⟨483,491⟩,"shadow"⟩⟩
    refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨i,⟨⟨439,457⟩,⟨"b","ShowAtom"⟩⟩,rfl,rfl,rfl,
        ⟨"show_atom","a","x",⟨59,85⟩,rfl⟩,rfl,rfl⟩
    · exact ⟨i,5,rfl,⟨"a","x",⟨213,239⟩,rfl⟩,rfl,rfl⟩

theorem same_child_path_retains_both_original_parent_ordinals :
    read (Emit574.emittedTape twiceWhereFile 11) = some [firstRival,secondRival] ∧
      firstRival.childPath = secondRival.childPath ∧
      firstRival.parent.registryOrdinal ≠ secondRival.parent.registryOrdinal := by
  refine ⟨?_,rfl,by decide⟩
  rw [read_emitted_tape_formula twice_where_is_a_real_in_scope_input.1
    twice_where_is_a_real_in_scope_input.2]
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579
