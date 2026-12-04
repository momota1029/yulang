import Yulang.GeneralDeclarativeI65I74SurfaceA2I124TrialRowDispatch632

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option maxRecDepth 6500
set_option maxHeartbeats 950000
set_option linter.unusedSimpArgs false

def fixedTrialRowReader632 : List String → String → Option Row2 := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I124MultiDecoderTrial631" "parseRowTrial"

/-- The extra *lexical* scope required by the trial tokenizer is that
there is at least one head token and at least one ordinary where input.
For the fixed raw-source relation this follows from the written arities. -/
def TrialRowReady632 : Row2 → Prop
  | .impl d => d.heads ≠ [] ∧ ∀ w ∈ d.wheres,w.args ≠ []
  | _ => True

theorem fixed_trial_row_reader_steps632 (known : List String) (s : String) :
    fixedTrialRowReader632 known s = (do
      let h::ls := splitAll s "\n" | none
      if declaresMulti s then (parseRole2 h ls).map .role
      else if implOfRole s known then (parseImplTrial h ls).map .impl
      else (parseDecl629 s).map .legacy) := by
  rfl

theorem trial_role_block_exact632 (known : List String) (r : Role2)
    (lex : (Row2.role r).lex = true) :
    fixedTrialRowReader632 known (Row2.role r).emit = some (.role r) := by
  have ar := binary_lex_role632 r lex
  have yes := binary_dispatch_exact632 (.role r) lex
  have role := binary_role_ingress632 r ar.1 ar.2
  rw [fixed_trial_row_reader_steps632,trial_row_split_lines632 _ lex]
  simp only [trialRowLines632,yes,isBinaryRoleRow632,ite_true,role,Option.map_some]

theorem trial_legacy_block_exact632 (known : List String) (d : Decl629)
    (lex : (Row2.legacy d).lex = true)
    (split : ∀ i, d = .impl i → i.role ∉ known) :
    fixedTrialRowReader632 known (Row2.legacy d).emit = some (.legacy d) := by
  obtain ⟨head,tail,shape,_⟩ := trial_row_head_shapes632 (.legacy d)
  have old := declaration_roundtrip d lex
  have noNew := binary_dispatch_exact632 (.legacy d) lex
  have noImpl : implOfRole (Row2.legacy d).emit known = false := by
    cases d with
    | enum x y => exact old_nonimpl_dispatch632 _ lex (by intro i h; cases h) known
    | role r => exact old_nonimpl_dispatch632 _ lex (by intro i h; cases h) known
    | impl i =>
      rw [old_impl_dispatch_exact632 i lex]
      have h := split i rfl
      cases hd : known.contains i.role with
      | false => rfl
      | true => exact False.elim (h (List.contains_iff_mem.mp hd))
  have nn : declaresMulti d.emit = false := noNew
  have ni : implOfRole d.emit known = false := noImpl
  rw [fixed_trial_row_reader_steps632,trial_row_split_lines632 _ lex,shape]
  simp only [Row2.emit,nn,Bool.false_eq_true,ite_false,ni,old,Option.map_some]

theorem trial_impl_block_exact632 (known : List String) (d : Impl2)
    (lex : (Row2.impl d).lex = true) (roleKnown : d.role ∈ known)
    (ready : TrialRowReady632 (.impl d)) :
    fixedTrialRowReader632 known (Row2.impl d).emit = some (.impl d) := by
  have yes : implOfRole (Row2.impl d).emit known = true := by
    rw [new_impl_dispatch_exact632 d lex,List.contains_iff_mem]
    exact roleKnown
  have no := binary_dispatch_exact632 (.impl d) lex
  have row : parseImplTrial d.header (implBodyLines632 d) = some d := by
    have lx := lex
    simp only [Row2.lex,Bool.and_eq_true] at lx
    obtain ⟨⟨⟨⟨name,heads⟩,wheres⟩,outs⟩,body⟩ := lx
    apply fixed_trial_impl_exact632 d name heads ready.1 _ outs body
    intro w hw
    have lw := List.all_eq_true.mp wheres w hw
    simp only [Bool.and_eq_true] at lw
    exact parse_where_trial_written632 w lw.1.1 lw.1.2 (ready.2 w hw) lw.2
  rw [fixed_trial_row_reader_steps632,trial_row_split_lines632 _ lex]
  simp only [trialRowLines632,no,isBinaryRoleRow632,Bool.false_eq_true,ite_false,yes,ite_true,row,Option.map_some]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
