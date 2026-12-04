import Yulang.GeneralDeclarativeI65I74SurfaceA2I124HeadTokenPartition632
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124RawWhereIngress632

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

open Lean Elab Tactic
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6500
set_option maxHeartbeats 800000

/-- Select an exact private source implementation from a pinned imported
module by its qualified name and let the kernel check its type. This
bridge is needed only because the trial did not export the scanner
subroutines separately. -/
elab "exactPinnedI124632 " moduleLeaf:str suffix:str : tactic => do
  let env ← getEnv
  let mut target : Option Name := none
  let prefixName := "_private.Yulang." ++ moduleLeaf.getString ++ "."
  for (nm,_) in env.constants do
    let name := nm.toString
    if name.startsWith prefixName && name.endsWith ("." ++ suffix.getString) then
      if target.isSome then throwError m!"duplicate pinned constant {suffix.getString}"
      target := some nm
  match target with
  | none => throwError m!"missing pinned constant {suffix.getString}"
  | some nm =>
    (← getMainGoal).assign (mkConst nm)
    replaceMainGoal []

def fixedTrialHeadReader632 : String → Option (List Pat) := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I124MultiDecoderTrial631" "parseHeadsTrial"

def fixedTrialBodyReader632 : String → Option (String × Body) := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I124MultiDecoderTrial631" "parseBodyTrial"

theorem fixed_trial_head_reader_steps632 (s : String) :
    fixedTrialHeadReader632 s =
      (fixedTrialHeadScan632 s.toList 0 [] [] >>= List.mapM readFirstFieldTrial) := by
  rfl

private theorem parsed_patterns632 (xs : List Pat) (lex : xs.all Pat.lex = true) :
    (xs.map Pat.emit).mapM readFirstFieldTrial = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ⟨lx,ls⟩ : x.lex = true ∧ xs.all Pat.lex = true := by simpa using lex
    simp [List.mapM_cons,first_field_trial_roundtrips_every_lexical_pattern _ lx,ih ls]

/-- Actual trial head parsing preserves every lexical head and its order.
The proof is about the imported trial implementation, not a test list. -/
theorem fixed_trial_heads_exact632 (ps : List Pat) (lex : ps.all Pat.lex = true) (ne : ps ≠ []) :
    fixedTrialHeadReader632 (String.intercalate " " (ps.map Pat.emit)) = some ps := by
  rw [fixed_trial_head_reader_steps632,trial_head_order632 ps lex ne []]
  simpa using parsed_patterns632 ps lex

private theorem exact_trial_body_parser_equation632 (s : String) :
    fixedTrialBodyReader632 s = (do
      let (n,b) ← splitFirst (← unframe s "    our x." "") " y = "
      return (← ident n,← parseBody b)) := by
  rfl

theorem fixed_trial_body_exact632 (p : String × Body) (lex : bodyFieldLex p = true) :
    fixedTrialBodyReader632 (multiBodyLine p) = some p := by
  obtain ⟨n,b⟩ := p
  have ⟨hn,bl⟩ : identifier n = true ∧ bodyLex b = true := by simpa [bodyFieldLex] using lex
  have bb : b.lexical623 = true := by
    cases b with
    | string s => exact bl
    | ctor a t => exact bl
  let suffix := n ++ " y = " ++ b.emit
  have text : multiBodyLine (n,b) = "    our x." ++ suffix := by
    simp [multiBodyLine,suffix,String.append_assoc]
  have token := splitFirst_after_clean_token623 ' ' ['y',' ','=',' '] n b.emit " y = " rfl
    (identifier_avoids623 hn ' ' (by decide))
  rw [text,exact_trial_body_parser_equation632]
  simp only [unframe_only_prefix623,Option.bind_eq_bind,Option.bind_some,
    show splitFirst suffix " y = " = some (n,b.emit) from token,ident,hn,ite_true,
    body_emit_roundtrip623 b bb,Option.pure_def]

theorem fixed_ordinary_output_exact632 :
    ∀ x : String × Rhs629, outLex x = true → parseOut (outLine x) = some x := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Ingress629" "out_parses"

theorem fixed_role_associated_type_exact632 :
    ∀ x : String × Option String, (identifier x.1 && x.2.elim true identifier) = true →
      I122.parseRoleAssoc (typeLine x) = some x := by
  exactPinnedI124632 "GeneralDeclarativeI65I74SurfaceA2I123Ingress629" "type_parses"

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
