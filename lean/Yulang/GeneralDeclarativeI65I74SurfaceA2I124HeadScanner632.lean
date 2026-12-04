import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiDecoderTrial631
import Lean.Elab.Tactic

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

open Lean Elab Tactic
set_option maxRecDepth 5000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

/-- A checked alias of the actual scanner in the pinned C631 trial.
The kernel checks the declared type; there is no reflection over toy
tokenizer results and no change to the imported definition. -/
def fixedTrialHeadScan632 : List Char → Nat → List Char → List String → Option (List String) := by
  run_tac
    let env ← getEnv
    let mut target : Option Name := none
    for (nm,_) in env.constants do
      let s := nm.toString
      if s.startsWith "_private.Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiDecoderTrial631." &&
         s.endsWith ".headTokensTrial" then target := some nm
    match target with
    | none => throwError "the pinned head scanner is missing"
    | some nm =>
      (← getMainGoal).assign (mkConst nm)
      replaceMainGoal []

theorem fixed_trial_scan_step632 (c : Char) (cs : List Char) (n : Nat)
    (word : List Char) (ws : List String) :
    fixedTrialHeadScan632 (c::cs) n word ws =
      if c = '(' then fixedTrialHeadScan632 cs (n+1) (c::word) ws
      else if c = ')' then
        if n = 0 then none else fixedTrialHeadScan632 cs (n-1) (c::word) ws
      else if c = ' ' && n = 0 then
        fixedTrialHeadScan632 cs n [] (String.ofList word.reverse::ws)
      else fixedTrialHeadScan632 cs n (c::word) ws := by
  rfl

theorem fixed_trial_scan_end632 (word : List Char) (ws : List String) :
    fixedTrialHeadScan632 [] 0 word ws = some ((String.ofList word.reverse::ws).reverse) := by
  rfl

/-- Ordinary text with no parenthesis is consumed without splitting at
positive depth; at depth zero that conclusion requires no spaces. -/
theorem trial_scan_straight632 (seg tail : List Char) (n : Nat) (word : List Char)
    (ws : List String) (lo : '(' ∉ seg) (hi : ')' ∉ seg) (sp : n ≠ 0 ∨ ' ' ∉ seg) :
    fixedTrialHeadScan632 (seg ++ tail) n word ws =
      fixedTrialHeadScan632 tail n (seg.reverse ++ word) ws := by
  induction seg generalizing word with
  | nil => rfl
  | cons c cs ih =>
    have noL : c ≠ '(' := fun e => lo (by simp [e])
    have noR : c ≠ ')' := fun e => hi (by simp [e])
    have ltail : '(' ∉ cs := fun h => lo (List.mem_cons_of_mem _ h)
    have rtail : ')' ∉ cs := fun h => hi (List.mem_cons_of_mem _ h)
    have stail : n ≠ 0 ∨ ' ' ∉ cs := sp.imp_right fun h e => h (List.mem_cons_of_mem _ e)
    have noSplit : (c = ' ' && n = 0) = false := by
      rcases sp with h | h
      · simp [h]
      · have k : c ≠ ' ' := fun e => h (by simp [e])
        simp [k]
    simp only [List.cons_append,fixed_trial_scan_step632,noL,noR,ite_false,noSplit,
      Bool.false_eq_true,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih _ ltail rtail stail

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
