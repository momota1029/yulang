import Yulang.I146FinalReadbackControlsC699

/-! The completed eight regressions do not justify freezing an exterior.
The ordinary source with a record-valued conditional still typechecks,
but its actual condition demands a Boolean from a symbolic formal and
the present common internal candidate has no result for it. -/
namespace Yulang.I146.C699.Local.ClosedHigher

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding Expr)
open Yulang.I142.C677 (Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I145.C696.Controls (recordChoice)
open Yulang.I145.C697.Arrow (fnValue)
open Yulang.I145.C697.Emitter.Data (branch_minimum)
open Yulang.I146.C699.Local.GroundScope (record_code_min)
open Yulang.I144.C690.LetComposition (Minimum)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.I143.C679.PurePairLet (mono_var)
open Common (rowEmpty rowJoin)

def condition : Computation := (.base .bool,rowEmpty)
def yesRecord : Computation := (Common.record 7 (.base .bool) .exactEmpty,rowJoin rowEmpty rowEmpty)
def emptyRecordValue : Computation := (.exactEmpty,rowEmpty)
def recordChoiceBody : Computation :=
  (.union yesRecord.1 emptyRecordValue.1,rowJoin condition.2 (rowJoin yesRecord.2 emptyRecordValue.2))

theorem record_choice_typed :
    Declarative recordChoice (fnValue condition recordChoiceBody rowEmpty) := by
  change Typing [] [] (.lam (.branch (.var 0) (.record 7 (.lit .bool) .emptyRecord) .emptyRecord))
    (fnValue condition recordChoiceBody rowEmpty)
  let Γ : List (Binding 1) := [.mono condition]
  have noFields : Minimum [] Γ (.emptyRecord : Expr 1) emptyRecordValue :=
    fun out => Typing.emptyRecord_iff _ _ _
  have value : Minimum [] Γ (.lit .bool : Expr 1) condition :=
    fun out => Typing.lit_iff _ _ _ _
  have yes : Minimum [] Γ (.record 7 (.lit .bool) .emptyRecord) yesRecord :=
    record_code_min 7 value noFields Common.exactEmpty_below_width
  have conditionMinimum : Minimum [] Γ (.var 0) condition :=
    fun _ => mono_var (i := 0) (v := condition) rfl
  have choice := branch_minimum [] Γ _ _ _ condition _ _ conditionMinimum
    (Common.subtype_refl _) yes noFields recordChoiceBody
  exact .lam (a := condition) (b := recordChoiceBody) (choice.mpr (comp_refl _)) (comp_refl _)

theorem record_choice_is_still_a_concrete_coverage_gap :
    Yulang.I145.C696.Structural.CandidateF (Program.ground (n := 1) recordChoice) ∧
      (∃ out, Declarative recordChoice out) ∧
      unifiedDisplay (Program.ground (n := 1) recordChoice) = none :=
  ⟨by decide +kernel,⟨_,record_choice_typed⟩,rfl⟩

end Yulang.I146.C699.Local.ClosedHigher
