import Yulang.GeneralDeclarativeI65I74SurfaceA2S5ReadSeat603
import Yulang.GeneralDeclarativeI65I74SurfaceA2S5CallIsolation603

/-! The typed declaration table is file-wide and can be reused as
data. The prepared constraint/observation context stays occurrence
specific; sharing a declaration does not share a return-path witness. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open S1 S1.File596

private theorem roster_preparation_is_the_actual_preparation
    {b : ByteArray} {q : Nat} {p : S4.Prepared} {ss : List Seat}
    (ran : rosterOriginal b q = some (p,ss)) : S4.prepareOriginal b q = some p := by
  unfold rosterOriginal at ran
  cases step : S4.prepareOriginal b q with
  | none => simp [step] at ran
  | some base =>
    cases read : atStmt base.origins.file q with
    | none => simp [step,read] at ran
    | some st =>
      cases st with
      | call c =>
        simp [step,read] at ran
        exact congrArg some ran.1
      | enum | role | impl | recursive => simp [step,read] at ran

private theorem prepared_rows_come_from_original_declarations
    {b : ByteArray} {q : Nat} {p : S4.Prepared}
    (run : S4.prepareOriginal b q = some p) : S3.lowerOriginal b = some p.declarations := by
  unfold S4.prepareOriginal at run
  cases file : S1.Frame597.recoverLexicalTransfer b with
  | none => simp [file] at run
  | some f =>
    cases dec : S3.lowerOriginal b with
    | none => simp [file,dec] at run
    | some rows =>
      cases sch : S4.lowerOriginal b q with
      | none => simp [file,dec,sch] at run
      | some scheme =>
        cases model : S4.solveAssignment scheme S4.bottomParams with
        | none => simp [file,dec,sch,model] at run
        | some m =>
          simp [file,dec,sch,model] at run
          subst p
          rfl

theorem distinct_call_preparations_in_same_file_share_one_exact_typed_table
    {b : ByteArray} {q q' : Nat} {p p' : S4.Prepared} {ss ss' : List Seat}
    (run : rosterOriginal b q = some (p,ss)) (run' : rosterOriginal b q' = some (p',ss')) :
    p.declarations = p'.declarations :=
  Option.some.inj ((prepared_rows_come_from_original_declarations
    (roster_preparation_is_the_actual_preparation run)).symm.trans
    (prepared_rows_come_from_original_declarations (roster_preparation_is_the_actual_preparation run')))

theorem same_method_original_calls_read_the_same_typed_seats_without_sharing_a_call
    {b : ByteArray} {f : File} {q q' : Nat} {c d : Call} {s : Seat}
    (auth : AuthoredFile b f) (here : CallAt f q c) (there : CallAt f q' d)
    (method : c.method = d.method) : readSeatOriginal b q s = readSeatOriginal b q' s := by
  obtain ⟨p,ss,run,_⟩ := unchanged_scoped_s5_original_list_roster_holds b f q c auth here
  obtain ⟨p',ss',run',_⟩ := unchanged_scoped_s5_original_list_roster_holds b f q' d auth there
  have same := original_known_list_calls_with_same_method_share_all_ordered_seats auth here there method
  have seats : ss = ss' := by simpa only [run,run',Option.map_some,Option.some.injEq] using same
  have rows := distinct_call_preparations_in_same_file_share_one_exact_typed_table run run'
  simp [readSeatOriginal,run,run',seats,rows]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
