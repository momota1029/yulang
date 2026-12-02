import Yulang.GeneralDeclarativeI65I74SurfaceEnumStageWireFields587
import Yulang.GeneralDeclarativeI65I74SurfaceEnumRootRosterPremise586

/-! Actual nonempty supply of the selected parent and literal leaf,
before the new raw File-level checker is closed. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586
open SurfaceA1Goal570.Positive
open RawHandoff578 (atWrittenRoot)

theorem actual_seed_stage_supplies_original_selected_body_and_marks :
    ∃ p st out rep wire,
      routeWrittenEnum587 (Emit574.emittedTape seedFile 10) = some out ∧
      out.elected = some seedElection ∧
      enumBodiesAt587 p st seedElection = some rep ∧ enumWireAt587 st out seedElection = some wire ∧
      ExactSelectedReport seedFile seedCall seedElection seedDictionary rep ∧
      ReadsProblem (atWrittenRoot p st 5) 10 rep wire ∧
      ReadsMarks seedFile seedCall seedElection wire := by
  obtain ⟨sc,ca,rt,emit,spell,independent⟩ := seed_full_enum_input_and_positive_selection
  obtain ⟨p,st,out,route,lp,ls,es,_,written,_,_,_,first,_,order,rows,elected,correct⟩ :=
    actual_written_enum_routes_exactly sc ca rt emit spell
  have ht := Emit574.executable_tape_has_every_original_field sc ca
  obtain ⟨p',st',lp',pref,_,_⟩ := Lower578.exact_lower_of_source sc ca ht
  have sameP := Option.some.inj (lp'.symm.trans lp)
  subst p'
  have writtenParts : EnumAt seedFile out.item.enumSource "seed" "one" ∧
      SourceItem seedFile seedCall.item.value (.inl out.item.enumSource) := by
    simpa only [WrittenItem,spell,Operand.variant.injEq,true_and] using written
  have chosen := (correct seedElection).mpr independent
  obtain ⟨rep,wire,body,fromStage,real,reads,marks⟩ :=
    actual_enum_stage_produces_independent_report_and_wire sc rt pref es writtenParts.1
      writtenParts.2 first order rows (elected.symm.trans chosen) independent
  have ids : Ids seedFile seedElection seedDictionary :=
    ⟨6,seedImpl2,rfl,3,seedImpl0,rfl,rfl⟩
  have d := ids_of_same_original_election_are_unique real.2.1 ids
  exact ⟨p,st,out,rep,wire,route,chosen,body,fromStage,d ▸ real,reads,marks⟩

/-- Evaluation view of a prepared Stage, not a finished public guard. -/
def stageBodyWireView587 (t : Tape) := do
  let out ← routeWrittenEnum587 t
  let sel ← out.elected
  let p ← Lower576.lower t
  let st ← Lower578.lower t
  let rep ← enumBodiesAt587 p st sel
  let w ← enumWireAt587 st out sel
  return (rep.rootBody,rep.child,w.rootOrdinal,w.childOrdinal,w.receiverRowOrdinal,
    w.rawAddresses,w.rootMarks,w.childMarks,w.steps,rep.writes)

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
