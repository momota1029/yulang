import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereStaticGate580

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

/-! Actual, simultaneous positive production and the independent old
gate. No hand-built static stage is used for the seed here. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.SeedReplay580
open Complete580 Frame580 ActualFrames580 Authors580 StaticGate580 RawHandoff578
open SurfaceA1Goal570.Positive
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400)
open InputCoordinates475 (FirstIs rawAt)
open SourceSupport502 (OriginalRequest502 AuthoredInputEvent561)
open GeneralDeclarativeInlineTrace331 (Read)

def actualEnum : EnumRead := ⟨0,43,1,key 0⟩

/-- The source read and actual pending request both exist and the
ordinary offered expression has exactly the original row. The last
conjunct is an independent negative fact about the old compiler,
not refusal to provide an exact position. -/
theorem actual_seed_supplies_pending_child_and_ordinary_offer_but_not_c561 :
    ∃ (t : Tape) (p : TypedPrefix) (s : Stage) (es : ExactStage seedFile 10 seedCall p s),
      Emit574.emit seedFile 10 = some t ∧ ExactTape seedFile 10 seedCall t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      read t = some [seedReceipt] ∧ readEnumOperand p = some actualEnum ∧
      let top := atWrittenRoot p s 5
      let child := provisionalChildRequest seedReceipt
      let problem := pendingProblem p s 5 seedReceipt
      let authors := atChild p s 5 seedReceipt (fun w m => (es.exactEquationSources w m).1)
      let offer := enumOffer actualEnum
      (∃ f0 : AuthoredBodyFrame393 top.old.state.core top.old.root,
        f0.ordinal = 2 ∧ f0.decl.id = 22 ∧ f0.decl.requirements = [exactClause seedReceipt] ∧
        frameWhereKids400 f0 = [child]) ∧
      OriginalRequest502 top.old.state top.old.root child ∧
      FirstIs 43 [offer] offer ∧
      Read ⟨(rawAt problem).normal,[offer.row]⟩ .actual (.variable 43) (.nominal (key 0) []) [] ∧
      (∃ a, authors[1]? = some a ∧ a.rawOrdinal = 1 ∧ a.row = NamedItemRow 10 0) ∧
      ¬ Nonempty (AuthoredInputEvent561 problem authors) := by
  let t := Emit574.emittedTape seedFile 10
  have ht := Emit574.executable_tape_has_every_original_field seed_scope seed_call
  obtain ⟨p,s,lp,ep,ls,es⟩ := Lower578.exact_lower_of_source seed_scope seed_call ht
  have sourceCall : Lower576.lower t = some Seed577.typedPrefix :=
    Seed577.seed_uses_actual_S1_and_S2.2.2.1
  have sameP := Option.some.inj (lp.symm.trans sourceCall)
  have typedEnum : readEnumOperand p = some actualEnum := by
    rw [sameP]
    exact written_enum_operand_is_read_from_original_lowering seed_scope
      Seed577.seed_uses_actual_S1_and_S2.2.2.2.exactOccurrence.itemOrigin
  have whereRead : atStages p s = some [seedReceipt] := by
    simpa [read,lp,ls] using seed_read_has_the_actual_nominal_receipt
  obtain ⟨frame,ord,id,_,clause,_,kid,origChild⟩ :=
    original_receipt_has_an_actual_frame seed_scope ep es
      (show RootRole seedFile seedCall 5 "ShowPack" from rfl) seed_receipt_is_written
  obtain ⟨_,_,_,first,obs,placed⟩ :=
    original_where_and_enum_offer_dovetail (i := 5) ht lp es whereRead List.mem_cons_self typedEnum
  have no := no_old_authored_input_with_pending_static_child es 5 seedReceipt
    (atChild p s 5 seedReceipt (fun w m => (es.exactEquationSources w m).1))
  exact ⟨t,p,s,es,rfl,ht,lp,ls,seed_read_has_the_actual_nominal_receipt,typedEnum,
    ⟨frame,ord,id,clause,kid⟩,origChild,first,obs,placed,no⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.SeedReplay580
