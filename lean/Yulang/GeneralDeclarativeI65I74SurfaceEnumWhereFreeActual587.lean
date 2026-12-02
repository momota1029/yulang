import Yulang.GeneralDeclarativeI65I74SurfaceEnumStageWireActual587

/-! The same written enum can go through a genuinely where-free
implementation. A literal clause elsewhere in the file is not copied
to this parent, so child marks and the child body remain empty. -/
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586
open SurfaceA1Goal570.Positive
open RawHandoff578 (atWrittenRoot)

def keepEnumCall587 : Call :=
  ⟨"result","keep",⟨456,475⟩,⟨⟨457,466⟩,.variant "seed" "one"⟩⟩

def keepEnumFile587 : File :=
  ⟨String.ofList (seedFile.text.toList.take 444) ++ "my result = [seed::one].keep ()\n",
    seedFile.statements.take 10 ++ [⟨⟨444,475⟩,.invocation keepEnumCall587⟩]⟩

theorem actual_enum_keep_is_a_well_formed_independent_selection :
    SyntaxScope keepEnumFile587 ∧ CallAt keepEnumFile587 10 keepEnumCall587 ∧
      RootRole keepEnumFile587 keepEnumCall587 7 "Keep" ∧
      keepEnumCall587.item.value = .variant "seed" "one" ∧
      Selects keepEnumFile587 keepEnumCall587 ⟨3,none⟩ := by
  refine ⟨?_,rfl,rfl,rfl,?_⟩ <;> decide +kernel

theorem actual_enum_keep_supplies_empty_original_child_wire :
    ∃ p st out rep wire,
      routeWrittenEnum587 (Emit574.emittedTape keepEnumFile587 10) = some out ∧
      out.elected = some ⟨3,none⟩ ∧
      enumBodiesAt587 p st ⟨3,none⟩ = some rep ∧ enumWireAt587 st out ⟨3,none⟩ = some wire ∧
      ExactSelectedReport keepEnumFile587 keepEnumCall587 ⟨3,none⟩ captureDictionary rep ∧
      ReadsProblem (atWrittenRoot p st 7) 10 rep wire ∧
      ReadsMarks keepEnumFile587 keepEnumCall587 ⟨3,none⟩ wire ∧
      rep.rootBody.sourceDecl = 8 ∧ rep.rootBody.rhs = captureImpl3.rhs ∧ rep.child = none ∧
      wire.childOrdinal = none ∧ wire.childMarks = [] := by
  obtain ⟨sc,ca,rt,spell,independent⟩ := actual_enum_keep_is_a_well_formed_independent_selection
  have emit : Emit574.emit keepEnumFile587 10 = some (Emit574.emittedTape keepEnumFile587 10) := rfl
  obtain ⟨p,st,out,route,lp,ls,es,_,written,_,_,_,first,_,order,rows,elected,correct⟩ :=
    actual_written_enum_routes_exactly sc ca rt emit spell
  obtain ⟨p',st',lp',pref,_,_⟩ := Lower578.exact_lower_of_source sc ca
    (Emit574.executable_tape_has_every_original_field sc ca)
  have sameP := Option.some.inj (lp'.symm.trans lp)
  subst p'
  have writtenParts : EnumAt keepEnumFile587 out.item.enumSource "seed" "one" ∧
      SourceItem keepEnumFile587 keepEnumCall587.item.value (.inl out.item.enumSource) := by
    simpa only [WrittenItem,spell,Operand.variant.injEq,true_and] using written
  have chosen := (correct ⟨3,none⟩).mpr independent
  obtain ⟨rep,wire,body,fromStage,real,reads,marks⟩ :=
    actual_enum_stage_produces_independent_report_and_wire sc rt pref es writtenParts.1
      writtenParts.2 first order rows (elected.symm.trans chosen) independent
  have ids : Ids keepEnumFile587 ⟨3,none⟩ captureDictionary :=
    ⟨8,seedImpl3,rfl,rfl⟩
  have d := ids_of_same_original_election_are_unique real.2.1 ids
  obtain ⟨decl,lookup,_,eqRhs⟩ := real.2.2.2.2.2.1
  have pair : (decl,rep.rootBody.sourceDecl) = (seedImpl3,8) := Option.some.inj (lookup.symm.trans rfl)
  have bodySrc : rep.rootBody.sourceDecl = 8 := congrArg Prod.snd pair
  have rhs : rep.rootBody.rhs = captureImpl3.rhs := by
    rw [eqRhs,show decl = seedImpl3 from congrArg Prod.fst pair]
    rfl
  have fields := enum_stage_wire_preserves_all_ordered_fields fromStage
  exact ⟨p,st,out,rep,wire,route,chosen,body,fromStage,d ▸ real,reads,marks,bodySrc,rhs,
    real.2.2.2.2.2.2,fields.2.1,fields.2.2.2.2.2.2⟩

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
