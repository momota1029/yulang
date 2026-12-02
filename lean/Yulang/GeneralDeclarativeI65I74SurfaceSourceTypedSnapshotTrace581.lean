import Yulang.GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotShapes581
import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereSeedReplay580

/-! Unconditional replay of the actual seed's typed source
ingredients. This uses the independent relation, not a fixture
classifier and not the still unproved general C581 goal. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581

open SurfaceA1Goal570.Positive SeedReplay580 Third575

theorem actual_seed_has_both_written_types_and_both_original_rows :
    ∃ (t : Tape) (p : TypedPrefix) (s : Stage),
      Emit574.emit seedFile 10 = some t ∧ ExactTape seedFile 10 seedCall t ∧
      Lower576.lower t = some p ∧ ExactPrefix seedFile 10 seedCall t p ∧
      Lower578.lower t = some s ∧ ExactStage seedFile 10 seedCall p s ∧
      atStages p s = some [seedReceipt] ∧ readEnumOperand p = some actualEnum ∧
      WrittenTypeClass seedFile p.call.listCtor .standardList ∧
      WrittenTypeClass seedFile actualEnum.constructorKey (.writtenNullaryEnum 0 "seed" "one") ∧
      p.equations[0]? = some (RootRow 10) ∧
      p.equations[1]? = some (NamedItemRow 10 0) ∧
      seedReceipt.pointSlot = actualEnum.slot ∧ actualEnum.slot = 43 := by
  let t := Emit574.emittedTape seedFile 10
  have ht := Emit574.executable_tape_has_every_original_field seed_scope seed_call
  obtain ⟨p,s,lp,ep,ls,es⟩ := Lower578.exact_lower_of_source seed_scope seed_call ht
  have whereRead : atStages p s = some [seedReceipt] := by
    simpa [read,lp,ls] using seed_read_has_the_actual_nominal_receipt
  have knownP : Lower576.lower t = some Seed577.typedPrefix :=
    Seed577.seed_uses_actual_S1_and_S2.2.2.1
  have same : p = Seed577.typedPrefix := Option.some.inj (lp.symm.trans knownP)
  have enumRead : readEnumOperand p = some actualEnum := by
    rw [same]
    exact written_enum_operand_is_read_from_original_lowering seed_scope
      Seed577.seed_uses_actual_S1_and_S2.2.2.2.exactOccurrence.itemOrigin
  refine ⟨t,p,s,rfl,ht,lp,ep,ls,es,whereRead,enumRead,?_,?_,?_,?_,rfl,rfl⟩
  · rw [ep.exactOccurrence.listCtor]
    exact .list
  · exact .enum (show EnumAt seedFile 0 "seed" "one" from rfl)
  · exact (Complete580.first_receiver_of_actual_prefix ht lp).1
  · have row := (enum_receipt_replays enumRead).2.2.2.2
    exact row

theorem an_exact_recursive_operand_cannot_masquerade_as_a_typed_enum
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix}
    {name : String} {arg : Nat}
    (ec : ExactPrefix f q c t p) (rec : c.item.value = .recCall name arg) :
    readEnumOperand p = none := by
  cases got : readEnumOperand p with
  | none => rfl
  | some r =>
    obtain ⟨⟨n,tag,org⟩,_,_,_,_⟩ := enum_receipt_replays got
    have w := ec.exactOccurrence.itemOrigin
    rw [org] at w
    simp [WrittenItem,rec] at w

theorem third_source_retains_the_same_where_but_not_the_enum_value :
    ∃ (t : Tape) (p : TypedPrefix) (s : Stage),
      Emit574.emit thirdFile 10 = some t ∧
      Lower576.lower t = some p ∧ Lower578.lower t = some s ∧
      atStages p s = some [seedReceipt] ∧ readEnumOperand p = none ∧
      WrittenTypeClass thirdFile p.call.listCtor .standardList := by
  obtain ⟨sc,hcall⟩ := third_has_actual_syntax_and_call
  let t := Emit574.emittedTape thirdFile 10
  have ht := Emit574.executable_tape_has_every_original_field sc hcall
  obtain ⟨p,s,lp,ep,ls,_⟩ := Lower578.exact_lower_of_source sc hcall ht
  have keep : atStages p s = some [seedReceipt] := by
    simpa [read,t,lp,ls] using three_original_sources_erase_no_pending_where.2.2
  refine ⟨t,p,s,rfl,lp,ls,keep,
    an_exact_recursive_operand_cannot_masquerade_as_a_typed_enum ep
      (show thirdCall.item.value = .recCall "loop" 0 from rfl),?_⟩
  rw [ep.exactOccurrence.listCtor]
  exact .list

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
