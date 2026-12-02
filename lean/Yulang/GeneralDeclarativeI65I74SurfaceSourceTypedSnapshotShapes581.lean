import Yulang.GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotChecks581

/-! Agreement on physical constructor arities, without installing a
legacy interpretation. The class relation preserves more information
than the C577 arity list but does not change its graph. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581

open GeneralDeclarationPatterns (ParameterKind)

theorem written_type_class_exists_iff_original_shape (f : File) (k : Nat)
    (ps : List ParameterKind) :
    (∃ cl, WrittenTypeClass f k cl ∧ cl.parameters = ps) ↔
    (k,ps) ∈ originalConstructorShapes f := by
  constructor
  · rintro ⟨cl,clash,rfl⟩
    cases clash with
    | list => exact List.mem_cons_self
    | @enum i n tag orig =>
      apply List.mem_cons_of_mem
      obtain ⟨located,hget,hval⟩ : ∃ row, f.statements[i]? = some row ∧
          row.value = .enum n tag := by
        cases h : f.statements[i]? with
        | none => simp [EnumAt,atStmt,h] at orig
        | some row => exact ⟨row,rfl,by simpa [EnumAt,atStmt,h] using orig⟩
      exact List.mem_filterMap.mpr
        ⟨(located,i),List.mem_zipIdx_iff_getElem?.mpr hget,by simp [hval,TypeClass.parameters]⟩
  · intro mem
    rcases List.mem_cons.mp mem with h | h
    · cases h
      exact ⟨.standardList,.list,rfl⟩
    · obtain ⟨⟨row,i⟩,whereAt,found⟩ := List.mem_filterMap.mp h
      have location : f.statements[i]? = some row := List.mem_zipIdx_iff_getElem?.mp whereAt
      cases v : row.value <;> simp only [v] at found <;> try contradiction
      case enum n tag =>
        have eq : (key i, ([] : List ParameterKind)) = (k,ps) := Option.some.inj found
        cases eq
        exact ⟨.writtenNullaryEnum i n tag,.enum (by simp [EnumAt,atStmt,location,v]),rfl⟩

open GeneralSourceMetadataBundle291 (SourceBundle)
open GeneralSourceMetadataRows291 (Row Class)

/-- Exact static metadata contains precisely these typed shapes on
both sides of its copied snapshot. Both copies remain unclassified;
a shape witness is not authorization to enable a compiler mode. -/
theorem static_snapshot_shape_replays_only_the_written_constructor
    {f : File} {bundle : SourceBundle} (e : ExactMetadata f bundle) (k : Nat)
    (ps : List ParameterKind) :
    (∃ cl, WrittenTypeClass f k cl ∧ cl.parameters = ps) ↔
      ∃ row : Row, row ∈ bundle.declared.rows ∧ row ∈ bundle.snapshot.rows ∧
        row.key = k ∧ row.ctor.map (fun c => (c.name,c.parameters)) = some (k,ps) ∧
        row.classification = Class.unclassified := by
  rw [written_type_class_exists_iff_original_shape]
  let lhs := fun r : Row => (r.key,r.ctor.map (fun c => (c.name,c.parameters)))
  constructor
  · intro h
    have ph : (k,some (k,ps)) ∈ bundle.declared.rows.map lhs := by
      change (k,some (k,ps)) ∈ bundle.declared.rows.map _
      rw [e.constructors]
      exact List.mem_map.mpr ⟨(k,ps),h,rfl⟩
    obtain ⟨row,mem,eq⟩ := List.mem_map.mp ph
    rw [e.sameSnapshot]
    exact ⟨row,mem,mem,congrArg Prod.fst eq,congrArg Prod.snd eq,
      e.noGuessedConstructorMode row mem⟩
  · rintro ⟨row,mem,_,rk,rc,_⟩
    have ph : (k,some (k,ps)) ∈ bundle.declared.rows.map lhs :=
      List.mem_map.mpr ⟨row,mem,by simp [lhs,rk,rc]⟩
    change (k,some (k,ps)) ∈ bundle.declared.rows.map _ at ph
    rw [e.constructors] at ph
    obtain ⟨⟨a,pa⟩,ha,he⟩ := List.mem_map.mp ph
    have same : (a,pa) = (k,ps) :=
      Option.some.inj (congrArg Prod.snd he)
    exact same ▸ ha

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
