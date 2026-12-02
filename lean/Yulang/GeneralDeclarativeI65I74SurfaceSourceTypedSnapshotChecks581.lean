import Yulang.GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotGoal581

/-! Specification checks for the frozen source catalogue, not the
construction or proof of a complete surface classifier. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581

theorem written_enum_key_ne_list (i : Nat) : key i ≠ listKey := by
  unfold key listKey
  omega

theorem written_type_class_at_list_iff {f : File} {cl : TypeClass} :
    WrittenTypeClass f listKey cl ↔ cl = .standardList := by
  constructor
  · intro h
    cases h with
    | list => rfl
  · rintro rfl
    exact .list

theorem written_type_class_at_source_iff {f : File} {i : Nat} {cl : TypeClass} :
    WrittenTypeClass f (key i) cl ↔
      ∃ n tag, EnumAt f i n tag ∧ cl = .writtenNullaryEnum i n tag := by
  constructor
  · intro h
    obtain hkey := written_enum_key_ne_list i
    generalize e : key i = k at h
    cases h with
    | list => exact False.elim (hkey e)
    | @enum j n tag atEnum =>
      have ij : i = j := by unfold key at e; omega
      subst j
      exact ⟨n,tag,atEnum,rfl⟩
  · rintro ⟨n,tag,atEnum,rfl⟩
    exact .enum atEnum

theorem written_type_class_functional {f : File} {k : Nat} {a b : TypeClass}
    (ha : WrittenTypeClass f k a) (hb : WrittenTypeClass f k b) : a = b := by
  cases ha with
  | list => exact (written_type_class_at_list_iff.mp hb).symm
  | @enum i n tag atEnum =>
    obtain ⟨other,otherTag,otherAt,rfl⟩ := written_type_class_at_source_iff.mp hb
    have rows := Option.some.inj (atEnum.symm.trans otherAt)
    cases rows
    rfl

theorem non_enum_source_slot_has_no_class {f : File} {i : Nat} {cl : TypeClass}
    (notEnum : ∀ n tag, ¬ EnumAt f i n tag) :
    ¬ WrittenTypeClass f (key i) cl := by
  intro h
  obtain ⟨n,tag,here,_⟩ := written_type_class_at_source_iff.mp h
  exact notEnum n tag here

theorem actual_recursive_slot_has_no_constructor_class {f : File} {i : Nat}
    {r : RecBinder} {cl : TypeClass} (rec : RecAt f i r) :
    ¬ WrittenTypeClass f (key i) cl := by
  apply non_enum_source_slot_has_no_class
  intro n tag isEnum
  cases Option.some.inj (rec.symm.trans isEnum)

theorem written_enum_a_name_or_tag_change_cannot_reuse_the_same_source_type
    {f : File} {i : Nat} {n tag n' tag' : String}
    (decl : EnumAt f i n tag) (changed : n ≠ n' ∨ tag ≠ tag') :
    ¬ WrittenTypeClass f (key i) (.writtenNullaryEnum i n' tag') := by
  intro claimed
  have same := written_type_class_functional (.enum decl) claimed
  cases same
  exact changed.elim (fun h => h rfl) (fun h => h rfl)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
