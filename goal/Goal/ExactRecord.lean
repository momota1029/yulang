import Goal.Records

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ExactRecord

private theorem lessEmptyRecord (source : RecordTy Empty .producer) (casts : CastTable) :
    Accepts casts (.record source) (.record .nil) :=
  (RecordOrder.record_acceptance casts _ _).mpr (fun label need no => by
    simp [CastExtension.fieldAt] at no)

private theorem seesSingleton (label : Nat) (value : MonoTy) :
    Accepts CastTable.empty (.record (.cons label value .nil)) (.record (.cons label .any .nil)) := by
  apply (RecordOrder.record_acceptance _ _ _).mpr
  intro selected need observed
  by_cases same : label = selected
  · subst selected
    simp [CastExtension.fieldAt] at observed
    subst need
    exact ⟨value,by simp [CastExtension.fieldAt],FunctionOrder.acceptsAny _ _⟩
  · simp [CastExtension.fieldAt,same] at observed

/-- Exact width/depth inversion for the frozen, all-cast subtyping relation.
The shape uses visible first fields, including rows with duplicate labels. -/
theorem subtype_iff (source target : RecordTy Empty .producer) :
    Subtype (.record source) (.record target) ↔ RecordOrder.Pairs source target := by
  refine ⟨?_,RecordOrder.covariant⟩
  intro bounded label wanted observed
  have smaller := Order.subtype_trans bounded (RecordOrder.singletonProjection target label wanted observed)
  have accepted := smaller CastTable.empty _ (seesSingleton label wanted)
  obtain ⟨field,selected,_⟩ := (RecordOrder.record_acceptance _ _ _).mp accepted
    label .any (by simp [CastExtension.fieldAt])
  exact ⟨field,selected,Records.subtype_of_field selected smaller⟩

/-- The exact producer-to-record structural reduction. This is one branch
of a future complete subtyping test; payload subtyping, other target shapes,
and satisfiability of metavariable constraints are not solved here. -/
def ToRecord : {p : Polarity} → Ty Empty p → RecordTy Empty .producer → Prop
  | _,.never,_ => True
  | _,.union l r,row => ToRecord l row ∧ ToRecord r row
  | .producer,.record source,row => RecordOrder.Pairs source row
  | _,_,_ => False
termination_by structural _ source _ => source

theorem subtype_to_record_iff (source : MonoTy) (row : RecordTy Empty .producer) :
    Subtype source (.record row) ↔ ToRecord source row := by
  cases source with
  | never => exact ⟨fun _ => True.intro,fun _ => Order.never_is_bottom _⟩
  | union l r =>
    change Subtype (.union l r) (.record row) ↔ ToRecord l row ∧ ToRecord r row
    rw [Order.union_is_join,subtype_to_record_iff l row,subtype_to_record_iff r row]
  | record source => exact subtype_iff source row
  | param impossible => exact nomatch impossible
  | _ =>
    change _ ↔ False
    constructor
    · intro low
      have accepted := low CastTable.empty (.record .nil) (lessEmptyRecord row CastTable.empty)
      exact accepted 0 .records True.intro
    · intro impossible
      exact False.elim impossible
termination_by sizeOf source
decreasing_by
  all_goals
    simp_wf
    rename_i eq
    cases eq
    simp +arith

end Yulang.Goal.ExactRecord

