import Goal.CastExtension

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.RecordOrder

open CastExtension

/-- A labelled field relation is phrased using the first visible occurrence,
not a set of labels. No duplicate field is silently removed from a source AST. -/
def Pairs (source target : RecordTy Empty .producer) : Prop :=
  ∀ label targetType, fieldAt target label = some targetType →
    ∃ sourceType, fieldAt source label = some sourceType ∧ Subtype sourceType targetType

theorem record_acceptance (casts : CastTable) (source : RecordTy Empty .producer)
    (target : RecordTy Empty .demand) :
    Accepts casts (.record source) (.record target) ↔
      ∀ label need, fieldAt target label = some need →
        ∃ give, fieldAt source label = some give ∧ Accepts casts give need := by
  constructor
  · intro accepted label need has
    obtain ⟨give,inSource,_⟩ := (holds_field _ _ _ _ _).mp
      (accepted 0 (.field label .trivial) ((holds_field _ _ _ _ _).mpr ⟨need,has,triv _ _ _⟩))
    refine ⟨give,inSource,?_⟩
    intro k q observed
    obtain ⟨actual,atField,held⟩ := (holds_field _ _ _ _ _).mp (accepted k (.field label q)
      ((holds_field _ _ _ _ _).mpr ⟨need,has,observed⟩))
    rw [inSource] at atField
    cases atField
    exact held
  · intro fields k q observed
    cases q <;> try (cases k <;> exact observed)
    case field label obs =>
      obtain ⟨need,inTarget,h⟩ := (holds_field _ _ _ _ _).mp observed
      obtain ⟨give,inSource,ok⟩ := fields label need inTarget
      exact (holds_field _ _ _ _ _).mpr ⟨give,inSource,ok k obs h⟩

theorem recordPairs_one {source target : RecordTy Empty .producer} (related : Pairs source target)
    (casts : CastTable) (required : Demand) (got : Accepts casts (.record target) required) :
    Accepts casts (.record source) required := by
  cases required with
  | param x => exact nomatch x
  | int => exact False.elim (got 0 .int (Or.inl rfl))
  | bool => exact False.elim (got 0 .bool (Or.inl rfl))
  | unit => exact False.elim (got 0 .unit (Or.inl rfl))
  | never => exact False.elim (got 0 .int True.intro)
  | any => exact FunctionOrder.acceptsAny _ _
  | nominal fam => exact False.elim (got 0 (.nominal fam) (Or.inl rfl))
  | arrow input output =>
    exact False.elim (got 0 (.call .never .trivial) ⟨True.intro,triv CastTable.empty 0 output⟩)
  | inter l r =>
    have pair := (Order.accepts_inter_iff _ _ _ _).mp got
    exact (Order.accepts_inter_iff _ _ _ _).mpr
      ⟨recordPairs_one related casts l pair.1,recordPairs_one related casts r pair.2⟩
  | record fields =>
    apply (record_acceptance _ _ _).mpr
    intro label need known
    obtain ⟨other,found,accepted⟩ := (record_acceptance _ _ _).mp got label need known
    obtain ⟨actual,loc,below⟩ := related label other found
    exact ⟨actual,loc,below casts need accepted⟩
termination_by sizeOf required

theorem covariant {source target : RecordTy Empty .producer} (related : Pairs source target) :
    Subtype (.record source) (.record target) :=
  fun casts required got => recordPairs_one related casts required got

theorem consCovariant {source target : RecordTy Empty .producer} {v w : MonoTy} (label : Nat)
    (head : Subtype v w) (tail : Pairs source target) :
    Pairs (.cons label v source) (.cons label w target) := by
  intro chosen needed found
  by_cases eq : label = chosen
  · simp [fieldAt,eq] at found
    subst needed
    exact ⟨v,by simp [fieldAt,eq],head⟩
  · have foundInTail : fieldAt target chosen = some needed := by simpa [fieldAt,eq] using found
    obtain ⟨v',has,lower⟩ := tail chosen needed foundInTail
    exact ⟨v',by simp [fieldAt,eq,has],lower⟩

/-- Covariance and width subtyping read the first matching field, which is
exactly what the frozen positive field rule consumes. -/
theorem singletonProjection (fields : RecordTy Empty .producer) (label : Nat)
    (ty : MonoTy) (seen : fieldAt fields label = some ty) :
    Subtype (.record fields) (.record (.cons label ty .nil)) := by
  apply covariant
  intro l demanded found
  by_cases same : label = l
  · subst l
    simp [fieldAt] at found
    subst demanded
    exact ⟨ty,seen,Order.subtype_refl _⟩
  · simp [fieldAt,same] at found

theorem project_typed_record (env : Env) (expression : Expr)
    (fields : RecordTy Empty .producer) (label : Nat) (ty : MonoTy)
    (typed : Typing env expression (.record fields))
    (visible : fieldAt fields label = some ty) :
    Typing env (.field expression label) ty :=
  LocalTyping.field (LocalTyping.subsume typed (singletonProjection fields label ty visible))

end Yulang.Goal.RecordOrder
