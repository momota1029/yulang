import Goal.CastExtension

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.PolarView

open CastExtension

mutual
  def flipView {p : Polarity} (t : Ty Empty p) : Ty Empty p.flip :=
    match t with
    | .param i => nomatch i
    | .int => .int
    | .bool => .bool
    | .unit => .unit
    | .never => .never
    | .any => .any
    | .arrow d r =>
      match p with
      | .producer => .arrow (flipView d) (flipView r)
      | .demand => .arrow (flipView d) (flipView r)
    | .union l r => .inter (flipView l) (flipView r)
    | .inter l r => .union (flipView l) (flipView r)
    | .record f => .record (flipFields f)
    | .nominal i => .nominal i
  termination_by structural t

  def flipFields {p : Polarity} (t : RecordTy Empty p) : RecordTy Empty p.flip :=
    match t with
    | .nil => .nil
    | .cons label value rest => .cons label (flipView value) (flipFields rest)
  termination_by structural t
end

/-- A demand-view witness that guarantees all observations of a fixed
producer. This does not assert equality of the sets of observations. -/
abbrev demandView (t : MonoTy) : Demand := flipView t
abbrev producerView (t : Demand) : MonoTy := flipView t
abbrev demandFields (t : RecordTy Empty .producer) : RecordTy Empty .demand := flipFields t
abbrev producerFields (t : RecordTy Empty .demand) : RecordTy Empty .producer := flipFields t

private def Fits : {p : Polarity} → Ty Empty p → Prop
  | .producer, p => ∀ (casts : CastTable) (depth : Nat) (q : Probe),
      q.holdsAt casts depth p → q.holdsAt casts depth (demandView p)
  | .demand, d => ∀ (casts : CastTable) (depth : Nat) (q : Probe),
      q.holdsAt casts depth (producerView d) → q.holdsAt casts depth d

private def FitsFields : {p : Polarity} → RecordTy Empty p → Prop
  | .producer, fields => ∀ (casts : CastTable) (depth label : Nat) (q : Probe),
      Probe.holdsAt casts depth (Ty.record fields) (.field label q) →
        Probe.holdsAt casts depth (Ty.record (demandFields fields)) (.field label q)
  | .demand, fields => ∀ (casts : CastTable) (depth label : Nat) (q : Probe),
      Probe.holdsAt casts depth (Ty.record (producerFields fields)) (.field label q) →
        Probe.holdsAt casts depth (Ty.record fields) (.field label q)

private theorem fits {p : Polarity} (ty : Ty Empty p) : Fits ty := by
  apply Ty.rec (motive_1 := fun _ t => Fits t) (motive_2 := fun _ f => FitsFields f) (t := ty)
  case param => intro _ t; exact nomatch t
  case int => intro p; cases p <;> intro c k q h <;> cases k <;> cases q <;> exact h
  case bool => intro p; cases p <;> intro c k q h <;> cases k <;> cases q <;> exact h
  case unit => intro p; cases p <;> intro c k q h <;> cases k <;> cases q <;> exact h
  case never => intro p; cases p <;> intro c k q h <;> cases k <;> cases q <;> exact h
  case any => intro p; cases p <;> intro c k q h <;> cases k <;> cases q <;> exact h
  case nominal => intro p i; cases p <;> intro c k q h <;> cases k <;> cases q <;> exact h
  case union =>
    intro l r il _ casts depth q obs
    cases depth with
    | zero =>
      cases q <;> try exact True.intro
      all_goals exact Or.inl (il casts 0 _ obs.1)
    | succ n =>
      cases q <;> try exact True.intro
      all_goals exact Or.inl (il casts (n+1) _ obs.1)
  case inter =>
    intro l r il _ casts depth q obs
    cases depth with
    | zero =>
      cases q <;> try exact True.intro
      all_goals exact Or.inl (il casts 0 _ obs.1)
    | succ n =>
      cases q <;> try exact True.intro
      all_goals exact Or.inl (il casts (n+1) _ obs.1)
  case arrow =>
    intro p input output ihD ihR
    cases p <;> intro casts k q prior <;> cases k <;> cases q <;> try exact prior
    case producer.zero.call a r => exact ⟨True.intro,ihR casts 0 r prior.2⟩
    case producer.succ.call k a r =>
      exact ⟨fun probe obs => prior.1 probe (ihD CastTable.empty k probe obs),ihR casts (k+1) r prior.2⟩
    case demand.zero.call a r => exact ⟨True.intro,ihR casts 0 r prior.2⟩
    case demand.succ.call k a r =>
      exact ⟨fun probe obs => prior.1 probe (ihD CastTable.empty k probe obs),ihR casts (k+1) r prior.2⟩
  case record =>
    intro p fields accepted
    cases p with
    | producer =>
      intro casts depth q h
      cases q <;> try (cases depth <;> exact h)
      case field label obs => exact accepted casts depth label obs h
    | demand =>
      intro casts depth q h
      cases q <;> try (cases depth <;> exact h)
      case field label obs => exact accepted casts depth label obs h
  case nil => intro p; cases p <;> intro casts k label q h <;> cases k <;> exact h
  case cons =>
    intro p key type tail atKey inTail
    cases p with
    | producer =>
      intro c k label q prior
      obtain ⟨seen,selected,pass⟩ := (holds_field _ _ _ _ _).mp prior
      by_cases yes : key = label
      · simp [fieldAt,yes] at selected
        subst seen
        exact (holds_field _ _ _ _ _).mpr
          ⟨demandView type,by simp [demandFields,flipFields,fieldAt,yes],atKey _ _ _ pass⟩
      · have child : fieldAt tail label = some seen := by
          simpa [fieldAt,yes] using selected
        have passed := inTail c k label q ((holds_field _ _ _ _ _).mpr ⟨seen,child,pass⟩)
        obtain ⟨found,matchField,result⟩ := (holds_field _ _ _ _ _).mp passed
        exact (holds_field _ _ _ _ _).mpr
          ⟨found,by simp [demandFields,flipFields,fieldAt,yes,matchField],result⟩
    | demand =>
      intro c k label q prior
      obtain ⟨seen,selected,pass⟩ := (holds_field _ _ _ _ _).mp prior
      by_cases yes : key = label
      · simp [producerFields,flipFields,fieldAt,yes] at selected
        have eq : producerView type = seen := by
          first | exact selected | exact Option.some.inj selected
        subst seen
        exact (holds_field _ _ _ _ _).mpr
          ⟨type,by simp [fieldAt,yes],atKey _ _ _ pass⟩
      · have child : fieldAt (producerFields tail) label = some seen := by
          simpa [producerFields,flipFields,fieldAt,yes] using selected
        have passed := inTail c k label q ((holds_field _ _ _ _ _).mpr ⟨seen,child,pass⟩)
        obtain ⟨found,matchField,result⟩ := (holds_field _ _ _ _ _).mp passed
        exact (holds_field _ _ _ _ _).mpr
          ⟨found,by simp [fieldAt,yes,matchField],result⟩

theorem demandView_guarantees (type : MonoTy) (casts : CastTable) (k : Nat) (q : Probe)
    (held : q.holdsAt casts k type) : q.holdsAt casts k (demandView type) :=
  fits type casts k q held

theorem producerView_guaranteed (type : Demand) (casts : CastTable) (k : Nat) (q : Probe)
    (held : q.holdsAt casts k (producerView type)) : q.holdsAt casts k type :=
  fits type casts k q held

end Yulang.Goal.PolarView
