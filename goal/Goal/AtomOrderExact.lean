import Goal.CastExtension

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.AtomOrderExact

def atom (p : Polarity) : Head → Ty Empty p
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .nominal k => .nominal k

def observes : Head → Probe
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .nominal k => .nominal k

theorem observes_itself (h : Head) :
    (observes h).holdsAt CastTable.empty 0 (atom .demand h) := by
  cases h <;> exact Or.inl rfl

theorem atom_accepts_itself (h : Head) (casts : CastTable) :
    Accepts casts (atom .producer h) (atom .demand h) := by
  intro k q expected
  apply FunctionOrder.holds_from_empty casts k _ q
  cases h <;> cases k <;> cases q <;> exact expected

private theorem distinct_atoms {source required : Head}
    (observed : (observes required).holdsAt CastTable.empty 0 (atom .producer source)) :
    source = required := by
  cases source <;> cases required <;>
    simp_all [observes,atom,Probe.holdsAt,Probe.step,CastTable.empty]

/-- The empty-table atomic test happens to be exact for the all-cast order
against a rigid head, unlike the arrow-domain condition. -/
theorem from_empty (source : MonoTy) (head : Head)
    (found : Accepts CastTable.empty source (atom .demand head)) :
    Subtype source (atom .producer head) := by
  cases source with
  | param i => exact nomatch i
  | never => exact Order.never_is_bottom _
  | union left right =>
    obtain ⟨h,i⟩ := (Order.accepts_union_iff _ _ _ _).mp found
    exact (Order.union_is_join _ _ _).mpr ⟨from_empty left head h,from_empty right head i⟩
  | int =>
    have equal : Head.int = head := distinct_atoms (found 0 _ (observes_itself head))
    subst head
    exact Order.subtype_refl _
  | bool =>
    have equal : Head.bool = head := distinct_atoms (found 0 _ (observes_itself head))
    subst head
    exact Order.subtype_refl _
  | unit =>
    have equal : Head.unit = head := distinct_atoms (found 0 _ (observes_itself head))
    subst head
    exact Order.subtype_refl _
  | nominal n =>
    have equal : Head.nominal n = head := distinct_atoms (found 0 _ (observes_itself head))
    subst head
    exact Order.subtype_refl _
  | _ =>
    have missed := found 0 _ (observes_itself head)
    cases head <;> simp [observes,Probe.holdsAt,Probe.step] at missed
termination_by sizeOf source
decreasing_by
  all_goals
    simp_wf
    rename_i eq
    cases eq
    simp +arith

theorem subtype_iff (source : MonoTy) (head : Head) :
    Subtype source (atom .producer head) ↔ Accepts CastTable.empty source (atom .demand head) :=
  ⟨fun low => low CastTable.empty _ (atom_accepts_itself head CastTable.empty),from_empty source head⟩

end Yulang.Goal.AtomOrderExact

