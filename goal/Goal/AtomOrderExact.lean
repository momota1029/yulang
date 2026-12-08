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


/-- Two incompatible atomic probes decide bottom against arbitrary closed
producers. Producer unions must satisfy both probes branch by branch. -/
theorem bottom_from_distinct_atoms (source : MonoTy)
    (ints : Accepts CastTable.empty source .int)
    (bools : Accepts CastTable.empty source .bool) : Subtype source .never := by
  cases source with
  | param i => exact nomatch i
  | never => exact Order.subtype_refl _
  | union l r =>
    obtain ⟨il,ir⟩ := (Order.accepts_union_iff _ _ _ _).mp ints
    obtain ⟨bl,br⟩ := (Order.accepts_union_iff _ _ _ _).mp bools
    exact (Order.union_is_join _ _ _).mpr
      ⟨bottom_from_distinct_atoms l il bl,bottom_from_distinct_atoms r ir br⟩
  | int =>
    have impossible := bools 0 .bool (Or.inl rfl)
    simp [Probe.holdsAt,Probe.step,CastTable.empty] at impossible
  | _ =>
    have impossible := ints 0 .int (Or.inl rfl)
    simp [Probe.holdsAt,Probe.step,CastTable.empty] at impossible
termination_by sizeOf source
decreasing_by
  all_goals
    simp_wf
    rename_i eq
    cases eq
    simp +arith

theorem bottom_iff (source : MonoTy) : Subtype source .never ↔
    Accepts CastTable.empty source .int ∧ Accepts CastTable.empty source .bool := by
  refine ⟨fun below => ⟨?_,?_⟩,fun h => bottom_from_distinct_atoms source h.1 h.2⟩
  · exact below CastTable.empty .int (Order.never_accepts_all_demands _ _)
  · exact below CastTable.empty .bool (Order.never_accepts_all_demands _ _)


/-- At the empty cast table, two distinct rigid heads force bottom, even
when they are different nominal declarations. This does not assert that a
particular witness proposal found the only valid head demands. -/
theorem bottom_for_distinct_rigid (source : MonoTy) (left right : Head) (unequal : left ≠ right)
    (l : Accepts CastTable.empty source (atom .demand left))
    (r : Accepts CastTable.empty source (atom .demand right)) : Subtype source .never := by
  cases source with
  | param i => exact nomatch i
  | never => exact Order.subtype_refl _
  | union a b =>
    obtain ⟨ha,hb⟩ := (Order.accepts_union_iff _ _ _ _).mp l
    obtain ⟨ja,jb⟩ := (Order.accepts_union_iff _ _ _ _).mp r
    exact (Order.union_is_join _ _ _).mpr
      ⟨bottom_for_distinct_rigid a left right unequal ha ja,bottom_for_distinct_rigid b left right unequal hb jb⟩
  | int =>
    have f : Head.int = left := distinct_atoms (l 0 _ (observes_itself left))
    have g : Head.int = right := distinct_atoms (r 0 _ (observes_itself right))
    exact False.elim (unequal (f.symm.trans g))
  | bool =>
    have f : Head.bool = left := distinct_atoms (l 0 _ (observes_itself left))
    have g : Head.bool = right := distinct_atoms (r 0 _ (observes_itself right))
    exact False.elim (unequal (f.symm.trans g))
  | unit =>
    have f : Head.unit = left := distinct_atoms (l 0 _ (observes_itself left))
    have g : Head.unit = right := distinct_atoms (r 0 _ (observes_itself right))
    exact False.elim (unequal (f.symm.trans g))
  | nominal i =>
    have f : Head.nominal i = left := distinct_atoms (l 0 _ (observes_itself left))
    have g : Head.nominal i = right := distinct_atoms (r 0 _ (observes_itself right))
    exact False.elim (unequal (f.symm.trans g))
  | _ =>
    have impossible := l 0 _ (observes_itself left)
    cases left <;> simp [observes,Probe.holdsAt,Probe.step] at impossible
termination_by sizeOf source
decreasing_by
  all_goals
    simp_wf
    rename_i eq
    cases eq
    simp +arith

end Yulang.Goal.AtomOrderExact

