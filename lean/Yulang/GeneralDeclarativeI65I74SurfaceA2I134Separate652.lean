import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Roster652

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652

inductive GraphKey (V : Type) where
  | value (id : V)
  | row (id : RowKey)
  deriving DecidableEq

/-- Structural edges are marked true. The new emitted row flows connect only
row endpoints and do not create structural value edges, even on equality. -/
inductive JointEdge {V : Type} (before : Bool → V → V → Prop)
    (rows : List (RowKey × RowKey)) : Bool → GraphKey V → GraphKey V → Prop where
  | value {strict a b} : before strict a b → JointEdge before rows strict (.value a) (.value b)
  | row {a b} : (a,b) ∈ rows → JointEdge before rows false (.row a) (.row b)

inductive MarkedPath {V : Type} (edge : Bool → V → V → Prop) :
    Bool → V → V → Prop where
  | refl (a : V) : MarkedPath edge false a a
  | step {strict tail a b c} : edge strict a b → MarkedPath edge tail b c →
      MarkedPath edge (strict || tail) a c

private theorem augment_value_path {V : Type} {before : Bool → V → V → Prop}
    {rows : List (RowKey × RowKey)} {strict : Bool} {a b : V}
    (old : MarkedPath before strict a b) :
    MarkedPath (JointEdge before rows) strict (.value a) (.value b) := by
  induction old with
  | refl a => exact .refl (GraphKey.value a)
  | step edge _ ih => exact .step (.value edge) ih

private theorem project_value_path {V : Type} {before : Bool → V → V → Prop}
    {rows : List (RowKey × RowKey)} {strict : Bool} {a b : GraphKey V}
    (new : MarkedPath (JointEdge before rows) strict a b) :
    ∀ x, a = .value x → ∃ y, b = .value y ∧ MarkedPath before strict x y := by
  induction new with
  | refl a => intro x e; exact ⟨x,e,.refl x⟩
  | @step bit flag a b c edge path ih =>
    intro x hx
    cases edge with
    | value written =>
      cases hx
      obtain ⟨y,hy,hp⟩ := ih _ rfl
      exact ⟨y,hy,.step written hp⟩
    | row _ => cases hx

theorem exact_value_paths_after_rows {V : Type} (before : Bool → V → V → Prop)
    (rows : List (RowKey × RowKey)) (strict : Bool) (x y : V) :
    MarkedPath (JointEdge before rows) strict (.value x) (.value y) ↔
      MarkedPath before strict x y := by
  constructor
  · intro seen
    obtain ⟨target,hy,p⟩ := project_value_path seen x rfl
    cases GraphKey.value.inj hy
    exact p
  · exact augment_value_path

/-- No new strict return on any retained value vertex when row typing is
added to this disjoint graph. The old K2 detector still has to be related
to the value graph at the actual retained method. -/
theorem no_new_strict_value_return {V : Type} (before : Bool → V → V → Prop)
    (p : InputRead) (x : V) :
    MarkedPath (JointEdge before (rosterFlows p)) true (.value x) (.value x) ↔
      MarkedPath before true x x :=
  exact_value_paths_after_rows before (rosterFlows p) true x x

/-- Keeping the value solver's semantics independent of the disjoint row
slots preserves all pairs of solutions, not just witnesses of feasibility. -/
theorem joint_rows_keep_every_value_model {Val : Type} (sourceValue compiledValue : Val → Prop)
    (valueExact : ∀ v, sourceValue v ↔ compiledValue v) (p : InputRead)
    (v : Val) (r : GlobalRows) :
    (sourceValue v ∧ SourceRosterRows p r) ↔
      compiledValue v ∧ r (.seed p.argument.callbackSite) = p.argument.body.seed ∧
      GlobalModel (rosterFlows p) r := by
  rw [valueExact v,roster_model_exact]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
