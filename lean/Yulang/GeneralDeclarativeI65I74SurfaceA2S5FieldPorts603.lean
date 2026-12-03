import Yulang.GeneralDeclarativeI65I74SurfaceA2S5FieldLayout603

/-! Mechanical port translation for the exact finite solver ingress.
The saturated cache is a different object. In particular its identity
edges are not edges of the authored constraint tape. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open S4
open SurfaceA1Goal570 (returned rhsType itemType)

def translateLocalEdge (layout : FieldLayout) {n : Nat}
    (e : NestedValueSolver.Edge n) : Option (Nat × Nat) := do
  let src ← layout.ports[e.1.val]?
  let dst ← layout.ports[e.2.val]?
  return (src,dst)

theorem local_solver_ingress_translates_exactly_to_stamped_ordered_raw_edges
    (i q : Nat) :
    Kernel.twoEdges.mapM (translateLocalEdge (.unaliased i)) =
      some (FieldLayout.unaliased i).orderedEdges ∧
    Kernel.threeEdges.mapM (translateLocalEdge (.aliased i q)) =
      some (FieldLayout.aliased i q).orderedEdges :=
  ⟨rfl,rfl⟩

theorem authored_s2_edges_never_use_a_reflexive_physical_port
    {f : File} {q : Nat} {c : Call} {p : S2.Prefix}
    (pre : S2.ExactPrefix f q c p) (x : Nat) :
    (x,x) ∉ p.edges := by
  intro loop
  have written := (pre.2.2.2.2.1 (x,x)).mp loop
  rcases written with ⟨i,r,orig,eq⟩ | ⟨i,r,n,a,earlier,orig,op,method,side⟩
  · have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    simp only [rhsType,returned] at a b
    omega
  · rcases side with eq | eq
    · have a := congrArg Prod.fst eq
      have b := congrArg Prod.snd eq
      simp only [returned,itemType] at a b
      omega
    · have a := congrArg Prod.fst eq
      have b := congrArg Prod.snd eq
      simp only [returned,itemType] at a b
      omega

/-- The coalescer's alias-cache loop projects to the physical call
item, but does not prove an authored return path or an actual read. -/
theorem saturated_alias_cache_self_edge_is_not_an_authored_ingress_edge
    {f : File} {q : Nat} {c : Call} {p : S2.Prefix}
    (pre : S2.ExactPrefix f q c p) (i : Nat) :
    ((2,2) : NestedValueSolver.Edge 3) ∈ Kernel.threeCache ∧
    translateLocalEdge (.aliased i q) ((2,2) : NestedValueSolver.Edge 3) =
      some (itemType q,itemType q) ∧ (itemType q,itemType q) ∉ p.edges :=
  ⟨by decide,rfl,authored_s2_edges_never_use_a_reflexive_physical_port pre _⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
