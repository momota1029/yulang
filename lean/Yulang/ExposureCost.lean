import Yulang.ExposureMoves

/-!
# Work in the original graph

The reference relation may inspect the same ancestor cones repeatedly.
Count adjacency entries with multiplicity, before computing any closure.
A visit to a port reads only the families of the selected mode. Costs
below count the two bit-stack pops, the upper stack pops and the upper
predecessor reads. They do not charge for indexing maps or scanning the
top-level receiver list.
-/
namespace Yulang.UnifiedInference.SccProjection.Exposure

def fields : Shape → Nat
  | .atom => 1
  | .arrow _ _ _ => 4
  | .child _ => 2
  | .product all exposed => all.length + exposed.length

def width (p : Port) : Nat := p.before.length + p.bounds.length + fields p.shape

def entries (g : Layout) := (g.toList.map width).sum
def predecessors (g : Layout) := (g.toList.map (·.before.length)).sum

private def degree (g : Graph) (i : Nat) := (next g i).length

private theorem degrees (g : Graph) :
    Local.arcCount g = ((List.range g.size).map (degree g)).sum := by
  rw [← Local.edge_count, Components.edges, List.length_flatMap]
  simp only [List.length_map]
  rfl

private theorem triple (g : Layout) (i : Nat) (h : i < g.size) :
    degree (expanded g) (3*i) + degree (expanded g) (3*i+1) +
      degree (expanded g) (3*i+2) = width (read g i) := by
  change degree _ (key (Native.site .pos i)) + degree _ (key (Native.site .neg i)) +
    degree _ (key (Native.site .pred i)) = _
  simp only [degree,Native.adjacent g i h, List.length_map,Native.move_eq]
  cases v : (read g i).shape <;>
    simp [work,direct,v,Native.site,width,fields] <;> omega

private theorem totals (g : Layout) (n : Nat) (lt : n ≤ g.size) :
    ((List.range (3*n)).map (degree (expanded g))).sum =
    ((List.range n).map fun i => width (read g i)).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := triple g n lt
    rw [Nat.mul_succ, List.range_succ, List.range_succ, List.range_succ, List.range_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero, ih (Nat.le_of_succ_le lt)]
    omega

theorem exact_entries (g : Layout) : Local.arcCount (expanded g) = entries g := by
  rw [degrees,size,totals g _ (Nat.le_refl _),entries]
  apply congrArg List.sum
  refine List.ext_getElem (by simp) ?_
  intro i h _
  have hi : i < g.size := by simpa using h
  simp [read,hi]

theorem exact_predecessors (g : Layout) :
    Local.arcCount (sources g) = predecessors g := by
  simp [Local.arcCount,sources,predecessors,List.map_map,Function.comp_def]

def costItems (g : Layout) (m p : Nat) (xs : List Nat) :=
  m + p + xs.length + Upper.Rust.reads (sources g) xs

theorem linear {g : Layout} {m p : Nat} {xs : List Nat} (h : Limit g m p xs) :
    costItems g m p xs ≤ 16*g.size + 2*entries g + 22*predecessors g := by
  have hs : (sources g).size = g.size := by simp [sources]
  simp only [Limit, WeakDisplays.Rust.Work, exact_entries,exact_predecessors,hs] at h
  unfold costItems
  omega

theorem Replay.linear_work {t : Trial} (ok : check t) :
    costItems t.layout t.count t.result.pops t.result.order ≤
      16*t.layout.size + 2*entries t.layout + 22*predecessors t.layout :=
  linear (cost_and_outcome ok).2

end Yulang.UnifiedInference.SccProjection.Exposure
