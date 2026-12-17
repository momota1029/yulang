import Yulang.ExposurePrune
import Yulang.SccRegion

/-!
# Signed interface observations from any number of value roots

The old definition allows arbitrary paths through inherited product
bounds. A sparse stack can discover the same set while expanding each
producer only once. Clients may inspect the signs and the order of
first discovery. Equivalence with the old path rule deliberately
permits a permutation of the callbacks.
-/
namespace Yulang.UnifiedInference.SccProjection.Exposure.Sparse

def node (i : Nat) := key (.inspect (i,true))

def observe (k : Nat) : Option Position :=
  match unpack k with
  | .inspect x => some x
  | .follow _ => none

theorem observed_iff (k : Nat) (x : Position) :
    observe k = some x ↔ key (.inspect x) = k := by
  constructor
  · rw [← key_unpack k]
    simp only [observe,unpack_key]
    cases unpack k <;> simp_all
  · rintro rfl
    simp [observe]

def Report (g : Layout) (xs : List Nat) (ys : List Position) :=
  ys.Nodup ∧ ∀ x, x ∈ ys ↔ ∃ s ∈ xs,
    BoundaryShape.Path (BoundaryShape.InterfaceEdge (reference g)) (s,true) x

theorem Report.perm {g : Layout} {xs : List Nat} {ys zs : List Position}
    (a : Report g xs ys) (b : Report g xs zs) : ys.Perm zs :=
  (List.perm_ext_iff_of_nodup a.1 b.1).mpr fun x => (a.2 x).trans (b.2 x).symm

def graph (g : Layout) (skip : Bool) := expanded (layout g skip)
def visits (g : Layout) (skip : Bool) (xs : List Nat) :=
  Region.explore (graph g skip) (xs.map node)
def cost (g : Layout) (skip : Bool) (xs : List Nat) :=
  Region.charges (graph g skip) (xs.map node)
def order (g : Layout) (skip : Bool) (xs : List Nat) :=
  (visits g skip xs).filterMap observe

def Run (g : Layout) (skip : Bool) (xs : List Nat) (n : Nat) (trace : List Nat) :=
  Region.Stack (graph g skip) ∅ (xs.map node).reverse [] n trace

variable {g : Layout} {skip : Bool} {xs : List Nat}
    (ok : Valid g) (hs : ∀ s ∈ xs, s < g.size) (can : skip = true → Empty g)

include ok in
theorem bounded : Bounded (graph g skip) := expanded_bounded (valid ok skip)

include hs in
theorem starts : Region.Starts (graph g skip) (xs.map node) := by
  intro i h
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp h
  simp only [graph,Exposure.size,size,node,key_lt,index]
  exact hs s m

include ok hs

theorem trace_iff {n : Nat} {ys : List Nat} :
    Run g skip xs n ys ↔ n = cost g skip xs ∧ ys = visits g skip xs :=
  Region.stack_iff (bounded ok) (starts hs)

theorem once : (order g skip xs).Nodup := by
  have h := (Region.coverage (bounded (skip := skip) ok) (starts hs)).once
  apply List.Pairwise.filterMap observe _ h
  intro i j ne x hi y hj he
  subst y
  exact ne (((observed_iff _ _).mp hi).symm.trans ((observed_iff _ _).mp hj))

theorem exact_cost : cost g skip xs = xs.length +
    ((visits g skip xs).flatMap (next (graph g skip))).length := by
  simpa only [List.length_map,visits,cost] using
    (Region.coverage (bounded (skip := skip) ok) (starts hs)).count

theorem linear : cost g skip xs ≤ xs.length + entries g := by
  have bound := Region.charges_bound (bounded (skip := skip) ok) (starts hs)
  rw [List.length_map,graph,exact_entries] at bound
  exact Nat.le_trans bound (Nat.add_le_add_left (width_le g skip) _)

include can

theorem report : Report g xs (order g skip xs) := by
  refine ⟨once ok hs,fun x => ?_⟩
  have visited := (Region.coverage (bounded (skip := skip) ok) (starts hs)).exact
  have member : x ∈ order g skip xs ↔ key (.inspect x) ∈ visits g skip xs := by
    simp [order,observed_iff]
  rw [member,visits,visited]
  have both (s : Nat) : Path (graph g skip) (node s) (key (.inspect x)) ↔
      BoundaryShape.Path (BoundaryShape.InterfaceEdge (reference g)) (s,true) x := by
    rw [← interface_iff ok, visible_iff ok]
    unfold graph node
    rw [visible_iff (valid ok skip)]
    unfold Visible
    rw [edges g skip can]
  simp only [Region.From,List.mem_map]
  constructor
  · rintro ⟨i,⟨s,h,rfl⟩,w⟩
    exact ⟨s,h,(both s).mp w⟩
  · rintro ⟨s,h,w⟩
    exact ⟨node s,⟨s,h,rfl⟩,(both s).mpr w⟩

theorem implements {n : Nat} {trace : List Nat} (run : Run g skip xs n trace) :
    Report g xs (trace.filterMap observe) ∧
      n = xs.length + (trace.flatMap (next (graph g skip))).length ∧
      n ≤ xs.length + entries g := by
  obtain ⟨rfl,rfl⟩ := (trace_iff ok hs).mp run
  exact ⟨report ok hs can, exact_cost ok hs, linear ok hs⟩

end Yulang.UnifiedInference.SccProjection.Exposure.Sparse
