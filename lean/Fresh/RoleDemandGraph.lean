import Fresh.RoleDemand
import Fresh.MonoIndex

/-! Connect §6.3 to the interval graph of one recursive component.
    The source rule uses universal quantification over closed partitions.
    The implementation computes one partition and emits a star per column.
    Column names distinguish positional inputs from associated outputs. -/
namespace Fresh.RoleDemand
open Interval.UnionFlow (Sub Env Ty System Models)

structure Scope where
  sites : Nat → List Nat := fun _ => []
  table : Table := fun _ => ⟨0,[],[]⟩
  needs : Components.Graph := []

inductive Column where
  | input (position : Nat)
  | output (name : Nat)
  deriving DecidableEq

structure Item where
  origin : Id
  column : Column
  bound : Bounds

def fields (d : Table) (x : Id) : List Item :=
  let a := (d x.1).inputs.zipIdx.map fun p => Item.mk x (.input p.2) p.1
  if x.2 = (d x.1).role then
    a ++ (d x.1).outputs.map fun p => Item.mk x (.output p.1) p.2
  else a

theorem from_site {d x v} (m : v ∈ fields d x) : v.origin = x := by
  simp only [fields] at m
  split at m <;> simp only [List.mem_append,List.mem_map] at m
  · rcases m with (⟨_,_,rfl⟩|⟨_,_,rfl⟩) <;> rfl
  · obtain ⟨_,_,rfl⟩ := m
    rfl

namespace Scope
variable (w : Scope) (ids : List Nat)

def expanded := expand w.needs w.table (ids.flatMap w.sites)
def items := (w.expanded ids).flatMap (fields w.table)

def Equal (x y : Item) := x.column = y.column ∧
  ∀ c, Closed w.table (w.expanded ids) c → c x.origin = c y.origin

/-- Even a singleton contributes its lower and upper constraints.
    Equalities are required only within a column of one group. -/
def Holds {α} (s : Env α) :=
  ∀ x ∈ w.items ids, Fits s (s x.bound.center) x.bound ∧
    ∀ y ∈ w.items ids, w.Equal ids x y → s x.bound.center = s y.bound.center

theorem congr {js} (same : ∀ i, i ∈ ids ↔ i ∈ js) {α} (s : Env α) :
    w.Holds ids s ↔ w.Holds js s := by
  have set (x) : x ∈ w.expanded ids ↔ x ∈ w.expanded js := by
    obtain ⟨i,r⟩ := x
    simp only [expanded,expand_exact,List.mem_flatMap,same]
  have cls (c) : Closed w.table (w.expanded ids) c ↔ Closed w.table (w.expanded js) c :=
    ⟨fun h => h.congr set,fun h => h.congr fun i => (set i).symm⟩
  have elems (x) : x ∈ w.items ids ↔ x ∈ w.items js := by
    simp only [items,List.mem_flatMap,set]
  simp only [Holds,Equal,cls,elems]

theorem empty {α} (s : Env α) : ({} : Scope).Holds ids s := by
  simp [Holds,items,expanded,expand]

theorem origin {x} (mem : x ∈ w.items ids) : x.origin ∈ w.expanded ids := by
  obtain ⟨_,m,r⟩ := List.mem_flatMap.mp mem
  rw [from_site r]
  exact m

end Scope

abbrev Key := Id × Column

def Item.key (c : Labels) (x : Item) : Key := (c x.origin,x.column)

open Mono (Index)
def Column.addr : Column → Nat
  | .input i => 2*i
  | .output i => 2*i + 1

theorem Column.inj {a b : Column} : a.addr = b.addr ↔ a = b := by
  constructor
  · intro h
    cases a <;> cases b <;> simp only [addr] at h
    · exact congrArg input (by omega)
    · omega
    · omega
    · exact congrArg output (by omega)
  · exact congrArg addr

abbrev Directory := Index (Index (Index Item))

def columns (t : Directory) (i : Nat) := (t.read i).getD .empty
def row (t : Directory) (r : Id) := ((columns t r.1).read r.2).getD .empty
def get (t : Directory) (k : Key) := (row t k.1).read k.2.addr

def put (t : Directory) (k : Key) (x : Item) :=
  let rows := columns t k.1.1
  let line := (rows.read k.1.2).getD .empty
  t.write k.1.1 (rows.write k.1.2 (line.write k.2.addr x))

theorem get_put (t k x j) : get (put t k x) j = if j = k then some x else get t j := by
  obtain ⟨⟨a,b⟩,c⟩ := k
  obtain ⟨⟨d,e⟩,f⟩ := j
  by_cases h : d = a <;> by_cases i : e = b <;>
    simp [put,get,row,columns,h,i,Column.inj]

/-- One representative per nonempty column. No fresh interval variables. -/
def index (c : Labels) : List Item → Directory
  | [] => .empty
  | x::xs => put (index c xs) (x.key c) x

theorem index_hit (c xs k) {x} (m : x ∈ xs) (e : Item.key c x = k) :
    ∃ y ∈ xs, get (index c xs) k = some y ∧ y.key c = k := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    rw [index,get_put]
    split
    next h => exact ⟨a,.head _,rfl,h.symm⟩
    next h =>
      rcases List.mem_cons.mp m with rfl|m
      · exact False.elim (h e.symm)
      obtain ⟨y,b,q,r⟩ := ih m
      exact ⟨y,.tail _ b,q,r⟩

def pivot (t : Directory) (k : Key) :=
  ((get t k).map fun x => x.bound.center).getD 0

def link (p : Nat) (b : Bounds) :=
  (edges p [b]).filter fun e => e.1 != e.2

theorem link_exact {α} (s : Env α) (p b) :
    (∀ e ∈ link p b, Sub (s e.1) (s e.2)) ↔ Fits s (s p) b := by
  have eq := edges_exact s p [b]
  simp only [List.forall_mem_singleton] at eq
  rw [← eq]
  constructor
  · intro h e m
    by_cases r : e.1 = e.2
    · rw [r]; exact fun _ => id
    exact h e (List.mem_filter.mpr ⟨m,bne_iff_ne.mpr r⟩)
  exact fun h e m => h e (List.mem_filter.mp m).1

namespace Scope
variable (w : Scope) (ids : List Nat)

def labels := (group w.table (w.expanded ids)).labels

def graph : Components.Graph :=
  let sites := w.expanded ids
  let c := (group w.table sites).labels
  let xs := sites.flatMap (fields w.table)
  let t := index c xs
  xs.flatMap fun x => link (pivot t (x.key c)) x.bound

theorem key_iff {x y} (hx : x ∈ w.items ids) (hy : y ∈ w.items ids) :
    x.key (w.labels ids) = y.key (w.labels ids) ↔ w.Equal ids x y := by
  rw [Item.key,Item.key,Prod.mk.injEq,labels,exact (w.origin ids hx) (w.origin ids hy),and_comm]
  rfl

theorem graph_exact {α} (s : Env α) :
    (∀ e ∈ w.graph ids, Sub (s e.1) (s e.2)) ↔ w.Holds ids s := by
  have cols : (w.expanded ids).flatMap (fields w.table) = w.items ids := rfl
  have select : (group w.table (w.expanded ids)).labels = w.labels ids := rfl
  simp only [graph,cols,select,List.forall_mem_flatMap,link_exact]
  constructor
  · intro h x m
    have ok := h x m
    refine ⟨by rw [ok.1]; exact ok,?_⟩
    intro y n eq
    rw [ok.1,(h y n).1,(w.key_iff ids m n).mpr eq]
  · intro h x m
    obtain ⟨y,n,hit,eq⟩ := index_hit (w.labels ids) _ _ m rfl
    have same := (h y n).2 x m ((w.key_iff ids n m).mp eq)
    simp only [pivot,hit,Option.map_some,Option.getD_some,same]
    exact (h x m).1

def attach {α} (g : System α) : System α :=
  {g with edges := w.graph ids ++ g.edges}

theorem attach_exact {α} (g : System α) (s : Env α) :
    Models (w.attach ids g) s ↔ Models g s ∧ w.Holds ids s := by
  rw [← w.graph_exact]
  exact ⟨fun h => ⟨⟨h.seed,fun e m => h.step e (List.mem_append_right _ m),h.cap⟩,
    fun e m => h.step e (List.mem_append_left _ m)⟩,
    fun ⟨h,more⟩ => ⟨h.seed,fun e m => (List.mem_append.mp m).elim (more e) (h.step e),h.cap⟩⟩

/-- Includes inherited input occurrences. Output names have a distinct
    namespace per role. Repeated names are charged once per occurrence. -/
def size := ((w.items ids).map fun x => 2 + x.bound.lo.length + x.bound.hi.length).sum

theorem graph_bound : (w.graph ids).length ≤ w.size ids := by
  have bound (c t) (xs : List Item) :
      (xs.flatMap fun x => link (pivot t (x.key c)) x.bound).length ≤
      (xs.map fun x => 2 + x.bound.lo.length + x.bound.hi.length).sum := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      have one : (link (pivot t (x.key c)) x.bound).length ≤
          2 + x.bound.lo.length + x.bound.hi.length := by
        refine Nat.le_trans (List.length_filter_le ..) ?_
        simp [edge_count]
      rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      exact Nat.add_le_add one ih
  exact bound _ _ _

/-- Every bound of a merged column is witnessed at the same type.
    The witness is the actual type at the source occurrence. -/
theorem common {α} {s : Env α} (ok : w.Holds ids s) {x} (mem : x ∈ w.items ids) :
    ∀ y ∈ w.items ids, x.key (w.labels ids) = y.key (w.labels ids) →
      Fits s (s x.bound.center) y.bound := by
  intro y n eq
  rw [(ok x mem).2 y n ((w.key_iff ids mem n).mp eq)]
  exact (ok y n).1

end Scope
end Fresh.RoleDemand
