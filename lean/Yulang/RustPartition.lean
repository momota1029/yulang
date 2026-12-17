import Yulang.RustPublication
import Yulang.RustFinish

/-!
# Contract of the generated component pass

The observable answer is the exact component relation, the dependency
order, and publication iff there is no path to an unfinished call.
The algorithm needs none of this information from its caller.

Start at `guarantee`. Construct a run with `terminates`. See `work`
for the units in the linear upper bound. The first DFS loop has no
counter. Its recorded number of iterations is an output, not fuel.
-/
namespace Yulang.UnifiedInference.SccProjection.Partition

open Kosaraju (finish reverse)
open Kosaraju.RustCollect (State collect)
open Publication (Ready indexOf safe)
open Sweep (Group)

structure Output where
  groups : State
  allowed : Array Bool

def Output.slot (o : Output) := indexOf o.groups

def Output.mayPublish (o : Output) (i : Nat) := safe o.allowed (o.slot i)

structure Verified (g : Graph) (pending : List Nat) (o : Output) : Prop where
  count : o.groups.index.size = g.size
  domains : o.allowed.size = o.groups.members.size
  assigned : ∀ i, i < g.size → o.slot i < o.groups.members.size
  owner : ∀ i, i < g.size → ∀ k, o.slot i = k ↔
    ∃ row, o.groups.members[k]? = some row ∧ i ∈ row
  components : ∀ i j, i < g.size → j < g.size → (o.slot i = o.slot j ↔ Mutual g i j)
  order : ∀ i j, Path g i j → o.slot j ≤ o.slot i
  exact : ∀ i, i < g.size → (o.mayPublish i ↔ Ready g pending i)

def result (g : Graph) (pending order : List Nat) : Output :=
  let st := Kosaraju.RustCollect.run g order
  ⟨st,Publication.Rust.run g (indexOf st) pending st.members.toList⟩

def work (g : Graph) (p : List Nat) (k : Nat) (order : List Nat) (st : State) :=
  (CSR.Rust.program.map (CSR.Rust.Scan.steps g)).sum + k +
  order.length + st.pushes + st.pops + st.scans +
  Publication.Rust.budget g p st.members.toList

def Run (g : Graph) (p : List Nat) (visits : Nat) (out : Output) :=
  ∃ k xs, Kosaraju.Cursor.Pass g k xs ∧ out = result g p xs ∧
    visits = work g p k xs out.groups

variable {g : Graph} {p : List Nat} {i j k m : Nat} {o : Output}

theorem terminates (ok : Bounded g) (p : List Nat) : ∃ m o, Run g p m o := by
  obtain ⟨k,_,h⟩ := Kosaraju.Cursor.total ok
  exact ⟨_,_,k,_,h,rfl,rfl⟩

theorem unique {r : Output} (x : Run g p k r) (y : Run g p m o) : k = m ∧ r = o := by
  obtain ⟨_,_,a,rfl,rfl⟩ := x
  obtain ⟨_,_,b,rfl,rfl⟩ := y
  obtain ⟨rfl,rfl⟩ := Kosaraju.Cursor.unique a b
  exact ⟨rfl,rfl⟩

theorem numbered (ok : Bounded g) (h : Run g p m o) :
    o.groups = collect g ∧
    o.allowed = Publication.Rust.run g (indexOf (collect g)) p (collect g).members.toList ∧
    m ≤ 10 * g.size + 5 * Local.arcCount g + p.length := by
  obtain ⟨k,xs,run,rfl,rfl⟩ := h
  obtain ⟨steps,order,perm⟩ := Kosaraju.Cursor.exact ok run
  have size := perm.length_eq
  rw [List.length_range] at size
  obtain ⟨push,pop,edges⟩ := Kosaraju.RustCollect.linear ok
  have bound := Publication.Rust.linear ok p
  simp only [result,Kosaraju.RustCollect.run_eq _ _ order,work,CSR.Rust.linear,push,pop,edges]
  refine ⟨trivial,trivial,?_⟩
  omega

theorem dependencies (ok : Bounded g) (path : Path g i j) :
    indexOf (collect g) j ≤ indexOf (collect g) i := by
  have edge := (Publication.correct (pending := []) ok (by simp)).2
  induction path with
  | start => exact Nat.le_refl _
  | step _ e ih => exact Nat.le_trans (edge _ (source_lt e) _ e) ih

private theorem connected {gs : List Group} {done : Nat → Prop}
    (order : Sweep.Schedule g done gs) {a : Group} (mem : a ∈ gs)
    (left : i ∈ a.members) (right : j ∈ a.members) : Mutual g i j := by
  induction order with
  | complete => cases mem
  | more ok _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ((ok.exact _).mp left).symm.trans ((ok.exact _).mp right)
    · exact ih rest

theorem components (ok : Bounded g) (hi : i < g.size) (hj : j < g.size) :
    indexOf (collect g) i = indexOf (collect g) j ↔ Mutual g i j := by
  constructor
  · intro same
    obtain ⟨a,loc,x⟩ := (Publication.at_group ok hi _).mp same
    obtain ⟨b,found,y⟩ := (Publication.at_group ok hj _).mp rfl
    rw [loc] at found
    cases found
    exact connected (Kosaraju.schedule ok) (List.mem_of_getElem? loc) x y
  · exact fun reach => Nat.le_antisymm (dependencies ok reach.2) (dependencies ok reach.1)

theorem guarantee (ok : Bounded g) (hp : ∀ i ∈ p, i < g.size) (h : Run g p m o) :
    Verified g p o ∧ m ≤ 10 * g.size + 5 * Local.arcCount g + p.length := by
  obtain ⟨a,b,bound⟩ := numbered ok h
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,bound⟩
  · rw [a,Kosaraju.RustCollect.size ok]
  · rw [a,b,Publication.Rust.implements,Publication.publish_size,Array.length_toList]
  · rw [Output.slot,a]; exact fun _ hi => Publication.index_bound ok hi
  · intro i hi k
    rw [Output.slot,a,← Kosaraju.RustCollect.group_iff ok hi k]
    obtain ⟨_,hit,_⟩ := Kosaraju.RustCollect.assigned ok hi
    simp [indexOf,hit]
  · rw [Output.slot,a]
    exact fun _ _ hi hj => components ok hi hj
  · rw [Output.slot,a]; exact fun _ _ path => dependencies ok path
  · intro u hu
    rw [Output.mayPublish,Output.slot,a,b]
    exact Publication.Rust.publish_iff ok hp hu

end Yulang.UnifiedInference.SccProjection.Partition
