import Fresh.LogicSplit
import Fresh.UnionOpenSpine

/-! §3.2, §5.2. List-valued continuation results. Appending two
    nonempty sequences creates a single shared node. Materialization
    reads chunks from left to right with an explicit pending stack. -/
namespace Fresh.ScriptList
open Effect Effect.Logic
variable {α : Type} {n : Nat}

inductive Chunk (α : Type) where
  | leaf (items : List α)
  | link (count : Nat) (l r : Chunk α)

namespace Chunk

def items : Chunk α → List α
  | .leaf xs => xs
  | .link _ l r => l.items ++ r.items

def count : Chunk α → Nat
  | .leaf xs => xs.length
  | .link n _ _ => n

def valid : Chunk α → Prop
  | .leaf _ => True
  | .link n l r => l.valid ∧ r.valid ∧ 0 < l.count ∧ 0 < r.count ∧ n = l.count + r.count

theorem length (t : Chunk α) (h : t.valid) : t.items.length = t.count := by
  induction t with
  | leaf => rfl
  | link _ l r a b =>
    obtain ⟨hl,hr,_,_,e⟩ := h
    simp [items,count,e,a hl,b hr]

def append (l r : Chunk α) :=
  if l.count = 0 then r else if r.count = 0 then l else .link (l.count+r.count) l r

theorem append_valid {l r : Chunk α} (a : l.valid) (b : r.valid) :
    (append l r).valid := by
  unfold append
  split
  · exact b
  split
  · exact a
  · exact ⟨a,b,by omega,by omega,rfl⟩

theorem append_items {l r : Chunk α} (a : l.valid) (b : r.valid) :
    (append l r).items = l.items ++ r.items := by
  unfold append
  split
  · next h => simp [List.length_eq_zero_iff.mp ((length l a).trans h)]
  split
  · next h => simp [List.length_eq_zero_iff.mp ((length r b).trans h)]
  · rfl

def nodes : Chunk α → Nat
  | .leaf _ => 1
  | .link _ l r => 1 + l.nodes + r.nodes

theorem linear (t : Chunk α) (ok : t.valid) :
    t.nodes ≤ if t.count = 0 then 1 else 2 * t.count - 1 := by
  induction t with
  | leaf xs => by_cases h : xs.length = 0 <;> simp [nodes,count,h] <;> omega
  | link n l r a b =>
    obtain ⟨hl,hr,pl,pr,e⟩ := ok
    specialize a hl
    specialize b hr
    rw [ite_eq_right (Nat.ne_of_gt pl)] at a
    rw [ite_eq_right (Nat.ne_of_gt pr)] at b
    rw [nodes,count,ite_eq_right (show n ≠ 0 by omega)]
    omega

def work (todo : List (Chunk α)) := (todo.map nodes).sum

def flatten : List (Chunk α) → List α
  | [] => []
  | .leaf xs :: more => xs ++ flatten more
  | .link _ l r :: more => flatten (l::r::more)
termination_by todo => work todo
decreasing_by all_goals simp [work,nodes] <;> omega

theorem flatten_exact (todo : List (Chunk α)) :
    flatten todo = todo.flatMap items := by
  induction todo using flatten.induct with
  | case1 => simp [flatten]
  | case2 xs more h => rw [flatten,h]; rfl
  | case3 n l r more h => rw [flatten,h]; simp [items]

theorem index (t : Chunk α) (i : Nat) : (flatten [t])[i]? = t.items[i]? := by
  simp [flatten_exact]

def height : Chunk α → Nat
  | .leaf _ => 1
  | .link _ l r => 1 + max l.height r.height

/-- Number of inspected nodes and the result of a single lookup.
    Stored sizes permit skipping the unused side without flattening it. -/
def seek : Chunk α → Nat → Nat × Option α
  | .leaf xs, i => (1,xs[i]?)
  | .link _ l r, i =>
    let next := if i < l.count then l.seek i else r.seek (i-l.count)
    (1+next.1,next.2)

theorem seek_exact (t : Chunk α) (h : t.valid) (i : Nat) :
    (t.seek i).2 = (flatten [t])[i]? ∧ (t.seek i).1 ≤ t.height := by
  rw [index]
  induction t generalizing i with
  | leaf => exact ⟨rfl,Nat.le_refl _⟩
  | link n l r a b =>
    obtain ⟨hl,hr,_⟩ := h
    have len := length l hl
    by_cases lt : i < l.count
    · obtain ⟨read,cost⟩ := a hl i
      simp only [seek,lt,ite_true,items,List.getElem?_append_left (show i < l.items.length by omega),height]
      exact ⟨read,by omega⟩
    · obtain ⟨read,cost⟩ := b hr (i-l.count)
      simp only [seek,ite_eq_right lt,items,List.getElem?_append_right (show l.items.length ≤ i by omega),len,height]
      exact ⟨read,by omega⟩

def fits (p : α → Prop) (t : Chunk α) := ∀ x ∈ t.items, p x

theorem append_fits {l r : Chunk α} (a : l.valid) (b : r.valid) (p : α → Prop) :
    (append l r).fits p ↔ l.fits p ∧ r.fits p := by
  simp only [fits,append_items a b,List.mem_append]
  exact ⟨fun h => ⟨fun x e => h x (.inl e),fun x e => h x (.inr e)⟩,
    fun ⟨u,v⟩ x e => e.elim (u x) (v x)⟩

end Chunk

abbrev Buffer (α : Type) := {t : Chunk α // t.valid}

def merge (l r : Buffer α) : Buffer α :=
  ⟨.append l.val r.val,Chunk.append_valid l.property r.property⟩

def read (x : Buffer α) := Chunk.flatten [x.val]

theorem read_merge (l r : Buffer α) : read (merge l r) = read l ++ read r := by
  simp [read,merge,Chunk.flatten_exact,Chunk.append_items l.property r.property]

open Interval.UnionFlow Interval.UnionFlow.OpenFlow Interval.UnionFlow.OpenFlow.Builder

/-- One center constrains both sides of a concatenation. This result
    keeps the tails invariant, even for an empty branch. -/
theorem center (l r : Buffer (Nat × α)) (s : Interval.UnionFlow.Env α) (i : Nat) :
    Spine i s never ((read (merge l r)).map fun v => .fixed v.1 v.2) (s i) ↔
    Spine i s never ((read l).map fun v => .fixed v.1 v.2) (s i) ∧
    Spine i s never ((read r).map fun v => .fixed v.1 v.2) (s i) := by
  simp only [read_merge,spine_exact,Provides,List.map_append,List.forall_mem_append,eq_self,true_and]

def collect (s : Search n) : Trace n α → Trace n (Buffer α)
  | .ret v => .ret ⟨.leaf [v], trivial⟩
  | .ask o x k =>
    if o = s.pick then
      (collect s (k 0)).bind fun l => (collect s (k 1)).bind fun r => .ret (merge l r)
    else if o = s.reject then .ret ⟨.leaf [],trivial⟩
    else .ask o x fun i => collect s (k i)

theorem all_paths (s : Search n) (t : Trace n α) :
    (collect s t).bind (fun b => .ret (read b)) = Logic.collect s t := by
  induction t with
  | ret v => simp [collect,Logic.collect,Trace.bind,read,Chunk.flatten_exact,Chunk.items]
  | ask o x k ih =>
    rw [collect,Logic.collect]
    split
    · rw [Logic.append,← ih 0,← ih 1]
      simp only [Trace.assoc,Trace.bind,read_merge]
    split
    · simp [Trace.bind,read,Chunk.flatten_exact,Chunk.items]
    · simp only [Trace.bind,ih]

end Fresh.ScriptList
