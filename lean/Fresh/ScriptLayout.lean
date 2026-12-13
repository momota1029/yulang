import Fresh.UnionReach

/-! Representation selection for delayed script registers. The element
    type of a list and the union of possible scalar results are solved
    separately. Equality of representations is symmetric, even when
    the flow of values through a call is directed. -/
namespace Fresh.ScriptLayout
open Components Interval.UnionFlow

structure Constraints where
  lists : List Nat
  scalars : List Nat
  same : Graph

def graph (c : Constraints) : Graph :=
  c.same ++ c.same.map (fun e => (e.2,e.1))

/-- true is a sequence register, false a scalar register. -/
def Valid (c : Constraints) (r : Nat → Bool) : Prop :=
  (∀ i ∈ c.lists, r i = true) ∧
  (∀ i ∈ c.scalars, r i = false) ∧
  ∀ i j, (i,j) ∈ c.same → r i = r j

def mark (c : Constraints) (i : Nat) := decide (i ∈ reach (graph c) c.lists)

theorem forced (c : Constraints) (r : Nat → Bool) (valid : Valid c r) :
    ∀ i, mark c i = true → r i = true := by
  intro i hit
  have step : ∀ x y, (x,y) ∈ graph c → r x = true → r y = true := by
    intro x y e
    rcases List.mem_append.mp e with m | m
    · rw [valid.2.2 x y m]; exact id
    · obtain ⟨⟨a,b⟩,pair,eq⟩ := List.mem_map.mp m
      cases eq
      rw [valid.2.2 a b pair]; exact id
  exact least (p := fun j => r j = true) step [] c.lists (by simp) valid.1 i
    (of_decide_eq_true hit)

theorem equal (c : Constraints) (i j : Nat) (e : (i,j) ∈ c.same) :
    mark c i = mark c j := by
  obtain ⟨_,_,cl⟩ := finish (graph c) [] c.lists (by simp)
  have eq : i ∈ reach (graph c) c.lists ↔ j ∈ reach (graph c) c.lists :=
    ⟨fun m => cl i m j (List.mem_append_left _ e),
      fun m => cl j m i (List.mem_append_right _
        (List.mem_map.mpr ⟨(i,j),e,rfl⟩))⟩
  simp only [mark,eq]

def accepts (c : Constraints) := c.scalars.all fun i => !(mark c i)

theorem complete (c : Constraints) :
    accepts c = true ↔ ∃ r, Valid c r := by
  simp only [accepts,List.all_eq_true,Bool.not_eq_true']
  constructor
  · intro misses
    obtain ⟨_,base,_⟩ := finish (graph c) [] c.lists (by simp)
    exact ⟨mark c,fun _ m => decide_eq_true (base m),misses,equal c⟩
  · rintro ⟨r,h⟩ i m
    exact Bool.eq_false_iff.mpr fun hit =>
      Bool.false_ne_true ((h.2.1 i m).symm.trans (forced c r h i hit))

inductive Operation where
  | copy | add | select | showValue
  deriving DecidableEq, Repr

structure Site where
  reg : Nat
  op : Operation

inductive Code where
  | scalar (op : Operation)
  | alias | append | pick | display
  deriving DecidableEq, Repr

def lower (r : Nat → Bool) (s : Site) :=
  if r s.reg then match s.op with
  | .copy => Code.alias
  | .add => .append
  | .select => .pick
  | .showValue => .display
  else Code.scalar s.op

def specialize (c : Constraints) (jobs : List Site) : Option (List Code) :=
  if accepts c then some (jobs.map (lower (mark c))) else none

theorem exact (c : Constraints) (jobs : List Site) (image : List Code) :
    specialize c jobs = some image ↔
      Valid c (mark c) ∧ image = jobs.map (lower (mark c)) := by
  unfold specialize
  split
  · rename_i h
    have ok : Valid c (mark c) := by
      obtain ⟨_,base,_⟩ := finish (graph c) [] c.lists (by simp)
      simp only [accepts,List.all_eq_true,Bool.not_eq_true'] at h
      exact ⟨fun _ m => decide_eq_true (base m),h,equal c⟩
    simp [ok,eq_comm]
  · rename_i h
    have no : ¬Valid c (mark c) := fun v => h ((complete c).mpr ⟨_,v⟩)
    simp [no]

/-- Count worklist pops, scalar checks, and the instruction selection
    pass. Each equality contributes two adjacency entries. -/
theorem bound (c : Constraints) (jobs : List Site) :
    (walk (graph c) [] c.lists).pops + c.scalars.length +
      (jobs.map (lower (mark c))).length ≤
      c.lists.length + 2 * c.same.length + c.scalars.length + jobs.length := by
  have h := linear (graph c) c.lists
  rw [show (graph c).length = c.same.length + c.same.length by simp [graph]] at h
  rw [List.length_map]
  omega

end Fresh.ScriptLayout
