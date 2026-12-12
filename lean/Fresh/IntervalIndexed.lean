import Fresh.IntervalIndexedBound

/-!
Incremental interval closure. A client may extend a finished graph
with any batch, retaining the index, marks and accumulated work.
-/
namespace Fresh.Interval.Indexed
open Refine

structure Closed (cs : Constraints) where
  g : Graph
  s : Stack
  inv : Inv cs g s
  empty : s.todo = []

def initial : Closed [] where
  g := ⟨fun _ => [],fun _ => [],[]⟩
  s := ⟨fun _ => false,[],0⟩
  inv := by
    constructor
    · constructor <;> simp
    · constructor <;> simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · rfl
  empty := rfl

private def drain (cs : Constraints) (g : Graph) (s : Stack) (v : Inv cs g s) :
    Closed cs :=
  match h : s.todo with
  | [] => ⟨g,s,v,h⟩
  | (x,y)::rest => drain cs (g.add x y) (next g s x y rest) (v.step h)
termination_by (nodes cs).length * ((nodes cs).length - 1) - g.done.length
decreasing_by
  have cap := (v.step h).cap
  simp only [Graph.add,List.length_cons] at cap ⊢
  omega

variable {cs : Constraints}

def Closed.extend (c : Closed cs) (extra : Constraints) : Closed (cs ++ extra) :=
  drain _ c.g (c.s.feed extra) (c.inv.extend extra)

def build (cs : Constraints) : Closed cs :=
  drain cs initial.g (initial.s.feed cs) (initial.inv.extend cs)

def batches : (xs : List Constraints) → Closed xs.flatten
  | [] => initial
  | x::xs => run (build x) xs
where
  run {es} (c : Closed es) : (ys : List Constraints) → Closed (es ++ ys.flatten)
    | [] => by simpa using c
    | y::ys => by simpa using run (c.extend y) ys

namespace Closed
variable (c : Closed cs)

theorem exact (x y : I) :
    (x ∈ nodes cs ∧ (x = y ∨ (x,y) ∈ c.g.done)) ↔ (x,y) ∈ saturate cs := by
  rw [saturate_iff]
  constructor
  · rintro ⟨m,rfl | edge⟩
    · exact .refl m
    · exact c.inv.done edge
  · exact fun d => ⟨d.valid.1,c.inv.complete c.empty d⟩

theorem edge (x y : I) :
    (x,y) ∈ c.g.done ↔ (x,y) ∈ saturate cs ∧ x ≠ y := by
  rw [saturate_iff]
  exact ⟨fun h => ⟨c.inv.done h,c.inv.strict _ h⟩,
    fun ⟨d,ne⟩ => (c.inv.complete c.empty d).resolve_left ne⟩

theorem lower (x y : I) (mem : y ∈ nodes cs) :
    x ∈ y :: c.g.lower y ↔ (x,y) ∈ saturate cs := by
  rw [List.mem_cons,c.inv.rows.lo,← c.exact]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  rcases h with rfl | edge
  · exact mem
  · exact (c.inv.done edge).valid.1

theorem upper (x y : I) (mem : x ∈ nodes cs) :
    y ∈ x :: c.g.upper x ↔ (x,y) ∈ saturate cs := by
  rw [List.mem_cons,c.inv.rows.hi,← c.exact,eq_comm (a := y),and_iff_right mem]

theorem cost :
    c.s.trials = cs.length + volume c.g.upper c.g.done := c.inv.work

theorem bound :
    c.g.done.length ≤ (nodes cs).length * ((nodes cs).length - 1) ∧
    c.s.trials ≤ cs.length + c.g.done.length * ((nodes cs).length + 1) :=
  ⟨c.inv.cap,c.inv.bound⟩

end Closed

end Fresh.Interval.Indexed
