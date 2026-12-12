import Fresh.IntervalProjectionCost
import Fresh.IntervalMemoCost

/-!
Budget both children when an arrow is expanded, even if the first
one fails. Charge the entire root list even on early return.
-/
namespace Fresh.Interval.Indexed.Projection
open Refine Rigid.Memo

def children (v : Rigid.Labels) (s : Span) : List Request :=
  match s.hi with
  | .field k a :: _ => [if v k then seed a else follow s false]
  | .arr .. :: _ => [follow s true, follow s false]
  | _ => []

def requests (v : Rigid.Labels) (cs : Constraints) :=
  (roots v (graph cs)).map seed ++
    (scan v (graph cs)).store.table.flatMap fun p => children v p.1

variable {cs : Constraints} (c : Closed cs)

theorem children_eq (v s) :
    ((children v s).map fun q => q.eval c) =
      match view v (graph cs) s with
      | .leaf _ => []
      | .field _ _ a => [a.val]
      | .arr a b => [a.val,b.val] := by
  cases e : s.hi with
  | nil => simp [children,view,e]
  | cons x xs =>
    cases x <;> simp [children,view,e,step_eq,Rigid.Memo.follow]
    split <;> simp [start,root_eq,step_eq]

def reads (q : Request) :=
  (entries c false q.lo).length + (entries c true q.hi).length

def sorts (q : Request) :=
  (rigid c false q.lo).length + (rigid c true q.hi).length

theorem request_count (v cs) :
    (requests v cs).length ≤ (nodes cs).length + 2 * (scan v (graph cs)).store.table.length := by
  have h (xs : List (Span × Option Input)) :
      (xs.flatMap fun p => children v p.1).length ≤ 2 * xs.length := by
    induction xs with
    | nil => simp
    | cons p ps ih =>
      have one : (children v p.1).length ≤ 2 := by
        unfold children
        split <;> simp
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ, Nat.add_comm _ 2]
      exact Nat.add_le_add one ih
  rw [requests,List.length_append,List.length_map]
  refine Nat.add_le_add ?_ (h _)
  unfold roots
  split
  · exact Nat.le_refl _
  · exact List.length_filter_le _ _

theorem scan_cost (v) :
    let n := (nodes cs).length
    let queries := requests v cs
    let count := n + 2 * (scan v (graph cs)).store.table.length
    (queries.map (reads c)).sum ≤ count * (2 * (n + c.g.done.length)) ∧
    (queries.map (sorts c)).sum ≤ count * (2 * n) := by
  have sum (xs : List Request) (f : Request → Nat) (k : Nat) (bound : ∀ x, f x ≤ k) :
      (xs.map f).sum ≤ xs.length * k := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * k)]
      exact Nat.add_le_add (bound x) ih
  dsimp only
  constructor
  · refine Nat.le_trans (sum _ _ _ ?_) (Nat.mul_le_mul_right _ (request_count v cs))
    intro q
    have side (up xs) : (entries c up xs).length ≤ (nodes cs).length + c.g.done.length :=
      Nat.le_trans (entries_bound c up xs) (Nat.add_le_add_right (keys_bound _ _).2 _)
    rw [Nat.two_mul]
    exact Nat.add_le_add (side _ _) (side _ _)
  · refine Nat.le_trans (sum _ _ _ ?_) (Nat.mul_le_mul_right _ (request_count v cs))
    intro q
    rw [Nat.two_mul]
    exact Nat.add_le_add (rigid_bound c _ _).2 (rigid_bound c _ _).2

end Fresh.Interval.Indexed.Projection
