import Fresh.IntervalPairLogic

/-!
Each fact is expanded once. A binary rule fires on the later of
its two premises. A duplicate costs one queue removal.
-/
namespace Fresh.Interval.Rigid.Pair
open Refine

def fire (v : Labels) (seen : List Fact) (a : Fact) :=
  unary v a ++ (a :: seen).flatMap fun b => combine a b ++ combine b a

structure Trace where
  facts : List Fact
  pops : Nat

def tick (r : Trace) : Trace := ⟨r.facts,r.pops+1⟩

def run (v : Labels) (left : Nat) (seen : List Fact) : List Fact → Trace
  | [] => ⟨seen,0⟩
  | a::todo =>
    if a ∈ seen then tick (run v left seen todo)
    else match left with
    | 0 => ⟨seen,1⟩
    | k+1 => tick (run v k (a::seen) (fire v seen a ++ todo))
termination_by todo => (left,todo.length)

def limit (cs : Constraints) := 2 * (nodes cs).length * (nodes cs).length

def compute (v cs) := run v (limit cs) [] (seeds cs)

variable {cs : Constraints} {v : Labels} {P : Fact → Prop} {a : Fact}
  {seen todo : List Fact} {k : Nat}

theorem Closed.fire (h : Closed v cs P) (ha : P a) (prev : ∀ b ∈ seen, P b) :
    ∀ t ∈ Pair.fire v seen a, P t := by
  intro t m
  rcases List.mem_append.mp m with one | two
  · exact h.one ha t one
  obtain ⟨b,f,e⟩ := List.mem_flatMap.mp two
  have hb : P b := (List.mem_cons.mp f).elim (fun eq => eq ▸ ha) (prev b)
  exact (List.mem_append.mp e).elim (h.two ha hb t) (h.two hb ha t)

theorem least (h : Closed v cs P) (k : Nat) (seen todo : List Fact)
    (past : ∀ x ∈ seen, P x) (future : ∀ x ∈ todo, P x) :
    ∀ x ∈ (run v k seen todo).facts, P x := by
  cases todo with
  | nil => rw [run.eq_def]; exact past
  | cons a todo =>
    have ha := future a (.head _)
    have later : ∀ x ∈ todo, P x := fun x p => future x (.tail _ p)
    rw [run.eq_def]
    dsimp only
    split
    · exact least h k seen todo past later
    cases k with
    | zero => exact past
    | succ k =>
      apply least h k (a::seen) (fire v seen a ++ todo)
      · exact fun x p => (List.mem_cons.mp p).elim (fun eq => eq ▸ ha) (past x)
      · exact fun x p => (List.mem_append.mp p).elim (h.fire ha past x) (later x)
termination_by (k,todo.length)

theorem computed (h : Closed v cs P) : ∀ t ∈ (compute v cs).facts, P t :=
  least h _ _ _ (by simp) h.seed

private def space (cs : Constraints) :=
  (nodes cs).flatMap fun x => (nodes cs).flatMap fun y => [Fact.le x y, Fact.joint x y]

theorem cap (nodup : seen.Nodup) (live : ∀ x ∈ seen, Inside cs x) :
    seen.length ≤ limit cs := by
  have sub : seen ⊆ space cs := by
    intro x m
    have h := live x m
    cases x <;> exact List.mem_flatMap.mpr ⟨_,h.1,List.mem_flatMap.mpr ⟨_,h.2,by simp⟩⟩
  have count := count_subset nodup sub
  simpa only [space,limit,List.length_flatMap,List.map_const',List.length_cons,
    List.length_nil,List.sum_replicate_nat,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using count

end Fresh.Interval.Rigid.Pair
