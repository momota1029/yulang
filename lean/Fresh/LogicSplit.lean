import Fresh.NativeCombined

/-! One answer at a time. The pending branches are delayed resumptions
    with the same two visible marks. Other operations retain the full
    frontier. The measure is only for termination, never evaluated. -/
namespace Fresh.Effect.Logic
variable {n : Nat} {α : Type}

structure Search (n : Nat) where
  pick : Mark n
  reject : Mark n
  distinct : pick ≠ reject

abbrev Tasks (n : Nat) (α : Type) := List (Unit → Trace n α)

inductive Split (n : Nat) (α : Type) where
  | endOfSearch
  | yield (head : α) (tail : Tasks n α)
  | request (o : Mark n) (x : Nat) (resume : Nat → Tasks n α)

variable (s : Search n)

def size : Trace n α → Nat
  | .ret _ => 1
  | .ask o _ k => if o = s.pick then 1 + size (k 0) + size (k 1) else 1

def pending : Tasks n α → Nat
  | [] => 0
  | a::r => size s (a ()) + pending r

def msplit : Tasks n α → Split n α
  | [] => .endOfSearch
  | a::r =>
    match _h : a () with
    | .ret v => .yield v r
    | .ask o x k =>
      if o = s.pick then msplit ((fun _ => k 0)::(fun _ => k 1)::r)
      else if o = s.reject then msplit r
      else .request o x (fun i => (fun _ => k i)::r)
termination_by r => pending s r
decreasing_by
  all_goals simp only [pending,_h,size]; split <;> first | omega | contradiction

def append (a : Trace n (List α)) (b : Unit → Trace n (List α)) :=
  a.bind fun xs => (b ()).bind fun ys => .ret (xs ++ ys)

def collect : Trace n α → Trace n (List α)
  | .ret v => .ret [v]
  | .ask o x k =>
    if o = s.pick then append (collect (k 0)) fun _ => collect (k 1)
    else if o = s.reject then .ret []
    else .ask o x fun i => collect (k i)

def all : Tasks n α → Trace n (List α)
  | [] => .ret []
  | a::r => append (collect s (a ())) fun _ => all r

def restore : Split n α → Trace n (List α)
  | .endOfSearch => .ret []
  | .yield v r => (all s r).bind fun xs => .ret (v::xs)
  | .request o x k => .ask o x fun i => all s (k i)

theorem append_assoc (a : Trace n (List α)) (b c) :
    append (append a b) c = append a (fun _ => append (b ()) c) := by
  simp only [append,Trace.assoc,Trace.bind,List.append_assoc]

/-- Equality of traces includes the order and multiplicity of all
    non-search effects and every answer to each such request. -/
theorem msplit_exact (r : Tasks n α) : restore s (msplit s r) = all s r := by
  induction r using msplit.induct s with
  | case1 => rw [msplit]; rfl
  | case2 a r v eq =>
    rw [msplit,all,eq]
    rfl
  | case3 a r x k eq ih =>
    rw [msplit,all,eq]
    simp only [collect,ite_true,ih,all,append_assoc]
  | case4 a r x k eq no ih =>
    rw [msplit,all,eq]
    simp only [collect,no,ite_false,ite_true,ih,append,Trace.bind,List.nil_append,Trace.bind_ret]
  | case5 a r o x k eq no miss =>
    rw [msplit,all,eq]
    simp only [collect,no,miss,ite_false,restore,append,Trace.bind,all]

end Fresh.Effect.Logic
