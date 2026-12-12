import Fresh.MonoImage

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

/-- The control stack saves only the second leg of a chain and its
    depth. Ordinary calls are tail calls. -/
abbrev Pending := List (Nat × Nat)

def Code.select (x : Int) : Code → Instr
  | .one a => a
  | .ifZero a b => if x = 0 then a else b

def weight : Nat → Nat
  | 0 => 0
  | n+1 => 2 * weight n + 1

def reserve : Pending → Nat
  | [] => 0
  | (_,d) :: rest => weight d + reserve rest

/-- Tail-recursive dispatch. The weight used to prove termination
    is not computed by the evaluator. -/
def dispatch (fetch : Nat → Option Code) (depth pc : Nat) (x : Int) (stack : Pending) :
    Outcome Int :=
  match depth with
  | 0 => .timeout
  | n+1 =>
    match fetch pc with
    | none => .stuck
    | some b =>
      match b.select x with
      | .ret a =>
        match stack with
        | [] => .ok (a.get x)
        | (i,d) :: rest => dispatch fetch d i (a.get x) rest
      | .call i a => dispatch fetch n i (a.get x) stack
      | .chain i j a => dispatch fetch n i (a.get x) ((j,n)::stack)
termination_by weight depth + reserve stack
decreasing_by all_goals simp only [weight,reserve]; omega

def resume (fetch : Nat → Option Code) (stack : Pending) (x : Int) : Outcome Int :=
  match stack with
  | [] => .ok x
  | (i,d) :: rest => dispatch fetch d i x rest

theorem select_eq (b : Code) (f : Machine) (x) :
    b.run f x = (b.select x).run f x := by cases b <;> rfl

theorem dispatch_eq (t : Table) (d i x stack) :
    dispatch t.read d i x stack = (eval t d i x).bind (resume t.read stack) := by
  induction d generalizing i x stack with
  | zero => rw [dispatch]; rfl
  | succ n ih =>
    rw [dispatch]
    simp only [eval]
    cases t.read i with
    | none => rfl
    | some b =>
      simp only [select_eq]
      cases b.select x with
      | ret a => cases stack with
        | nil => rfl
        | cons v s => cases v; rfl
      | call j a => exact ih _ _ _
      | chain j k a =>
        simp only [Instr.run]
        rw [ih]
        cases eval t n j (a.get x) with
        | ok y => exact ih k y stack
        | timeout | stuck => rfl

def vm (t : Table) (depth : Nat) : Machine := fun i x => dispatch t.read depth i x []

theorem vm_eq (t : Table) (depth) : vm t depth = eval t depth := by
  funext i x
  rw [vm,dispatch_eq]
  cases eval t depth i x <;> rfl

def Program.execute (p : Program) (depth : Nat) :=
  p.body.run (vm p.code depth) p.captured (Poly.frame p.captured)

theorem execute_eq (p : Program) (depth : Nat) : p.execute depth = p.run depth := by
  rw [Program.execute,vm_eq,Program.run]

end Fresh.Mono
