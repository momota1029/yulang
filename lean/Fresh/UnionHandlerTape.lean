import Fresh.UnionAction

/-! Flatten a handler computation into postfix instructions. One token
    per instruction or arm. A bit on the consumer distinguishes an empty
    table (or absent guard) without adding any delimiter tokens. -/
namespace Fresh.Interval.UnionFlow.Action.Tape
open Fresh.Effect (Mark)
open Fresh.Effect.Branch (Pat)
open Fresh.Effect.Branch.Machine (Instr Table)
variable {n : Nat}

inductive Token (n : Nat) where
  | lit (v : Fresh.Effect.Branch.Value)
  | read (i : Nat)
  | seq
  | tag (s : String)
  | zero
  | send (m : Mark n) (b : Nat)
  | resume (slot reply : Nat)
  | resumeVar (slot index : Nat)
  | cases (arms : Bool)
  | install (ops values : Bool)
  | arm (m : Option (Mark n)) (p : Pat) (guarded more : Bool)

def present : Table n → Bool
  | .nil => false
  | .cons .. => true

mutual
  def write : Instr n → List (Token n) → List (Token n)
    | .lit v,t => .lit v :: t
    | .read i,t => .read i :: t
    | .seq x y,t => write x (write y (.seq :: t))
    | .tag s x,t => write x (.tag s :: t)
    | .zero x,t => write x (.zero :: t)
    | .send m b,t => .send m b :: t
    | .resume i r,t => .resume i r :: t
    | .resumeVar i j,t => .resumeVar i j :: t
    | .cases x a,t => write x (arms a (.cases (present a) :: t))
    | .install x a b,t =>
        write x (arms a (arms b (.install (present a) (present b) :: t)))

  def arms : Table n → List (Token n) → List (Token n)
    | .nil,t => t
    | .cons m p x g a,t =>
        arms a (write x (testCode g (.arm m p g.isSome (present a) :: t)))

  def testCode : Option (Instr n) → List (Token n) → List (Token n)
    | none,t => t
    | some x,t => write x t
end

inductive Item (n : Nat) where
  | expr (x : Instr n)
  | rows (t : Table n)

abbrev Stack (n : Nat) := List (Item n)

def pop : Bool → Stack n → Option (Table n × Stack n)
  | false,s => some (.nil,s)
  | true,.rows a :: s => some (a,s)
  | _,_ => none

def popTest : Bool → Stack n → Option (Option (Instr n) × Stack n)
  | false,s => some (none,s)
  | true,.expr x :: s => some (some x,s)
  | _,_ => none

def step : Token n → Stack n → Option (Stack n)
  | .lit v,s => some (.expr (.lit v) :: s)
  | .read i,s => some (.expr (.read i) :: s)
  | .seq,.expr y :: .expr x :: s => some (.expr (.seq x y) :: s)
  | .tag k,.expr x :: s => some (.expr (.tag k x) :: s)
  | .zero,.expr x :: s => some (.expr (.zero x) :: s)
  | .send m b,s => some (.expr (.send m b) :: s)
  | .resume i r,s => some (.expr (.resume i r) :: s)
  | .resumeVar i j,s => some (.expr (.resumeVar i j) :: s)
  | .cases a,s => do
    let (as',.expr x :: s) ← pop a s | none
    return .expr (.cases x as') :: s
  | .install a b,s => do
    let (bs,s) ← pop b s
    let (as',.expr x :: s) ← pop a s | none
    return .expr (.install x as' bs) :: s
  | .arm m p g a,s => do
    let (test,.expr x :: s) ← popTest g s | none
    let (rest,s) ← pop a s
    return .rows (.cons m p x test rest) :: s
  | _,_ => none

def scan : List (Token n) → Stack n → Option (Stack n)
  | [],s => some s
  | t :: ts,s => (step t s).bind (scan ts)

def read (ts : List (Token n)) : Option (Instr n) := do
  let [.expr x] ← scan ts [] | none
  return x

def push : Table n → Stack n → Stack n
  | .nil,s => s
  | a,s => .rows a :: s

def pushTest : Option (Instr n) → Stack n → Stack n
  | none,s => s
  | some x,s => .expr x :: s

theorem pop_push (a : Table n) (s) : pop (present a) (push a s) = some (a,s) := by
  cases a <;> rfl

theorem test_push (g : Option (Instr n)) (s) : popTest g.isSome (pushTest g s) = some (g,s) := by
  cases g <;> rfl

theorem scan_write (x : Instr n) : ∀ t s, scan (write x t) s = scan t (.expr x :: s) := by
  refine Instr.rec
    (motive_1 := fun e => ∀ t s, scan (write e t) s = scan t (.expr e :: s))
    (motive_2 := fun a => ∀ t s, scan (arms a t) s = scan t (push a s))
    (motive_3 := fun g => ∀ t s, scan (testCode g t) s = scan t (pushTest g s))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x <;>
    intros <;> simp only [write,arms,testCode, *,scan,step,pop_push,test_push,
      Option.bind_eq_bind,Option.bind_some,pure] <;> rfl

theorem roundtrip (x : Instr n) : read (write x []) = some x := by
  rw [read,scan_write]
  rfl

theorem count (x : Instr n) : ∀ t, (write x t).length = instructions x + t.length := by
  refine Instr.rec
    (motive_1 := fun e => ∀ t, (write e t).length = instructions e + t.length)
    (motive_2 := fun a => ∀ t, (arms a t).length = table a + t.length)
    (motive_3 := fun g => ∀ t, (testCode g t).length = guardSize g + t.length)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x <;>
    intros <;> simp only [write,arms,testCode, *,List.length_cons,instructions,table,guardSize] <;> omega

end Fresh.Interval.UnionFlow.Action.Tape
