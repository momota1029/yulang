import Fresh.UnionHandlerTape
import Fresh.UnionSharing

/-! Postfix encoding of the shared body. Handler computations are separate
    flat arrays. Decoding a token takes the subtrees it needs off the stack.
    Stored instruction counts include the contents of every handler. -/
namespace Fresh.Interval.UnionFlow.Specialize.Flat

structure Handler where
  n : Nat
  items : List (Action.Tape.Token n)
  fuel : Nat

instance : Repr Handler where
  reprPrec h _ := "handler(" ++ repr h.fuel ++ ", " ++ repr h.items.length ++ " tokens)"

def freeze (x : Payload) : Handler := ⟨x.n,Action.Tape.write x.code [],x.fuel⟩

def thaw : Option Handler → Option (Option Payload)
  | none => some none
  | some h => (Action.Tape.read h.items).map fun c => some ⟨h.n,c,h.fuel⟩

theorem thaw_freeze (x : Option Payload) : thaw (x.map freeze) = some x := by
  cases x <;> simp [thaw,freeze,Action.Tape.roundtrip]

inductive Cell where
  | ret
  | push (v : Value)
  | action (x : Option Handler)
  | load (i : Nat)
  | save (i : Nat)
  | call (i : Nat)
  | op (f : Op)
  | test
  | index (r : ListSpan)
  | cast (c : Cast)
  | display
  | stop
  deriving Repr

def write : Code → List Cell → List Cell
  | .ret,t => .ret :: t
  | .stop,t => .stop :: t
  | .push v k,t => write k (.push v :: t)
  | .action p k,t => write k (.action (p.map freeze) :: t)
  | .load i k,t => write k (.load i :: t)
  | .save i b k,t => write b (write k (.save i :: t))
  | .call i k,t => write k (.call i :: t)
  | .op op k,t => write k (.op op :: t)
  | .test a b k,t => write a (write b (write k (.test :: t)))
  | .index r k,t => write k (.index r :: t)
  | .cast c k,t => write k (.cast c :: t)
  | .display k,t => write k (.display :: t)

def step : Cell → List Code → Option (List Code)
  | .ret,s => some (.ret :: s)
  | .stop,s => some (.stop :: s)
  | .push v,k :: s => some (.push v k :: s)
  | .action p,k :: s => (thaw p).map fun x => .action x k :: s
  | .load i,k :: s => some (.load i k :: s)
  | .save i,k :: b :: s => some (.save i b k :: s)
  | .call i,k :: s => some (.call i k :: s)
  | .op op,k :: s => some (.op op k :: s)
  | .test,k :: b :: a :: s => some (.test a b k :: s)
  | .index r,k :: s => some (.index r k :: s)
  | .cast c,k :: s => some (.cast c k :: s)
  | .display,k :: s => some (.display k :: s)
  | _,_ => none

def scan : List Cell → List Code → Option (List Code)
  | [],s => some s
  | t :: ts,s => (step t s).bind (scan ts)

def read (ts : List Cell) : Option Code := do
  let [x] ← scan ts [] | none
  return x

theorem scan_write (x : Code) (ts s) : scan (write x ts) s = scan ts (x :: s) := by
  induction x generalizing ts s <;> simp [write,scan,step,thaw_freeze, *]

theorem roundtrip (x : Code) : read (write x []) = some x := by
  rw [read,scan_write]
  rfl

def width : Cell → Nat
  | .action p => 1 + (p.map fun h => h.items.length).getD 0
  | _ => 1

def count (ts : List Cell) := (ts.map width).sum

theorem action_width (p : Option Payload) :
    width (.action (p.map freeze)) = 1 + Action.words p := by
  cases p <;> simp [Action.words,width,freeze,Action.Tape.count]

theorem count_cons (t ts) : count (t :: ts) = width t + count ts := by
  simp [count]

theorem count_write (x : Code) (ts) : count (write x ts) = words x + count ts := by
  induction x generalizing ts <;>
    simp only [write, *,count_cons,action_width,words] <;>
    (try simp only [width]) <;> omega

end Fresh.Interval.UnionFlow.Specialize.Flat
