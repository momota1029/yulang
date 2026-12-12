import Fresh.EffectLinkConservative

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

/-! Direct first-order code for unary recursive functions. Every
    internal argument and result is a single unbounded integer.
    Neither constructor names, receiver locations nor type variables
    occur in instructions. Entry signatures determine conversions. -/

inductive Operand where
  | input
  | const (n : Int)
  | pred
  deriving DecidableEq, Repr

inductive Instr where
  | ret (value : Operand)
  | call (fn : Nat) (value : Operand)
  | chain (first second : Nat) (value : Operand)
  deriving DecidableEq, Repr

inductive Code where
  | one (inst : Instr)
  | ifZero (yes no : Instr)
  deriving DecidableEq, Repr

abbrev Machine := Nat → Int → Outcome Int

def Operand.get (n : Int) : Operand → Int
  | .input => n
  | .const w => w
  | .pred => n - 1

def Instr.run (f : Machine) (n : Int) : Instr → Outcome Int
  | .ret x => .ok (x.get n)
  | .call i x => f i (x.get n)
  | .chain i j x => (f i (x.get n)).bind (f j)

def Code.run (f : Machine) (n : Int) : Code → Outcome Int
  | .one a => a.run f n
  | .ifZero yes no => (if n = 0 then yes else no).run f n

def encode : Value → Int
  | .num n => n
  | .bit b => if b then 1 else 0

def word : Data → Int
  | .scalar w => encode w
  | .pack _ inner => word inner

def operand : Rec.Arg → Operand
  | .lit w => .const (encode w)
  | .input | .unpack _ _ => .input
  | .dec => .pred
  | .pack _ a => operand a

/-- Erasure is only required to preserve successful outcomes and
    timeouts. Source stuckness is ruled out separately by typing. -/
def Sim : Outcome Data → Outcome Int → Prop
  | .stuck, _ => True
  | .timeout, r => r = .timeout
  | .ok x, r => r = .ok (word x)

theorem Sim.bind {a b} {f : Data → Outcome Data} {g : Int → Outcome Int}
    (h : Sim a b) (cont : ∀ v, Sim (f v) (g (word v))) :
    Sim (a.bind f) (b.bind g) := by
  cases a with
  | stuck => trivial
  | timeout => change b = _ at h; subst b; rfl
  | ok v => change b = _ at h; subst b; exact cont v

theorem erase_arg (a : Rec.Arg) (v : Data) :
    Sim (a.run v) (.ok ((operand a).get (word v))) := by
  induction a with
  | input | lit => rfl
  | dec =>
    cases v with
    | pack => trivial
    | scalar w => cases w <;> first | rfl | trivial
  | pack k a ih =>
    rw [Rec.Arg.run]
    cases h : a.run v <;> rw [h] at ih
    · contradiction
    · trivial
    · exact ih
  | unpack =>
    cases v with
    | scalar => trivial
    | pack => rw [Rec.Arg.run]; split <;> first | rfl | trivial

end Fresh.Mono
