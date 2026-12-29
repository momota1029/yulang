import Yulang.RegisterLoops

/-! Compare before branching. A later use can still observe both
    the original comparison and its negation. -/
namespace ComparedBranch
variable {State : Type}

def finish (store : State → Nat → Bool → State) (dst : Nat)
    (neg : Option Nat) (b : Bool) (s : State) : State × Bool :=
  let t := store s dst b
  match neg with
  | none => (t, b)
  | some i => (store t i (!b), !b)

theorem branch (store : State → Nat → Bool → State) (dst : Nat)
    (neg : Option Nat) (b : Bool) (s : State) (here there : Nat) :
    (let (t, c) := finish store dst neg b s
     (t, if c then here else there)) =
    (let t := store s dst b
     match neg with
     | none => (t, if b then here else there)
     | some i => (store t i (!b), if b then there else here)) := by
  cases neg <;> cases b <;> rfl

#print axioms branch
end ComparedBranch
