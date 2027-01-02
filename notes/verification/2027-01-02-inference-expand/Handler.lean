import Std

/-!
A local comparison of two emitters at the end of an already checked
unit action. Each arm takes unit and either returns unit or retries at
the current delimiter. There is no guard, payload slot or continuation.
We compare instruction and clause addresses, including unreachable arms.
This model assumes the input arms and their targets. It does not model
recognition in the Rust driver, the action, constraints or the handler VM.
-/
namespace Yuami.UnitArms

inductive Arm where
  | done (operation : Nat)
  | retry (operation : Nat)

inductive Instr where
  | yield (owner : Nat)
  | finish (owner : Nat)
  | jump (pc : Nat)

structure Code where
  steps : List Instr
  clauses : List (Nat × Nat)
  after : Nat

def emit (owner pc : Nat) : List Arm → Code
  | [] => ⟨[], [], pc⟩
  | .done op :: rest =>
    let tail := emit owner (pc+1) rest
    ⟨.finish owner :: tail.steps, (op, pc) :: tail.clauses, tail.after⟩
  | .retry op :: rest =>
    let tail := emit owner (pc+1) rest
    ⟨.jump owner :: tail.steps, (op, pc) :: tail.clauses, tail.after⟩

def close (owner pc : Nat) (arms : List Arm) : Code :=
  let tail := emit owner (pc+2) arms
  { tail with steps := .yield owner :: .finish owner :: tail.steps }

inductive Site where
  | inner (advance restart : Nat)
  | outer (stop : Nat)

def arms : Site → List Arm
  | .inner a b => [.done a, .retry b]
  | .outer a => [.done a]

def direct (o pc : Nat) : Site → Code
  | .inner a b =>
    ⟨[.yield o, .finish o, .finish o, .jump o], [(a,pc+2), (b,pc+3)], pc+4⟩
  | .outer a => ⟨[.yield o, .finish o, .finish o], [(a,pc+2)], pc+3⟩

theorem sameCode (o pc : Nat) (s : Site) :
    direct o pc s = close o pc (arms s) := by
  cases s <;> rfl

theorem observe {α : Type} (consumer : Code → α) (o pc : Nat) (s : Site) :
    consumer (direct o pc s) = consumer (close o pc (arms s)) := by
  rw [sameCode]

#print axioms sameCode
#print axioms observe

end Yuami.UnitArms
