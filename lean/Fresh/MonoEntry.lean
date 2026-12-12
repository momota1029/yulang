import Fresh.MonoSimulation
import Fresh.MonoRoute

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

/-! The caller sees four concrete entry-point shapes. Method bodies
    share the integer calling convention after witness-directed erasure. -/

inductive Entry where
  | intInt (target : Nat)
  | intBool (target : Nat)
  | boolInt (target : Nat)
  | boolBool (target : Nat)
  deriving DecidableEq, Repr

def specialize (i : Nat) (sig : Link.Signature) : Entry :=
  match sig.arg, sig.out with
  | .int, .int => .intInt i
  | .int, .bool => .intBool i
  | .bool, .int => .boolInt i
  | .bool, .bool => .boolBool i

def bit (i : Int) : Outcome Value :=
  if i = 0 then .ok (.bit false) else if i = 1 then .ok (.bit true) else .stuck

def Entry.run (f : Machine) : Entry → Value → Outcome Value
  | .intInt i, .num n => (f i n).bind fun w => .ok (.num w)
  | .intBool i, .num n => (f i n).bind bit
  | .boolInt i, .bit b => (f i (encode (.bit b))).bind fun w => .ok (.num w)
  | .boolBool i, .bit b => (f i (encode (.bit b))).bind bit
  | _, _ => .stuck

def decode : Scalar → Int → Outcome Value
  | .int => fun w => .ok (.num w)
  | .bool => bit

theorem entry_eq (f : Machine) (i) (s : Link.Signature) (v) (h : s.arg.Accepts v) :
    (specialize i s).run f v = (f i (encode v)).bind (decode s.out) := by
  obtain ⟨a,b⟩ := s
  cases a <;> cases b <;> cases v <;> first | rfl | contradiction

theorem decoded {s : Scalar} {v : Value} (h : s.Accepts v) : decode s (encode v) = .ok v := by
  cases s <;> cases v <;> try first | rfl | contradiction
  rename_i b
  cases b <;> rfl

theorem simulated {s : Scalar} {a b} (sim : Sim a b) (ok : (a.bind extract).Safe s.Accepts) :
    b.bind (decode s) = a.bind extract := by
  cases a with
  | stuck => contradiction
  | timeout => change b = _ at sim; subst b; rfl
  | ok x =>
    change b = _ at sim
    subst b
    cases x with
    | scalar v => exact decoded ok
    | pack => contradiction

theorem export_eq {ds : Definitions} {plan}
    (res : Scc.Online.Resolves ds.group [] ds.group.dots plan)
    {ρ i s} (adm : Admits (ds.group.program plan) ρ i s) (depth v) (arg : s.arg.Accepts v) :
    (specialize i s).run (eval (assemble ds plan) depth) v = ds.implementation plan depth i v := by
  obtain ⟨_,inst,_⟩ := id adm
  rw [entry_eq _ _ _ _ arg]
  exact simulated (simulate res depth _ (Scc.Program.declared inst) (.scalar v))
    (ds.implements res depth ρ i s adm v arg)

end Fresh.Mono
