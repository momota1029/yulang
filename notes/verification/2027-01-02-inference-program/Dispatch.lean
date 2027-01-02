import Std

/-!
For infix operators with method names, true means defer at the original
site and false means use the builtin. The index may overapproximate the
names of nominal candidates. Its coverage must hold in every state in
which it is queried, including after a declaration or environment change.
The visibility test is pure. Building the index and lowering syntax to
the same ordered instructions are separate obligations.
-/
namespace Yuami.Dispatch

variable {S Name Site Method Arg Report : Type}

structure Search (S Name Site Method : Type) where
  nominal : S → Name → Method → Prop
  visible : S → Site → Method → Prop
  test : S → Name → Site → Bool
  found : ∀ s n p, test s n p = true ↔ ∃ m, nominal s n m ∧ visible s p m

variable (d : Search S Name Site Method) (indexed : S → Name → Bool)

def shortcut (s : S) (n : Name) (p : Site) : Bool :=
  if indexed s n then d.test s n p else false

theorem same_test (covers : ∀ s n m, d.nominal s n m → indexed s n = true)
    (s : S) (n : Name) (p : Site) : shortcut d indexed s n p = d.test s n p := by
  unfold shortcut
  split
  · rfl
  · rename_i absent
    cases h : d.test s n p with
    | false => rfl
    | true =>
      obtain ⟨m, nominal, _⟩ := (d.found s n p).mp h
      exact (absent (covers s n m nominal)).elim

inductive Instruction (Arg Name Site : Type) where
  | operand (arg : Arg)
  | infixAt (name : Name) (site : Site)

inductive Result (S Report : Type) where
  | next (state : S)
  | stop (state : S) (reason : Report)
  | error (state : S) (diagnostic : Report)

variable (read : S → Arg → Result S Report)
    (applyOp : S → Name → Site → Bool → Result S Report)

def run (test : S → Name → Site → Bool) (s : S) :
    List (Instruction Arg Name Site) → Result S Report
  | [] => .next s
  | op :: rest =>
    let result := match op with
      | .operand arg => read s arg
      | .infixAt n p => applyOp s n p (test s n p)
    match result with
    | .next t => run test t rest
    | .stop t r => .stop t r
    | .error t r => .error t r

/-- A list can contain either operand's full sequence of effects.
Dispatch observes the state after that prefix. A stop or error skips
the rest and retains the same state and report. -/
theorem ordered (covers : ∀ s n m, d.nominal s n m → indexed s n = true)
    (s : S) (ops : List (Instruction Arg Name Site)) :
    run read applyOp (shortcut d indexed) s ops = run read applyOp d.test s ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | operand a =>
      simp only [run]
      cases h : read s a with
      | next t => exact ih t
      | stop | error => rfl
    | infixAt n p =>
      simp only [run, same_test d indexed covers]
      cases h : applyOp s n p (d.test s n p) with
      | next t => exact ih t
      | stop | error => rfl

/-- One method exists for one name and is visible only at the second site. -/
def twoSites : Search Unit Unit Bool Unit where
  nominal _ _ _ := True
  visible _ p _ := p = true
  test _ _ p := p
  found _ _ _ := ⟨fun h => ⟨(), trivial, h⟩, fun ⟨_, _, h⟩ => h⟩

theorem no_name_memo : ¬ ∃ memo : Unit → Bool,
    ∀ p, memo () = twoSites.test () () p := by
  rintro ⟨memo, h⟩
  have bad : false = true := (h false).symm.trans (h true)
  cases bad

#print axioms same_test
#print axioms ordered
#print axioms no_name_memo
end Yuami.Dispatch
