import Yulang.CallingEvidence

/-!
Selective calling convention for strict binary construction. The
observations here stop at the first request or at the return to the
supplied continuation. A request includes its full residual job.
-/
namespace Yulang.SelectiveCalls
open UnifiedInference.ArrowPackets
open Directed (Occurrence)
open CallingEvidence

variable {n : Nat} {Key Atom : Type}

inductive Expr (n : Nat) (Key Atom : Type) where
  | value (v : Object n Key Atom)
  | send (m : Occurrence n Key) (d : Object n Key Atom) (saved : List (Frame n Key Atom))
  | pair (x y : Expr n Key Atom)

def job : Expr n Key Atom → Job n Key Atom
  | .value v => .value v
  | .send m d saved => .ask m d saved
  | .pair x y => .chain (job x) (.left (job y))

inductive Result (n : Nat) (Key Atom : Type) where
  | done (v : Object n Key Atom)
  | ask (m : Occurrence n Key) (d : Object n Key Atom) (saved : List (Frame n Key Atom))

def eval : Expr n Key Atom → Result n Key Atom
  | .value v => .done v
  | .send m d saved => .ask m d saved
  | .pair x y =>
    match eval x with
    | .ask m d s => .ask m d (.left (job y) :: s)
    | .done a =>
      match eval y with
      | .ask m d s => .ask m d (.right a :: s)
      | .done b => .done (.pair a b)

abbrev Ev (n : Nat) (Key Atom : Type) := Key → Path n Key Atom
abbrev Ret (n : Nat) (Key Atom : Type) := Object n Key Atom → Head n Key Atom

inductive Block (n : Nat) (Key Atom : Type) where
  | direct (f : Unit → Object n Key Atom)
  | cps (f : Ev n Key Atom → Ret n Key Atom → Head n Key Atom)

def enter (b : Block n Key Atom) (e : Ev n Key Atom) (r : Ret n Key Atom) :=
  match b with
  | .direct f => r (f ())
  | .cps f => f e r

variable [DecidableEq Key]

def evidence (s : List (Frame n Key Atom)) : Ev n Key Atom := fun key => build key s

-- Only the CPS case publishes the continuation frame to the evidence.
def call (b : Block n Key Atom) (frame : Frame n Key Atom) (e : Ev n Key Atom)
    (r : Ret n Key Atom) :=
  match b with
  | .direct f => r (f ())
  | .cps f => f (fun key => put key frame (e key)) r

def pair (x y : Block n Key Atom) (next : Job n Key Atom) : Block n Key Atom :=
  match x, y with
  | .direct f, .direct g => .direct (fun _ => .pair (f ()) (g ()))
  | _, _ => .cps fun e r =>
    call x (.left next) e fun a => call y (.right a) e fun b => r (.pair a b)

def compile : Expr n Key Atom → Block n Key Atom
  | .value v => .direct (fun _ => v)
  | .send m d saved => .cps (fun e _ => run d (e m.key) m saved)
  | .pair x y => pair (compile x) (compile y) (job y)

def suspends : Expr n Key Atom → Bool
  | .value _ => false
  | .send .. => true
  | .pair x y => suspends x || suspends y

def explicitReturn : Block n Key Atom → Bool
  | .direct _ => false
  | .cps _ => true

theorem selection (t : Expr n Key Atom) :
    explicitReturn (compile t) = suspends t := by
  induction t with
  | value | send => rfl
  | pair x y ihx ihy =>
    rw [compile, suspends, ← ihx, ← ihy]
    cases compile x <;> cases compile y <;> rfl

def observe (s : List (Frame n Key Atom)) (r : Ret n Key Atom) : Result n Key Atom → Head n Key Atom
  | .done v => r v
  | .ask m d saved => Flat.scan m d saved s

theorem call_eq (b : Block n Key Atom) (f : Frame n Key Atom)
    (s : List (Frame n Key Atom)) (r : Ret n Key Atom) :
    call b f (evidence s) r = enter b (evidence (f :: s)) r := by
  cases b <;> rfl

private theorem enter_pair (x y : Block n Key Atom) (next : Job n Key Atom)
    (s : List (Frame n Key Atom)) (r : Ret n Key Atom) :
    enter (pair x y next) (evidence s) r =
      enter x (evidence (.left next :: s)) (fun a =>
        enter y (evidence (.right a :: s)) (fun b => r (.pair a b))) := by
  cases x <;> cases y <;> rfl

theorem compile_eq (t : Expr n Key Atom) (s : List (Frame n Key Atom)) (r : Ret n Key Atom) :
    enter (compile t) (evidence s) r = observe s r (eval t) := by
  induction t generalizing s r with
  | value => rfl
  | send => exact run_build ..
  | pair x y ihx ihy =>
    rw [compile, enter_pair, ihx, eval]
    cases eval x with
    | ask => rfl
    | done a =>
      simp only [observe, ihy]
      cases eval y <;> rfl

-- A fresh outer environment and return point may be supplied at every shot.
theorem invoke_eq (t : Expr n Key Atom) (saved caller : List (Frame n Key Atom))
    (r : Ret n Key Atom) :
    enter (compile t) (fun key => rebase key saved (evidence caller key)) r =
      observe (saved.reverse ++ caller) r (eval t) := by
  have eq : (fun key => rebase key saved (evidence caller key)) =
      evidence (saved.reverse ++ caller) := funext fun key => rebase_eq key saved caller
  rw [eq, compile_eq]

end Yulang.SelectiveCalls
