import Yulang.JumpExprScript
import Yulang.JumpExprBuilder

/-!
# Reading the scalar input of Program::closed

The entry body and its detached initializers are module frames.
A positive Read there names a cell with a one-slot shift, since
zero is the argument. Capture uses a declaration-position lookup.
Other frames number immutable bindings from one, after the argument. Select is
represented by its ordered nested branches. Nontrivial precision
rewrites after elaboration are outside this exact compiler check.
-/
namespace Yulang.Jump.VM.Expr
open Fresh.Interval.UnionFlow (Value)

inductive Raw where
  | literal (v : Value)
  | read (slot : Nat)
  | capture (pos : Nat)
  | unary (op : Unary) (a : Raw)
  | binary (op : Binary) (a b : Raw)
  | branch (test yes no : Raw)
  | call (target : Nat) (arg : Raw)
  | ascribe (types : Typing.Mask) (a : Raw)

def Raw.resolve (slots : Array (Option Nat)) (isModule : Bool) : Raw → Option Term
  | .literal v => some (.literal v)
  | .read 0 => some (.slot 0)
  | .read (i+1) => if isModule then some (.cell i) else some (.slot (i+1))
  | .capture i => slots[i]?.join.map Term.cell
  | .unary op a => (a.resolve slots isModule).map (.unary op)
  | .binary op a b => return .binary op (← a.resolve slots isModule) (← b.resolve slots isModule)
  | .branch t a b =>
    return .branch (← t.resolve slots isModule)
      (← a.resolve slots isModule) (← b.resolve slots isModule)
  | .call i a => (a.resolve slots isModule).map (.call i)
  | .ascribe m a => do
    let t ← a.resolve slots isModule
    if m.contains .float then return .unary (.cast ⟨true,false⟩) t
    if m.contains .rat then return .unary (.cast ⟨false,true⟩) t
    return t

structure Input where
  slots : Array (Option Nat)
  entry : Raw
  functions : List (List Raw × Raw)
  bindings : List Raw
  steps : Array Script.Step

def Input.read (i : Input) : Option Module := do
  let root ← i.entry.resolve i.slots true
  let fs ← i.functions.mapM fun (locals,body) => do
    let names ← locals.mapM (Raw.resolve i.slots false)
    let e ← body.resolve i.slots false
    return names.foldr Chain.bind (.result e)
  let vs ← i.bindings.mapM (Raw.resolve i.slots true)
  return ⟨(.result root::fs).toArray,(vs.map Chain.result).toArray,i.steps⟩

local instance : DecidableEq Script.Step := by
  intro x y
  cases x <;> cases y
  case eval.eval a b => exact decidable_of_iff (a = b) (by simp)
  case jump.jump a b => exact decidable_of_iff (a = b) (by simp)
  case copy.copy a b c d => exact decidable_of_iff (a = c ∧ b = d) (by simp)
  case test.test a b c d => exact decidable_of_iff (a = c ∧ b = d) (by simp)
  all_goals exact isFalse (fun h => nomatch h)

def verify (i : Input) (p : Script.Program) :=
  match i.read with
  | none => false
  | some m => m.initializers.size == p.count &&
    decide (m.steps.toList = p.code.toList) && Builder.check m.defs p.rows

variable {i : Input} {p : Script.Program}

theorem present (h : verify i p = true) : i.read.isSome = true := by
  unfold verify at h
  split at h
  · contradiction
  simp [‹i.read = some _›]

def moduleOf (h : verify i p = true) := i.read.get (present h)

theorem verified (h : verify i p = true) :
    i.read = some (moduleOf h) ∧
    check (moduleOf h).defs p.rows = true ∧ (moduleOf h).program p.rows = p := by
  have hit : i.read = some (moduleOf h) := (Option.some_get (present h)).symm
  simp only [verify,hit,Builder.check_eq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨hit,h.2,?_⟩
  have eq := congrArg List.toArray h.1.2
  simp only [Array.toArray_toList] at eq
  rw [Module.program,h.1.1,eq]

theorem certified (h : verify i p = true) (safe : Script.check p = true) :
    Script.check ((moduleOf h).program p.rows) = true := by
  rw [(verified h).2.2]
  exact safe

end Yulang.Jump.VM.Expr
