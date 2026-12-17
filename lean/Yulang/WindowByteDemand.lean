import Yulang.WindowByteTables

/-!
# Zero or one typed instruction reads

A demand names one index in one immutable table, or no table at all.
Only `Demand.read` touches a code cell, a group cell or a library slot.
The continuation for a pending read consists of ordinary data, with
no closures, interpreter arguments or callbacks. A saved address is
opaque here unless explicitly requested through the memory interface.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Control

open Image (Word)
open Byte (Op Addr Entry PC)

variable {n : Nat} {Key : Type}

abbrev Location (n : Nat) (Key : Type) := Addr n Key Word
abbrev Instruction (n : Nat) (Key : Type) := Op n Key Word (Location n Key)
abbrev Group (n : Nat) (Key : Type) := PC n Key Word

def itemTag : Item n Key → ItemTag
  | .leaf .. => .Leaf
  | .pair .. => .Pair
  | .emptyRecord => .EmptyRecord
  | .record .. => .Record
  | .variant .. => .Variant
  | .closure .. => .Closure
  | .resume .. => .Resume
  | .external .. => .External
  | .abort => .Abort

def plainTag : Plain n Key → PlainTag
  | .group .. => .Group
  | .apply .. => .Apply
  | .letE .. => .LetE
  | .branch .. => .Branch
  | .left .. => .Left
  | .right .. => .Right
  | .fst => .Fst
  | .snd => .Snd
  | .first .. => .First
  | .rest .. => .Rest
  | .field .. => .Field
  | .variant .. => .Variant
  | .emit .. => .Emit
  | .resume .. => .Resume
  | .abort => .Abort

def wallTag : Wall n Key → WallTag
  | .seam => .Seam
  | .boundary .. => .Boundary
  | .handle .. => .Handle

def workTag : Work n Key → WorkTag
  | .value .. => .Value
  | .ask .. => .Ask
  | .eval .. => .Eval
  | .code .. => .Code
  | .fix .. => .Fix
  | .frame .. => .Frame
  | .seal .. => .Seal
  | .stuck => .Stuck
  | .abort .. => .Abort

def pulseTag : Pulse n Key → PulseTag
  | .done .. => .Done
  | .request .. => .Request
  | .step .. => .Step
  | .error => .Error
  | .abort .. => .Abort

def feedTag : Feed n Key → FeedTag
  | .answer .. => .Answer
  | .callResult .. => .CallResult
  | .callPayload .. => .CallPayload
  | .callResume .. => .CallResume

/-- On all three address spaces, the instruction transfer is separate
from the computation selecting the address. A table miss is represented
only on external calls. Term and group addresses are intrinsically valid. -/
inductive Demand (n : Nat) (Key : Type) where
  | idle
  | term (a : Location n Key)
  | code (p : Group n Key)
  | library (i : Nat)

def Demand.Response : Demand n Key → Type
  | .idle => Unit
  | .term _ => Instruction n Key
  | .code _ => Entry n Key Word
  | .library _ => Option (Group n Key)

def Demand.read (R : Runtime n Key) : (d : Demand n Key) → d.Response
  | .idle => ()
  | .term a => a.fetch
  | .code p => p.fetch
  | .library i => R.lib[i]?

def Demand.count : Demand n Key → Nat
  | .idle => 0
  | _ => 1

theorem Demand.bound (d : Demand n Key) : d.count ≤ 1 := by cases d <;> simp [count]

/-- Operand layout for the case-independent update. The tag is the
only information distinguishing EvalApply from EvalLet and EvalLeft,
or EvalFst from EvalSnd and Capture. -/
inductive Operands (n : Nat) (Key : Type) where
  | slot (i : Nat)
  | word (v : Word)
  | empty
  | one (x : Location n Key)
  | two (x y : Location n Key)
  | three (x y z : Location n Key)
  | label (i : Nat) (x : Location n Key)
  | field (i : Nat) (x y : Location n Key)
  | request (k : Key) (x : Location n Key)
  | barrier (b : OperationalTyping.Boundary n Key) (x : Location n Key)
  | handler (k : Key) (x r a : Location n Key)

def unpack : Instruction n Key → TermTag × Operands n Key
  | .var i => (.Var, .slot i)
  | .lit x => (.Lit, .word x)
  | .lam x => (.Lam, .one x)
  | .app x y => (.App, .two x y)
  | .letE x y => (.LetE, .two x y)
  | .branch c x y => (.Branch, .three c x y)
  | .pair x y => (.Pair, .two x y)
  | .fst x => (.Fst, .one x)
  | .snd x => (.Snd, .one x)
  | .emptyRecord => (.EmptyRecord, .empty)
  | .record i x y => (.Record, .field i x y)
  | .field i x => (.Field, .label i x)
  | .variant i x => (.Variant, .label i x)
  | .request k x => (.Request, .request k x)
  | .boundary b x => (.Boundary, .barrier b x)
  | .handler k x r a => (.Handler, .handler k x r a)

def update (env : Env n Key) : Command → Operands n Key → Work n Key
  | .Lookup, .slot i => env[i]?.getD .stuck
  | .Literal, .word a => .value (.leaf a)
  | .Capture, .one e => .value (.closure e env)
  | .EvalApply, .two x y => .frame (.eval x env) (.apply (.eval y env))
  | .EvalLet, .two x y => .frame (.eval x env) (.letE y env)
  | .EvalBranch, .three c x y => .frame (.eval c env) (.branch (.eval x env) (.eval y env))
  | .EvalLeft, .two x y => .frame (.eval x env) (.left (.eval y env))
  | .EvalFst, .one x => .frame (.eval x env) .fst
  | .EvalSnd, .one x => .frame (.eval x env) .snd
  | .Empty, .empty => .value .emptyRecord
  | .EvalFirst, .field i x r => .frame (.eval x env) (.first i (.eval r env))
  | .EvalField, .label i x => .frame (.eval x env) (.field i)
  | .EvalVariant, .label i x => .frame (.eval x env) (.variant i)
  | .EvalEmit, .request k x => .frame (.eval x env) (.emit k)
  | .EvalBoundary, .barrier b x => .seal (.eval x env) (.boundary b)
  | .EvalHandler, .handler k x r a => .seal (.eval x env) (.handle k r a env)
  | _, _ => .stuck

def termRow := lookup TermTag.book enter
def groupRow := lookup boolean group
def callRow := lookup ItemTag.book call

def evaluate (env : Env n Key) (i : Instruction n Key) : Work n Key :=
  let (op,data) := unpack i
  update env (termRow op) data

theorem evaluate_eq (env : Env n Key) (i : Instruction n Key) :
    evaluate env i = Bytecode.enter env i := by
  cases i <;> simp only [evaluate,unpack,termRow,lookup_eq,enter,update,Bytecode.enter]

def positive : Entry n Key Word → Bool
  | .finish _ => false
  | .group .. => true

theorem positive_eq (p : Group n Key) : positive p.fetch = decide (0 < p.index) := by
  obtain ⟨_,_|_,_⟩ := p <;> rfl

def program (env : Env n Key) (s : Stack n Key) (e : Entry n Key Word) : Pulse n Key :=
  match groupRow (positive e), e with
  | .Body, .finish a => .step ⟨.eval a env, s⟩
  | .Group, .group a p => .step ⟨.fix a env, push (.group p env) s⟩
  | _, _ => .error

theorem program_eq (env : Env n Key) (s : Stack n Key) (e : Entry n Key Word) :
    program env s e = match e with
      | .finish a => .step ⟨.eval a env, s⟩
      | .group a p => .step ⟨.fix a env, push (.group p env) s⟩ := by
  cases e <;> simp [program,positive,groupRow,lookup_eq,group]

/-- Application or an immediately ready next state. A bad global
word needs no access at all. An out-of-bounds slot needs one. -/
inductive Transition (n : Nat) (Key : Type) where
  | ready (s : State n Key)
  | invoke (i : Nat) (arg : Work n Key) (outer : Stack n Key)

def Transition.need : Transition n Key → Demand n Key
  | .ready _ => .idle
  | .invoke i .. => .library i

def Transition.finish (globals : Env n Key) :
    (t : Transition n Key) → t.need.Response → State n Key
  | .ready s, _ => s
  | .invoke _ x outer, target =>
    match target with
    | some body => ⟨.code body (x :: globals), outer⟩
    | none => ⟨.stuck, outer⟩

def Transition.run (R : Runtime n Key) (t : Transition n Key) :=
  t.finish R.globals (t.need.read R)

/-- Global calls carry the integer payload as the library index.
A closure and a saved resumption are separate non-global paths. -/
def applyCommand (x : Work n Key) (outer : Stack n Key) :
    Command → Item n Key → Transition n Key
  | .CallClosure, .closure a env => .ready ⟨.eval a (x :: env),outer⟩
  | .CallResume, .resume k => .ready ⟨.frame x (.resume k),outer⟩
  | .CallGlobal, .external (.int (.ofNat i)) => .invoke i x outer
  | .CallAbort, .abort => .ready ⟨.frame x .abort,outer⟩
  | _, _ => .ready ⟨.stuck,outer⟩

def applyValue (v : Item n Key) (x : Work n Key) (s : Stack n Key) :=
  applyCommand x s (callRow (itemTag v)) v

theorem applyValue_eq (R : Runtime n Key) (v : Item n Key) (x : Work n Key) (s : Stack n Key) :
    (applyValue v x s).run R = ⟨Bytecode.call R v x,s⟩ := by
  simp only [applyValue,callRow,lookup_eq]
  cases v with
  | external h =>
    cases h with
    | int i =>
      cases i with
      | ofNat i =>
        simp only [itemTag,call,applyCommand,Transition.run,Transition.finish,Transition.need,
          Demand.read,Bytecode.call,invoke,target]
        cases R.lib[i]? <;> rfl
      | negSucc => rfl
    | _ => rfl
  | _ => rfl

/-- The only first-order continuations at memory access. -/
inductive Plan (n : Nat) (Key : Type) where
  | observed (h : Pulse n Key)
  | next (t : Transition n Key)
  | eval (a : Location n Key) (env : Env n Key) (s : Stack n Key)
  | start (p : Group n Key) (env : Env n Key) (s : Stack n Key)

def Plan.need : Plan n Key → Demand n Key
  | .observed _ => .idle
  | .next t => t.need
  | .eval a .. => .term a
  | .start p .. => .code p

def Plan.finish (globals : Env n Key) :
    (p : Plan n Key) → p.need.Response → Pulse n Key
  | .observed h, _ => h
  | .next t, response => .step (t.finish globals response)
  | .eval _ env s, op => .step ⟨evaluate env op,s⟩
  | .start _ env s, op => program env s op

def Plan.run (R : Runtime n Key) (p : Plan n Key) :=
  p.finish R.globals (p.need.read R)

theorem Plan.run_next (R : Runtime n Key) (t : Transition n Key) :
    (Plan.next t).run R = .step (t.run R) := rfl

theorem Plan.run_eval (R : Runtime n Key) (a : Location n Key)
    (env : Env n Key) (s : Stack n Key) :
    (Plan.eval a env s).run R = .step ⟨Bytecode.enter env a.fetch,s⟩ :=
  congrArg (fun x => Pulse.step ⟨x,s⟩) (evaluate_eq env a.fetch)

theorem Plan.run_start (R : Runtime n Key) (p : Group n Key)
    (env : Env n Key) (s : Stack n Key) :
    (Plan.start p env s).run R = match p.fetch with
      | .finish a => .step ⟨.eval a env, s⟩
      | .group a q => .step ⟨.fix a env, push (.group q env) s⟩ :=
  program_eq env s p.fetch

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Control
