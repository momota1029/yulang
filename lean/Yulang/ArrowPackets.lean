import Yulang.OperationPackets

/-!
A machine for the resolved constraint language, with unrestricted arrow
types in operation arguments and replies. It has no separate packet
language. Arguments, replies, ordinary values and resumptions are the
same objects. The stack inside a request is positive data, so no cyclic
type equation involving a negative occurrence of the reply type is
needed. A closure captures its actual environment, without a closed
set of candidate functions.

Calls in this language take a computation argument. Strict applications
have the two computed lets of StrictApplication.forceApplication.
-/
namespace Yulang.UnifiedInference.ArrowPackets

open Directed (Occurrence Capturable raw)
open OperationalTyping (Boundary)
open InfiniteOperationalCorrespondence (CoreType CoreComp)
open Inference (Base)

variable {n : Nat} {Key Atom : Type}

/-- Keep the actual leaf values at runtime. Only the constraint generator
sees their tags. Optional-field syntax has no typing in this core. -/
inductive Term (n : Nat) (Key Atom : Type) where
  | var (i : Nat)
  | lit (a : Atom)
  | lam (body : Term n Key Atom)
  | app (fn arg : Term n Key Atom)
  | letE (rhs body : Term n Key Atom)
  | branch (cond yes no : Term n Key Atom)
  | pair (left right : Term n Key Atom)
  | fst (pair : Term n Key Atom)
  | snd (pair : Term n Key Atom)
  | emptyRecord
  | record (label : Nat) (value tail : Term n Key Atom)
  | field (label : Nat) (record : Term n Key Atom)
  | variant (label : Nat) (payload : Term n Key Atom)
  | request (key : Key) (payload : Term n Key Atom)
  | boundary (b : Boundary n Key) (action : Term n Key Atom)
  | handler (key : Key) (action ret arm : Term n Key Atom)

def Term.erase (tag : Atom → Base) : Term n Key Atom → RecursiveEffects.Expr Key Key (Fin n)
  | .var i => .var i
  | .lit a => .lit (tag a)
  | .lam e => .lam (e.erase tag)
  | .app f x => .app (f.erase tag) (x.erase tag)
  | .letE x y => .letE (x.erase tag) (y.erase tag)
  | .branch c x y => .branch (c.erase tag) (x.erase tag) (y.erase tag)
  | .pair x y => .pair (x.erase tag) (y.erase tag)
  | .fst x => .fst (x.erase tag)
  | .snd x => .snd (x.erase tag)
  | .emptyRecord => .emptyRecord
  | .record i x r => .record i (x.erase tag) (r.erase tag)
  | .field i x => .field i (x.erase tag)
  | .variant i x => .variant i (x.erase tag)
  | .request k x => .request k (x.erase tag)
  | .boundary b x => .boundary b (x.erase tag)
  | .handler k x r a => .handler k (x.erase tag) (r.erase tag) (a.erase tag)

/-- One slot ties a recursive component. A product of lambdas can use
that slot for mutual recursion. Sharing the resulting value is separate
from the self-reference in the right-hand side. -/
inductive Program (n : Nat) (Key Atom : Type) where
  | finish (e : Term n Key Atom)
  | group (rhs : Term n Key Atom) (tail : Program n Key Atom)

mutual
inductive Object (n : Nat) (Key Atom : Type) where
  | leaf (a : Atom)
  | pair (x y : Object n Key Atom)
  | emptyRecord
  | record (label : Nat) (value tail : Object n Key Atom)
  | variant (label : Nat) (payload : Object n Key Atom)
  | closure (body : Term n Key Atom) (env : List (Job n Key Atom))
  | resume (stack : List (Frame n Key Atom))
  | external (handle : Atom)
  /-- The strict builtin function. Its result is never a value. -/
  | abort

inductive Job (n : Nat) (Key Atom : Type) where
  | value (v : Object n Key Atom)
  | ask (m : Occurrence n Key) (payload : Object n Key Atom) (stack : List (Frame n Key Atom))
  | eval (e : Term n Key Atom) (env : List (Job n Key Atom))
  | code (program : Program n Key Atom) (env : List (Job n Key Atom))
  | fix (body : Term n Key Atom) (env : List (Job n Key Atom))
  | chain (x : Job n Key Atom) (frame : Frame n Key Atom)
  | stuck
  /-- Pending host diagnostic. Invalid atoms still produce an error. -/
  | abort (diagnostic : Atom)

inductive Frame (n : Nat) (Key Atom : Type) where
  | group (tail : Program n Key Atom) (env : List (Job n Key Atom))
  | apply (x : Job n Key Atom)
  | letE (body : Term n Key Atom) (env : List (Job n Key Atom))
  | branch (yes no : Job n Key Atom)
  | left (y : Job n Key Atom)
  | right (x : Object n Key Atom)
  | fst
  | snd
  | first (label : Nat) (tail : Job n Key Atom)
  | rest (label : Nat) (x : Object n Key Atom)
  | field (label : Nat)
  | variant (label : Nat)
  | emit (key : Key)
  | boundary (b : Boundary n Key)
  | handle (k : Key) (ret arm : Term n Key Atom) (env : List (Job n Key Atom))
  | resume (stack : List (Frame n Key Atom))
  | abort
end

/-- The external callback interpreter may itself issue requests,
call its argument or use any saved resumption. Its types are checked
semantically at every use of an external handle. -/
structure Machine (n : Nat) (Key Atom : Type) where
  tag : Atom → Base
  truth : Atom → Bool
  invoke : Atom → Job n Key Atom → Job n Key Atom

def Object.lookup (label : Nat) : Object n Key Atom → Option (Object n Key Atom)
  | .record i x tail => if label = i then some x else tail.lookup label
  | _ => none

def Object.isRecord : Object n Key Atom → Prop
  | .emptyRecord | .record .. => True
  | _ => False

def Object.callable : Object n Key Atom → Prop
  | .closure .. | .resume .. | .external .. | .abort => True
  | _ => False

/-- The newest skipped frame is outside every previously skipped frame. -/
def plug (stack : List (Frame n Key Atom)) (v : Object n Key Atom) : Job n Key Atom :=
  stack.foldr (fun f j => .chain j f) (.value v)

@[simp] theorem plug_cons (f : Frame n Key Atom) (stack : List (Frame n Key Atom))
    (v : Object n Key Atom) : plug (f :: stack) v = .chain (plug stack v) f := rfl

variable (M : Machine n Key Atom)

def call : Object n Key Atom → Job n Key Atom → Job n Key Atom
  | .closure body env, x => .eval body (x :: env)
  | .resume stack, x => .chain x (.resume stack)
  | .external handle, x => M.invoke handle x
  | .abort, x => .chain x .abort
  | _, _ => .stuck

def accept : Frame n Key Atom → Object n Key Atom → Job n Key Atom
  | .group tail env, v => .code tail (.value v :: env)
  | .apply arg, v => call M v arg
  | .letE body env, v => .eval body (.value v :: env)
  | .branch yes no, .leaf d => if M.truth d then yes else no
  | .left y, v => .chain y (.right v)
  | .right x, v => .value (.pair x v)
  | .fst, .pair x _ => .value x
  | .snd, .pair _ y => .value y
  | .first i tail, v => .chain tail (.rest i v)
  | .rest i v, tail => .value (.record i v tail)
  | .field i, v => ((v.lookup i).map Job.value).getD .stuck
  | .variant i, v => .value (.variant i v)
  | .emit i, v => .ask (raw i) v []
  | .boundary _, v => .value v
  | .handle _ ret _ env, v => .eval ret (.value v :: env)
  | .resume stack, v => plug stack v
  | .abort, .leaf a => .abort a
  | _, _ => .stuck

def enter (env : List (Job n Key Atom)) : Term n Key Atom → Job n Key Atom
  | .var i => env[i]?.getD .stuck
  | .lit a => .value (.leaf a)
  | .lam e => .value (.closure e env)
  | .app f x => .chain (.eval f env) (.apply (.eval x env))
  | .letE x y => .chain (.eval x env) (.letE y env)
  | .branch c x y => .chain (.eval c env) (.branch (.eval x env) (.eval y env))
  | .pair x y => .chain (.eval x env) (.left (.eval y env))
  | .fst x => .chain (.eval x env) .fst
  | .snd x => .chain (.eval x env) .snd
  | .emptyRecord => .value .emptyRecord
  | .record i x r => .chain (.eval x env) (.first i (.eval r env))
  | .field i x => .chain (.eval x env) (.field i)
  | .variant i x => .chain (.eval x env) (.variant i)
  | .request k x => .chain (.eval x env) (.emit k)
  | .boundary b x => .chain (.eval x env) (.boundary b)
  | .handler k x r a => .chain (.eval x env) (.handle k r a env)

variable [DecidableEq Key]

/-- A shallow arm receives the old stack without its own frame.
Every skipped handler and boundary remains in the resumed stack. -/
def route (m : Occurrence n Key) (d : Object n Key Atom) (stack : List (Frame n Key Atom)) :
    Frame n Key Atom → Job n Key Atom
  | .boundary b => .ask (b.transform m) d (.boundary b :: stack)
  | .handle key ret arm env =>
    if Capturable [key] m then
      .eval arm (.value d :: .value (.resume stack) :: env)
    else .ask m d (.handle key ret arm env :: stack)
  | f => .ask m d (f :: stack)

inductive Head (n : Nat) (Key Atom : Type) where
  | done (v : Object n Key Atom)
  | request (m : Occurrence n Key) (d : Object n Key Atom) (stack : List (Frame n Key Atom))
  | step (y : Job n Key Atom)
  | error
  /-- Only the host sees this outcome. There is no request or resumption. -/
  | abort (diagnostic : Atom)

def push (fr : Frame n Key Atom) : Head n Key Atom → Head n Key Atom
  | .done v => .step (accept M fr v)
  | .request m d stack => .step (route m d stack fr)
  | .step y => .step (.chain y fr)
  | .error => .error
  | .abort a => .abort a

def next : Job n Key Atom → Head n Key Atom
  | .value v => .done v
  | .ask m d stack => .request m d stack
  | .eval e env => .step (enter env e)
  | .code (.finish e) env => .step (.eval e env)
  | .code (.group rhs tail) env => .step (.chain (.fix rhs env) (.group tail env))
  | .fix rhs env => .step (.eval rhs (.fix rhs env :: env))
  | .chain j f => push M f (next j)
  | .stuck => .error
  | .abort a => if M.tag a = .str then .abort a else .error

end Yulang.UnifiedInference.ArrowPackets
