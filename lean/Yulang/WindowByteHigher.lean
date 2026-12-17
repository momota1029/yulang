import Yulang.WindowByteEagerLink

/-!
# Higher-order inputs recorded by construction

An opaque observation cannot serve as an input. Instead, a trace carries
the actual producer instructions and refers to their results by slot.
A producer may bind any earlier slots, including closures, continuations
and unevaluated code. Indices start at zero for the most recent binding.

A delayed job sees precisely its explicit bindings. A launched producer
and the main program get the global handles first. Every producer run
is observed even if it yields no usable slot. A missing slot, a delayed
answer or an unavailable result rejects setup. This is distinct from an
exchange rejected during execution, whose last measurement remains.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Higher

open Image (Word)
open Byte (PC)
open Replay (Measurement Output)
open Physical hiding Item Work Pulse Runtime State Feed Env

variable {n : Nat} {Key V J : Type}

inductive Pick where
  | result
  | payload

inductive Source (n : Nat) (Key : Type) where
  | word (w : Word)
  | external (w : Word)
  | abort
  | delay (p : PC n Key Word) (bindings : List Nat)
  | obtain (kind : Pick) (p : PC n Key Word) (bindings : List Nat) (extra : Nat)

structure Trial (n : Nat) (Key : Type) where
  sources : List (Source n Key)
  program : PC n Key Word
  bindings : List Nat
  turns : List (Nat × Option (Action Nat Nat))

structure Sample (Key : Type) where
  output : Output Key
  fetches : Nat
  deriving DecidableEq

structure Report (Key : Type) where
  providers : List (Sample Key)
  body : Option (List (Measurement Key))
  deriving DecidableEq

abbrev Slot (V J : Type) := Sum V J
abbrev Turn (V J : Type) := Nat × Option (Action V J)

/-- The same plan runs against two implementations with independent
values, jobs, continuations and instruction readers. -/
structure Port (n : Nat) (Key V J : Type) where
  word : Word → V
  external : Word → V
  abort : V
  value : V → J
  code : PC n Key Word → List J → J
  collect : Pick → PC n Key Word → List J → Nat → Sample Key × Option V
  consume : PC n Key Word → List J → List (Turn V J) → List (Measurement Key)

variable (M : Port n Key V J) (xs : List (Slot V J))

def job : Slot V J → J
  | .inl v => M.value v
  | .inr x => x

def bindings : List Nat → Option (List J)
  | [] => some []
  | i :: is => do
    let x ← xs[i]?
    return job M x :: (← bindings is)

/-- Only an already available value can answer an operation. Arguments
to function, payload and resumption calls can also be computations. -/
def input : Option (Action Nat Nat) → Option (Option (Action V J))
  | none => some none
  | some (.answer i) =>
    match xs[i]? with
    | some (.inl v) => some (some (.answer v))
    | _ => none
  | some (.callResult i) => xs[i]?.map fun x => some (.callResult (job M x))
  | some (.callPayload i) => xs[i]?.map fun x => some (.callPayload (job M x))
  | some (.callResume i) => xs[i]?.map fun x => some (.callResume (job M x))

def actions : List (Nat × Option (Action Nat Nat)) → Option (List (Turn V J))
  | [] => some []
  | (m,i) :: is => do
    let f ← input M xs i
    return (m,f) :: (← actions is)

def reject : Report Key := ⟨[],none⟩

def provide (trial : Trial n Key) : List (Source n Key) → List (Slot V J) → Report Key
  | [], slots => ⟨[],do
      let args ← bindings M slots trial.bindings
      let turns ← actions M slots trial.turns
      return M.consume trial.program args turns⟩
  | .word w :: rest, slots => provide trial rest (.inl (M.word w) :: slots)
  | .external w :: rest, slots => provide trial rest (.inl (M.external w) :: slots)
  | .abort :: rest, slots => provide trial rest (.inl M.abort :: slots)
  | .delay p indices :: rest, slots =>
    match bindings M slots indices with
    | none => reject
    | some jobs => provide trial rest (.inr (M.code p jobs) :: slots)
  | .obtain kind p indices m :: rest, slots =>
    match bindings M slots indices with
    | none => reject
    | some jobs =>
      let (sample,result) := M.collect kind p jobs m
      let cont := match result with
        | none => reject
        | some v => provide trial rest (.inl v :: slots)
      {cont with providers := sample :: cont.providers}

def report (t : Trial n Key) := provide M t t.sources []

def claimed : Pick → Pulse n Key → Option (Item n Key)
  | .result, .done x => some x
  | .payload, .request _ x _ => some x
  | _, _ => none

def captured : Pick → Physical.Pulse n Key → Option (Physical.Item n Key)
  | .result, .done x => some x
  | .payload, .request _ x _ => some x
  | _, _ => none

def logicalTurn (t : Turn (Item n Key) (Work n Key)) : Replay.Turn n Key := ⟨t.1,t.2⟩

def physicalTurn (t : Turn (Physical.Item n Key) (Physical.Work n Key)) : Trace.Turn n Key :=
  ⟨t.1,t.2⟩

variable [DecidableEq Key]

def logical (R : Runtime n Key) : Port n Key (Item n Key) (Work n Key) where
  word := .leaf
  external := .external
  abort := .abort
  value := .value
  code := .code
  collect kind p args m :=
    let (h,bill) := Control.drive R m (Replay.start R p args)
    (⟨Replay.inspect h,bill⟩,claimed kind h)
  consume p args turns := Replay.measure R (turns.map logicalTurn) (some (Replay.start R p args))

def physical (R : Physical.Runtime n Key) :
    Port n Key (Physical.Item n Key) (Physical.Work n Key) where
  word := .leaf
  external := .external
  abort := .abort
  value := .value
  code := .code
  collect kind p args m :=
    let (h,bill) := Eager.drive R Eager.direct m (Trace.start R p args)
    (⟨Trace.inspect h,bill⟩,captured kind h)
  consume p args turns := Eager.measure R Eager.direct (turns.map physicalTurn)
    (some (Trace.start R p args))

def check (R : Runtime n Key) (t : Trial n Key) (actual : Report Key) : Bool :=
  decide (report (logical R) t = actual)

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Higher
