import Yulang.WindowByteEagerLink

/-!
# Direct native entry for simple public arguments

This adapter checks the representations emitted by the scalar test driver.
It does not restrict what the program can construct, save, duplicate, or
return. `Eager.direct_start` is the entry for richer jobs.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Replay

open Byte (PC)
open Physical.Eager
variable {n : Nat} {Key : Type}

def simple : Bytecode.Work n Key → Bool
  | .value (.leaf _) | .value .abort | .value (.external _) => true
  | _ => false

def offered (t : Turn n Key) : Bool :=
  match t.input with
  | none | some (.answer (.leaf _)) => true
  | some (.callResult x) | some (.callResume x) | some (.callPayload x) => simple x
  | _ => false

theorem arguments (xs : Bytecode.Env n Key) (h : xs.all simple) :
    BareEnv (Physical.Trace.arguments xs) := by
  induction xs with
  | nil => exact BareEnv.nil
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    refine BareEnv.cons ?_ (ih h.2)
    have ready := h.1
    unfold simple at ready
    split at ready <;> simp only [Work.tree,Item.tree,Windows.Work.read,Windows.Item.read,
      Physical.putWork,Physical.putItem] <;>
      first | contradiction | exact .value .leaf | exact .value .abort | exact .value .external

theorem offers (ts : List (Turn n Key)) (h : ts.all offered) :
    BareTurns (ts.map Physical.Trace.load) := by
  rintro x hx f hf
  obtain ⟨⟨m,q⟩,hq,rfl⟩ := List.mem_map.mp hx
  have good := List.all_eq_true.mp h _ hq
  cases q with
  | none => contradiction
  | some a =>
    change some _ = some _ at hf
    cases hf
    cases a with
    | answer v =>
      cases v <;> first | contradiction | skip
      simp only [intent,Item.tree,Windows.decode,Windows.Item.read,Physical.send,
        Physical.putItem,BareFeed]
      exact BareItem.leaf
    | callPayload x | callResume x | callResult x =>
      change simple x = true at good
      unfold simple at good
      split at good <;> first | contradiction | skip
      all_goals
        simp only [intent,Work.tree,Item.tree,Windows.decode,Windows.Work.read,
          Windows.Item.read,Physical.send,Physical.putWork,Physical.putItem,BareFeed]
        first | exact .value .leaf | exact .value .abort | exact .value .external

theorem native [DecidableEq Key] (table : Bytecode.Runtime n Key) (p : PC n Key Image.Word)
    (args : Bytecode.Env n Key) (turns : List (Turn n Key))
    (actual : List (Measurement Key)) (jobs : args.all simple)
    (ports : turns.all offered) :
    check table turns (start table p args) actual ↔
      actual = Physical.Eager.measure (Physical.prepare table) direct
        (turns.map Physical.Trace.load)
        (some (Physical.Trace.start (Physical.prepare table) p (Physical.Trace.arguments args))) :=
  direct_start table p args turns actual (arguments _ jobs) (offers _ ports)

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Replay
