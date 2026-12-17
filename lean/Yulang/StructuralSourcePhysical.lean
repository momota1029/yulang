import Yulang.StructuralSourceMachine
import Yulang.WindowByteWordPort

/-!
# Static interfaces and physical execution, on the same instruction array

`verified` is the entry point. The checked solver visits determine the
program. Quantification over a legal client and an arbitrary log is
separate. The log checker must agree even if the caller supplies
ill-typed arguments or attempts to answer a value.
-/
namespace Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay.Reading

open Call (Op)
open ArrowPackets
open ArrowPackets.Windows
open ArrowPackets.Windows.Image (Word)
open Bytecode.Replay (Measurement Turn)
open Bytecode
open DictionaryParameters (Assignment)

variable {n : Nat} (r : Reading) (ops : List Instruction) (sites : List Nat)
    (events : List Event) (matched : r.checkEvents ops sites events)

def native (n : Nat) := Physical.prepare (runtime n)

def beginRun (matched : r.checkEvents ops sites events) (ws : List Word) :
    Physical.State n Op :=
  Physical.Trace.start (native n) (r.program ops n (r.code ops sites events matched))
    (Physical.Trace.arguments (Bytecode.inputs (inputs ws)))

theorem installed (ws : List Word) :
    Physical.Related (n := n) (r.beginRun ops sites events matched ws)
      (r.entry ops sites events matched ws) :=
  Physical.Trace.start_related (native n) _ (Physical.Trace.arguments_agree _)

open Physical.Eager (BareEnv BareTurns DirectPrefix)

theorem strictValues (ws : List Word) :
    BareEnv (n := n) (Physical.Trace.arguments (Bytecode.inputs (inputs ws))) := by
  apply Bytecode.Replay.arguments
  simp only [inputs,Bytecode.inputs,List.all_map,List.all_eq_true,Function.comp_apply]
  intro w _
  simp only [Windows.load,Windows.encode,Bytecode.putWork,Bytecode.putItem,
    Bytecode.Replay.simple]

structure Verified (units : List Nat) (left right : Clients n) (cut : Nat) : Prop where
  static : r.Assurance ops sites events matched units left right cut
  safety : ∀ (τ : Parameters n) ws, r.Fits τ ws → ∀ c : Computation n,
    Public c.1 → claims r.trial τ c → ∀ depth,
      Physical.Prefix (native n) (api (machine n) (bare r.scope) τ)
        depth c (r.beginRun ops sites events matched ws)
  exactLog : ∀ ws (turns : List (Turn n Op)) actual,
    Bytecode.Replay.check (runtime n) turns (r.entry ops sites events matched ws) actual ↔
      actual = Physical.Trace.measure (native n) (turns.map Physical.Trace.load)
        (some (r.beginRun ops sites events matched ws))
  directSafety : ∀ (τ : Parameters n) ws, r.Fits τ ws → ∀ c : Computation n,
    Public c.1 → claims r.trial τ c → ∀ depth,
      DirectPrefix (native n) (api (machine n) (bare r.scope) τ)
        depth c (r.beginRun ops sites events matched ws)
  directLog : ∀ ws (turns : List (Turn n Op)) actual,
    BareTurns (turns.map Physical.Trace.load) →
    (Bytecode.Replay.check (runtime n) turns (r.entry ops sites events matched ws) actual ↔
      actual = Physical.Eager.measure (native n) Physical.Eager.direct (turns.map Physical.Trace.load)
        (some (r.beginRun ops sites events matched ws)))

theorem verified (units : List Nat) (left right : Clients n) (cut : Nat)
    (checked : check r.trial) (caps : maximal r.trial units) :
    r.Verified ops sites events matched units left right cut := by
  have a := r.assure ops sites events matched units left right cut checked caps
  obtain ⟨_,_,_,_,safe⟩ := a.safe
  have control := fun τ ws fit c pub member depth =>
    (Physical.prefix_control (native n) _ depth c (r.installed ops sites events matched ws)).mpr
      (safe τ ws fit c pub member depth)
  refine ⟨a,control,fun ws turns actual =>
    Physical.Trace.checked_iff (native n) (Physical.Trace.loads turns)
      (r.installed ops sites events matched ws) actual,?_,?_⟩
  · intro τ ws fit c pub member depth
    have full := control τ ws fit c pub member depth
    exact Physical.Eager.direct_prefix _ _ depth c
      (Physical.Eager.start_bare _ _ (strictValues ws))
      ((Physical.Eager.prefix_iff _ _ depth c (s := r.beginRun ops sites events matched ws)
        (t := r.beginRun ops sites events matched ws) rfl).mpr full)
  · intro ws turns actual ports
    exact Physical.Eager.direct_checked (native n) (Physical.Trace.loads turns)
      (r.installed ops sites events matched ws)
      (Physical.Eager.start_bare _ _ (strictValues ws)) ports actual

/-- Accepted samples preserve the answer of the specification and the
actual physical fetch count. The total includes all external exchanges. -/
theorem inspectLog {units : List Nat} {left right : Clients n} {cut : Nat}
    (valid : r.Verified ops sites events matched units left right cut)
    (ws : List Word) (turns : List (Turn n Op)) (actual : List (Measurement Op))
    (ok : Bytecode.Replay.check (runtime n) turns (r.entry ops sites events matched ws) actual)
    (words : turns.all Bytecode.Replay.offered)
    (σ : Assignment n Op Symbols) :
    actual = Physical.Eager.measure (native n) Physical.Eager.direct (turns.map Physical.Trace.load)
      (some (r.beginRun ops sites events matched ws)) ∧
    actual.map Measurement.seen = Bytecode.Replay.reference (runtime n) turns
      ((Certified.referenceRun (declarations n) (r.context n) (r.expression n)
        σ (inputs ws)).map Windows.start) ∧ actual.length ≤ turns.length ∧
    (actual.map fun m => m.fetches + m.exchange).sum ≤
      (turns.map fun t => t.extra + 2).sum := by
  have h := r.measured ops sites events matched valid.static ws turns actual ok σ
  exact ⟨(valid.directLog ws turns actual (Bytecode.Replay.offers turns words)).mp ok,h.1,Bytecode.Replay.total h.2⟩

end Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay.Reading
