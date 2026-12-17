import Yulang.StructuralSourceEvents
import Yulang.WindowByteReplay

/-!
# From a solver visit to a scheduled execution

The first part is independent of any samples. A source reading that passes
the graph, maximality and event checks determines the entry address. Its
published instances support every legal finite interaction with that entry.
The second part checks all machine observations, even for a driver making
an illegal call. The reference starts by doing the slow dictionary lookup
on the resolved term. No relationship between the two starts is an input.
-/
namespace Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay.Reading

open Call (Op)
open ArrowPackets
open ArrowPackets.Windows
open ArrowPackets.Windows.Image (Word)
open Bytecode.Replay (Measurement Turn)
open DictionaryParameters (Assignment)

variable {n : Nat} (r : Reading) (ops : List Instruction) (sites : List Nat)
    (events : List Event) (matched : r.checkEvents ops sites events)

def entry (matched : r.checkEvents ops sites events) (ws : List Word) :
    Bytecode.State n Op :=
  r.launch ops (r.code ops sites events matched) (inputs ws)

theorem start_tree (σ : Assignment n Op Symbols) (ws : List Word) :
    some (r.entry ops sites events matched ws).tree =
      (Certified.referenceRun (declarations n) (r.context n) (r.expression n) σ
        (inputs ws)).map Windows.start := by
  have h := Bytecode.run_eq (Δ := declarations n) (σ := σ) (env := inputs ws)
    (Certified.emit (declarations n) (r.expression n) [] [])
  rw [r.launch_eq ops (r.code ops sites events matched),
    Option.map_some] at h
  exact h.trans (Certified.start_eq ..)

structure Assurance (units : List Nat) (left right : Clients n) (cut : Nat) : Prop where
  resolves : decode ops = some r.body ∧ sites.Nodup ∧ events.filterMap Event.site = sites ∧
    ∀ j : Nat, events[j]?.map Event.label = (visits r.scope r.body)[j]?
  safe : ∃ I, r.infer left right cut = some I ∧ r.Published units I ∧
    (Bytecode.lower (dictionaries n) I.code).body =
      r.program ops n (r.code ops sites events matched) ∧
    ∀ (τ : Parameters n) ws, r.Fits τ ws → ∀ c : Computation n,
      Public c.1 → claims r.trial τ c → ∀ depth,
        Bytecode.Control.Prefix (runtime n) (api (machine n) (bare r.scope) τ)
          depth c (r.entry ops sites events matched ws)
  runs : ∀ (σ : Assignment n Op Symbols) ws (turns : List (Turn n Op)),
    let actual := Bytecode.Replay.measure (runtime n) turns
      (some (r.entry ops sites events matched ws))
    actual.map Measurement.seen = Bytecode.Replay.reference (runtime n) turns
      ((Certified.referenceRun (declarations n) (r.context n) (r.expression n)
        σ (inputs ws)).map Windows.start) ∧ Bytecode.Replay.charged turns actual

theorem assure (units : List Nat) (left right : Clients n) (cut : Nat)
    (checked : check r.trial) (caps : maximal r.trial units) :
    r.Assurance ops sites events matched units left right cut := by
  refine ⟨(r.checkEvents_iff ops sites events).mp matched,?_,?_⟩
  · obtain ⟨I,built,published,program,safe⟩ :=
      r.sound ops (r.code ops sites events matched) left right cut units checked caps
    exact ⟨I,built,published,program,fun τ ws fit c pub member depth =>
      (Bytecode.Control.prefix_iff ..).mpr (safe τ ws fit c pub member depth)⟩
  · intro σ ws turns
    rw [← r.start_tree ops sites events matched σ ws]
    exact ⟨Bytecode.Replay.correspondence _ _ (some _), Bytecode.Replay.bounded ..⟩

theorem measured {units : List Nat} {left right : Clients n} {cut : Nat}
    (guarantee : r.Assurance ops sites events matched units left right cut)
    (ws : List Word) (turns : List (Turn n Op)) (actual : List (Measurement Op))
    (ok : Bytecode.Replay.check (runtime n) turns (r.entry ops sites events matched ws) actual)
    (σ : Assignment n Op Symbols) :
    actual.map Measurement.seen = Bytecode.Replay.reference (runtime n) turns
      ((Certified.referenceRun (declarations n) (r.context n) (r.expression n)
        σ (inputs ws)).map Windows.start) ∧ Bytecode.Replay.charged turns actual := by
  rw [← of_decide_eq_true ok]
  exact guarantee.runs σ ws turns

end Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay.Reading
