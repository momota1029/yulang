import ProducerEvidence658

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C658

/-- Retain the meaningful producer data, without treating the inherited
source record's consumer field as evidence of a recursive wire. -/
structure ProducerFootprint where
  lexical : List KeptDecl
  declarations : List Decl629
  recursion : I121.Rec
  earlierCall : Call
  projection : ProjectionAt
  release : GroundRelease

def ProducerFootprint.ofProducer (p : UpperProducer655) : ProducerFootprint :=
  ⟨p.lexical,p.source.decls,p.source.recursion,p.source.producer,p.projection,p.release⟩

/-- The complete release data, including type/body selections, and its
normalized projection do not depend on the consumer field stored in
the old source record. The lexical prerequisites are still required. -/
theorem producer_footprint_ignores_terminal658 (e : ReadEntry) (row : BoundRow655)
    (t u : UpperTerminal655) :
    (readUpperProducer655 e t row).map ProducerFootprint.ofProducer =
      (readUpperProducer655 e u row).map ProducerFootprint.ofProducer := by
  cases stub : readReleaseStub e with
  | none => simp [readUpperProducer655,stub]
  | some s =>
    cases prelude : readUpperPrelude655 row (prefixBeforeRelease e) with
    | none => simp [readUpperProducer655,stub,prelude]
    | some ds =>
      have proj : projectionAt (producerView655 t s ds) =
          projectionAt (producerView655 u s ds) := rfl
      cases g : projectionAt (producerView655 u s ds) with
      | none => simp only [readUpperProducer655,Option.bind_eq_bind,Option.bind_some,Option.bind_none,
          Option.map_none,stub,prelude,proj,g]
      | some a =>
        have generation : produce (producerView655 t s ds) a =
            produce (producerView655 u s ds) a := rfl
        cases made : produce (producerView655 u s ds) a with
        | none => simp only [readUpperProducer655,Option.bind_eq_bind,Option.bind_some,Option.bind_none,
            Option.map_none,stub,prelude,proj,g,generation,made]
        | some r =>
          have checked : checkProducerAnnotation655 (producerView655 t s ds) r =
              checkProducerAnnotation655 (producerView655 u s ds) r := rfl
          simp only [readUpperProducer655,Option.bind_eq_bind,Option.bind_some,
            stub,prelude,proj,g,generation,made,checked]
          split <;> rfl

/-- This locality is about the producer combinator, not about arbitrary
edits to raw inputs. It requires the same earlier stub and prelude
when transporting to a different entry. -/
theorem producer_footprint_transports_agreed_prelude658
    (e f : ReadEntry) (row otherRow : BoundRow655) (t u : UpperTerminal655)
    (stub : readReleaseStub e = readReleaseStub f)
    (prelude : readUpperPrelude655 row (prefixBeforeRelease e) =
      readUpperPrelude655 otherRow (prefixBeforeRelease f)) :
    (readUpperProducer655 e t row).map ProducerFootprint.ofProducer =
      (readUpperProducer655 f u otherRow).map ProducerFootprint.ofProducer := by
  calc
    _ = (readUpperProducer655 e u row).map ProducerFootprint.ofProducer :=
      producer_footprint_ignores_terminal658 e row t u
    _ = _ := by simp only [readUpperProducer655,stub,prelude]

#print axioms producer_footprint_ignores_terminal658
#print axioms producer_footprint_transports_agreed_prelude658
end C658
