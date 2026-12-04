import Yulang.GeneralDeclarativeI65I74SurfaceA2I124StageTwoRepairProof633

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open SurfaceA1Goal570 (returned)

set_option maxHeartbeats 1200000

def WrittenDecls635 (f : Source2) : Prop :=
  ∀ (j : Nat) (d : Impl2), f.rows[j]? = some (.impl d) →
    ∃ k r, MultiHeadWritten f j d k r ∧ d.heads.length = 2 ∧
      (d.heads.flatMap Pat.vars).Nodup ∧ MultiBodyWritten f d r ∧
      ∀ w ∈ d.wheres, RawWhereWritten f d w

/-- Written grammar and release evidence only. Neither ordinary
eligibility nor reaching a consumer-side projection is an input. -/
def RawAuthored635 (f : Source2) (p : ProjectionAt) (x : RawProducer)
    (left right : Shape) : Prop :=
  ProjectionWritten f.shadow p ∧ RawProducerWritten f.shadow p x ∧
  I121.WrittenRecUse (recView f.shadow) ∧ f.recursion.annotation = x.outputName ∧
  ArgsActuallyWritten f ∧ WrittenShape f f.consumer.first left ∧
  WrittenShape f f.consumer.second right ∧ f.consumer.method ≠ f.producer.method ∧
  (∀ (j : Nat) (d : Role629), f.rows[j]? = some (.legacy (.role d)) → d.method ≠ f.consumer.method) ∧
  (∀ (j : Nat) (r : Role2), f.rows[j]? = some (.role r) → r.declaration.method ≠ f.producer.method) ∧
  WrittenDecls635 f

/-- A missing ordinary match is an explicit result of the known call,
not an excluded caller premise. K2 and projection are not conflated. -/
def ElectionWritten635 (f : Source2) (l r : Shape) : Option Result → Prop
  | some outcome => WideResultWritten f l r outcome
  | none => ¬ RawCycleAtPosition f l r ∧ ∀ i, ¬ PairMatch f l r i

structure Report635 where
  producer : Nat
  consumer : Nat
  root : Nat
  election : Option Result
  deriving DecidableEq, Repr

structure Wire635 where
  release : GroundRelease
  argumentRead : I121.FreshRead
  freshGraph : I121.FreshGraph
  inputs : List InputSite
  visits : List Seat2
  bodies : List I122.BodyEvidence
  projectionPhase : Option (Option Reserved2)
  deriving DecidableEq, Repr

/-- Replay the approved release and complete ordinary scan. The finite
election and supported projection phase are two outputs. In particular a
failed reservation is never disguised as a fabricated equality. -/
def run635 (f : Source2) (q : Nat) : Option (Report635 × Wire635) := do
  if q != f.consumerRow || !validGroundSeparation f then none else
    let use ← unique ([0,1].filterMap (writtenUse f))
    if !I121.checkRecUse (recView f.shadow) then none else
      let p ← projectionAt f.shadow
      let b ← produce f.shadow p
      let readback ← read f.shadow b
      let previous ← fresh f.shadow readback
      let a : I121.FreshRead := {readback with grant := {readback.grant with useSite := use}}
      let g : I121.FreshGraph := {previous with fieldSite := f.fieldSite,recCallSite := f.recCallSite}
      let xs ← inputsOf f g
      if !validMultiArities f then none else
        let tape := (List.range f.rows.length).filterMap (matchingSeat f xs)
        let metadata ← tape.mapM (meta2WithUniqueMembersI124 f)
        let election := inspectResult xs tape
        let phase := election.bind (repairedFinal633 f p b tape)
        return (⟨f.producerRow,q,b.base.root,election⟩,⟨b,a,g,xs,tape,metadata,phase⟩)

def check635 (bytes : ByteArray) (q : Nat) (c : Report635) (w : Wire635) : Bool :=
  decide ((decodeTrial bytes >>= fun f => run635 f q) = some (c,w))

/-- Physical position receipt is tied to the two written spans and input
shapes; no fixed four-slot positional tape is used in this conclusion. -/
def PortsWritten635 (f : Source2) (l r : Shape) (w : Wire635) : Prop :=
  ∃ a b, w.inputs = [a,b] ∧ a.position = 0 ∧ b.position = 1 ∧
    a.bytes = f.argSite 0 ∧ b.bytes = f.argSite 1 ∧ a.shape = l ∧ b.shape = r ∧
    a.actual = (match l with | .cycle n => n | _ => 32*f.size) ∧
    b.actual = (match r with | .cycle n => n | _ => 32*f.size+1) ∧
    ∀ s ∈ w.visits, ∀ v ∈ s.visits,
      (v.position = 0 ∧ v.argSite = a.bytes ∧ v.endpoint = a.actual) ∨
      (v.position = 1 ∧ v.argSite = b.bytes ∧ v.endpoint = b.actual)

def AnswerWritten635 (f : Source2) (p : ProjectionAt) (x : RawProducer) (l r : Shape)
    (c : Report635) (w : Wire635) : Prop :=
  c.producer = f.producerRow ∧ c.consumer = f.consumerRow ∧ c.root = x.root ∧
  ElectionWritten635 f l r c.election ∧ PortsWritten635 f l r w ∧
  (w.projectionPhase.isSome = true ↔ c.election.isSome = true ∧ RawProjectionPhase f p x l r)

/-- Fixed A statement, with whole-byte forward and reverse directions.
The caller presents the original and occurrence together with the purely
written relation. Classification and phase availability are conclusions. -/
def ScopedWrittenOnlyMultiI126635 : Prop :=
  ∀ bytes q,
    (∀ f, CanonicalMulti bytes q f → ∀ p x l r, RawAuthored635 f p x l r →
      ∃ c w, AnswerWritten635 f p x l r c w ∧ check635 bytes q c w = true) ∧
    (∀ c w, check635 bytes q c w = true →
      ∃ f p x l r, CanonicalMulti bytes q f ∧ RawAuthored635 f p x l r ∧
        AnswerWritten635 f p x l r c w)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
