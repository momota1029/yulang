import Yulang.I143OpenJoinPieces686

/-! Certified union of source-backed open profiles; shared payloads
must have a real endpoint certificate before the adapter runs. -/
namespace Yulang.I143.C686.JoinParser
open C684 C685
open Core.PresenceGeneration (TyTerm)
open UniversalPiece (Piece)

variable {n : Nat} {α : Type}

structure Views (t : TyTerm (α ⊕ Fin n)) where
  record? : Option {s : OpenPiece.Source n α // s.code = t}
  payload? : Option {p : Piece n α // p.term = t}

def fromRecord (t : TyTerm (α ⊕ Fin n))
    (s : Option {z : OpenPiece.Source n α // z.code = t}) : Views t :=
  ⟨s,(s.map fun z => ⟨z.val.asPiece,z.property⟩).orElse (fun _ => OpenParser.parse t)⟩

def scan : (t : TyTerm (α ⊕ Fin n)) → Views t
  | .union a b => fromRecord _ ((OpenParser.mixedJoin a b).orElse fun _ => do
      let L ← (scan a).record?
      let R ← (scan b).record?
      let m ← OpenJoinPieces.merge L.val R.val
      some ⟨m.val,by rw [m.property,L.property,R.property]⟩)
  | .record l p r => fromRecord _ (do
      let rest ← (scan r).record?
      let head ← (scan p).payload?
      some ⟨RequiredParser.add l rest.val head.val,by
        change TyTerm.record l head.val.term rest.val.code = _
        rw [head.property,rest.property]⟩)
  | .recordDefault l source f => fromRecord _ (do
      let source' ← (scan source).record?
      let filled ← RequiredParser.fill l source'.val f
      some ⟨filled.val,by rw [filled.property,source'.property]⟩)
  | .pair a b =>
    let p : Option {p : Piece n α // p.term = .pair a b} := do
      let a' ← (scan a).payload?
      let b' ← (scan b).payload?
      pure ⟨UniversalPiece.pair a'.val b'.val,by
        simp only [UniversalPiece.pair,a'.property,b'.property]⟩
    ⟨none,p.orElse fun _ => OpenParser.parse (.pair a b)⟩
  | .variant k a =>
    let p : Option {p : Piece n α // p.term = .variant k a} := do
      let a' ← (scan a).payload?
      pure ⟨UniversalPiece.variant k a'.val,by simp only [UniversalPiece.variant,a'.property]⟩
    ⟨none,p.orElse fun _ => OpenParser.parse (.variant k a)⟩
  | t => ⟨none,OpenParser.parse t⟩
termination_by structural t => t

def lower : ProbeContext.LowerDecoder n α := ProbeContext.lower SelfPiece.select fun t =>
  (((scan t).payload?).map fun p => ⟨DirectionalPiece.lowerBound p.val,p.property⟩).orElse
    fun _ => RecursiveRecord.lower t

def upper : ProbeContext.UpperDecoder n α := ProbeContext.upper lower fun t =>
  (((scan t).payload?).map fun p => ⟨UpperContext.ofUniversal p.val,p.property⟩).orElse
    fun _ => RecursiveRecord.upper t

def entry : C683.Pipeline.Entry := UpperResume.extendEntry RecursiveRecord.entry upper

abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @UpperResume.check s RecursiveRecord.entry upper
abbrev readback {s : Nat} := @UpperResume.readback s RecursiveRecord.entry upper

theorem settled {s : Nat} (i : Yulang.I142.C677.Input s)
    (prior : ∀ f : C681.EnvelopeResume.F s, RecursiveRecord.run i ≠ .deferred f) :
    run i = RecursiveRecord.run i :=
  UpperResume.passthrough RecursiveRecord.entry upper i prior

theorem pending_exact {s : Nat} (i : Yulang.I142.C677.Input s)
    (f : C681.EnvelopeResume.F s) (h : run i = .deferred f)
    (out : CommonEffectRequestGeneration.Computation) :
    f.Holds (Core.PresenceGeneration.extend Empty.elim out) ↔ Yulang.I142.C677.Declarative i out :=
  entry.pending i f h out

end Yulang.I143.C686.JoinParser
