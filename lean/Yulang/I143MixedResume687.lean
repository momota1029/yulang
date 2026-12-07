import Yulang.I143MixedColumns687

/-! Source-backed record and payload views are returned together.
The recursion only follows children of the original syntax. -/
namespace Yulang.I143.C687.MixedResume
open C684 C685 C686
open Core.PresenceGeneration (TyTerm)
open UniversalPiece (Piece)

variable {n : Nat} {α : Type}

structure Views (t : TyTerm (α ⊕ Fin n)) where
  record? : Option {s : SplitOpenPiece.Source n α // s.code = t}
  payload? : Option {p : Piece n α // p.term = t}

def fromRecord (t : TyTerm (α ⊕ Fin n))
    (s : Option {z : SplitOpenPiece.Source n α // z.code = t}) : Views t :=
  ⟨s,(s.map fun z => ⟨z.val.asPiece,z.property⟩).orElse (fun _ => (MixedCellDecoder.decode t).orElse fun _ => (JoinParser.scan t).payload?)⟩

def scan : (t : TyTerm (α ⊕ Fin n)) → Views t
  | .union a b => fromRecord _ ((((JoinParser.scan (.union a b)).record?).map fun s => ⟨SplitAlgebraPiece.tie s.val,s.property⟩).orElse fun _ => do
      let L ← (scan a).record?
      let R ← (scan b).record?
      let z ← MixedColumns.combine true L.val R.val
      some ⟨z.val,by
        have h := z.property
        change z.val.code = TyTerm.union L.val.code R.val.code at h
        rw [h,L.property,R.property]⟩)
  | .inter a b => fromRecord _ (do
      let L ← (scan a).record?
      let R ← (scan b).record?
      let z ← MixedColumns.combine false L.val R.val
      some ⟨z.val,by
        have h := z.property
        change z.val.code = TyTerm.inter L.val.code R.val.code at h
        rw [h,L.property,R.property]⟩)
  | .record l p r => fromRecord _ (do
      let rest ← (scan r).record?
      let head ← (scan p).payload?
      some ⟨SplitOpenParser.install rest.val l head.val,by
        change TyTerm.record l head.val.term rest.val.code = _
        rw [head.property,rest.property]⟩)
  | .recordDefault l source f => fromRecord _ (do
      let source' ← (scan source).record?
      let filled ← SplitOptionalParser.fill source'.val l f
      some ⟨filled.val,by rw [filled.property,source'.property]⟩)
  | .pair a b =>
    let p : Option {p : Piece n α // p.term = .pair a b} := do
      let a' ← (scan a).payload?
      let b' ← (scan b).payload?
      pure ⟨UniversalPiece.pair a'.val b'.val,by
        simp only [UniversalPiece.pair,a'.property,b'.property]⟩
    ⟨none,p.orElse fun _ => (JoinParser.scan (.pair a b)).payload?⟩
  | .variant k a =>
    let p : Option {p : Piece n α // p.term = .variant k a} := do
      let a' ← (scan a).payload?
      pure ⟨UniversalPiece.variant k a'.val,by simp only [UniversalPiece.variant,a'.property]⟩
    ⟨none,p.orElse fun _ => (JoinParser.scan (.variant k a)).payload?⟩
  | t =>
    let views := JoinParser.scan t
    ⟨views.record?.map (fun s => ⟨SplitAlgebraPiece.tie s.val,s.property⟩),(MixedCellDecoder.decode t).orElse fun _ => views.payload?⟩
termination_by structural t => t

def lower : ProbeContext.LowerDecoder n α := ProbeContext.lower SelfPiece.select fun t =>
  (((scan t).payload?).map fun p => ⟨DirectionalPiece.lowerBound p.val,p.property⟩).orElse
    fun _ => DeepSplit.lower t

def upper : ProbeContext.UpperDecoder n α := ProbeContext.upper lower fun t =>
  (((scan t).payload?).map fun p => ⟨UpperContext.ofUniversal p.val,p.property⟩).orElse
    fun _ => DeepSplit.upper t

def entry : C683.Pipeline.Entry := UpperResume.extendEntry DeepSplit.entry upper

abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @UpperResume.check s DeepSplit.entry upper
abbrev readback {s : Nat} := @UpperResume.readback s DeepSplit.entry upper

theorem settled {s : Nat} (i : Yulang.I142.C677.Input s)
    (prior : ∀ f : C681.EnvelopeResume.F s, DeepSplit.run i ≠ .deferred f) :
    run i = DeepSplit.run i :=
  UpperResume.passthrough DeepSplit.entry upper i prior

theorem pending_exact {s : Nat} (i : Yulang.I142.C677.Input s)
    (f : C681.EnvelopeResume.F s) (h : run i = .deferred f)
    (out : CommonEffectRequestGeneration.Computation) :
    f.Holds (Core.PresenceGeneration.extend Empty.elim out) ↔ Yulang.I142.C677.Declarative i out :=
  entry.pending i f h out

end Yulang.I143.C687.MixedResume
