import Yulang.I143CertifiedColumns687

/-! Source-backed record and payload views are returned together.
The recursion only follows children of the original syntax. -/
namespace Yulang.I143.C687.CertifiedCellResume
open C684 C685 C686
open Core.PresenceGeneration (TyTerm)
open UniversalPiece (Piece)

variable {n : Nat} {α : Type}

structure Views (t : TyTerm (α ⊕ Fin n)) where
  record? : Option {s : SplitOpenPiece.Source n α // s.code = t}
  payload? : Option {p : Piece n α // p.term = t}

def fromRecord (decoder : CertifiedColumns.Decoder n α) (t : TyTerm (α ⊕ Fin n))
    (s : Option {z : SplitOpenPiece.Source n α // z.code = t}) : Views t :=
  ⟨s,(s.map fun z => ⟨z.val.asPiece,z.property⟩).orElse (fun _ => (decoder t).orElse fun _ => (JoinParser.scan t).payload?)⟩

def scan (decoder : CertifiedColumns.Decoder n α) : (t : TyTerm (α ⊕ Fin n)) → Views t
  | .union a b => fromRecord decoder _ ((((JoinParser.scan (.union a b)).record?).map fun s => ⟨SplitAlgebraPiece.tie s.val,s.property⟩).orElse fun _ => do
      let L ← (scan decoder a).record?
      let R ← (scan decoder b).record?
      let z ← CertifiedColumns.combine decoder true L.val R.val
      some ⟨z.val,by
        have h := z.property
        change z.val.code = TyTerm.union L.val.code R.val.code at h
        rw [h,L.property,R.property]⟩)
  | .inter a b => fromRecord decoder _ (do
      let L ← (scan decoder a).record?
      let R ← (scan decoder b).record?
      let z ← CertifiedColumns.combine decoder false L.val R.val
      some ⟨z.val,by
        have h := z.property
        change z.val.code = TyTerm.inter L.val.code R.val.code at h
        rw [h,L.property,R.property]⟩)
  | .record l p r => fromRecord decoder _ (do
      let rest ← (scan decoder r).record?
      let head ← (scan decoder p).payload?
      some ⟨SplitOpenParser.install rest.val l head.val,by
        change TyTerm.record l head.val.term rest.val.code = _
        rw [head.property,rest.property]⟩)
  | .recordDefault l source f => fromRecord decoder _ (do
      let source' ← (scan decoder source).record?
      let filled ← SplitOptionalParser.fill source'.val l f
      some ⟨filled.val,by rw [filled.property,source'.property]⟩)
  | .pair a b =>
    let p : Option {p : Piece n α // p.term = .pair a b} := do
      let a' ← (scan decoder a).payload?
      let b' ← (scan decoder b).payload?
      pure ⟨UniversalPiece.pair a'.val b'.val,by
        simp only [UniversalPiece.pair,a'.property,b'.property]⟩
    ⟨none,p.orElse fun _ => (JoinParser.scan (.pair a b)).payload?⟩
  | .variant k a =>
    let p : Option {p : Piece n α // p.term = .variant k a} := do
      let a' ← (scan decoder a).payload?
      pure ⟨UniversalPiece.variant k a'.val,by simp only [UniversalPiece.variant,a'.property]⟩
    ⟨none,p.orElse fun _ => (JoinParser.scan (.variant k a)).payload?⟩
  | t =>
    let views := JoinParser.scan t
    ⟨views.record?.map (fun s => ⟨SplitAlgebraPiece.tie s.val,s.property⟩),(decoder t).orElse fun _ => views.payload?⟩
termination_by structural t => t

def lower (decoder : CertifiedColumns.Decoder n α) : ProbeContext.LowerDecoder n α := ProbeContext.lower SelfPiece.select fun t =>
  (((scan decoder t).payload?).map fun p => ⟨DirectionalPiece.lowerBound p.val,p.property⟩).orElse
    fun _ => DeepSplit.lower t

def upper (decoder : CertifiedColumns.Decoder n α) : ProbeContext.UpperDecoder n α := ProbeContext.upper (lower decoder) fun t =>
  (((scan decoder t).payload?).map fun p => ⟨UpperContext.ofUniversal p.val,p.property⟩).orElse
    fun _ => DeepSplit.upper t

abbrev Choice := ∀ {n : Nat} {α : Type}, CertifiedColumns.Decoder n α

def entry (previous : C683.Pipeline.Entry) (choose : Choice) : C683.Pipeline.Entry :=
  UpperResume.extendEntry previous (upper choose)

abbrev run (previous : C683.Pipeline.Entry) (choose : Choice) {s : Nat} :=
  @C683.Pipeline.Entry.base (entry previous choose) s
abbrev check (previous : C683.Pipeline.Entry) (choose : Choice) {s : Nat} :=
  @UpperResume.check s previous (upper choose)
abbrev readback (previous : C683.Pipeline.Entry) (choose : Choice) {s : Nat} :=
  @UpperResume.readback s previous (upper choose)

theorem settled (previous : C683.Pipeline.Entry) (choose : Choice) {s : Nat} (i : Yulang.I142.C677.Input s)
    (prior : ∀ f : C681.EnvelopeResume.F s, previous.base i ≠ .deferred f) :
    run previous choose i = previous.base i :=
  UpperResume.passthrough previous (upper choose) i prior

theorem pending_exact (previous : C683.Pipeline.Entry) (choose : Choice) {s : Nat} (i : Yulang.I142.C677.Input s)
    (f : C681.EnvelopeResume.F s) (h : run previous choose i = .deferred f)
    (out : CommonEffectRequestGeneration.Computation) :
    f.Holds (Core.PresenceGeneration.extend Empty.elim out) ↔ Yulang.I142.C677.Declarative i out :=
  (entry previous choose).pending i f h out

end Yulang.I143.C687.CertifiedCellResume

namespace Yulang.I143.C687.TopCellResume
def entry : C683.Pipeline.Entry := CertifiedCellResume.entry MixedResume.entry TopCellDecoder.decode
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @CertifiedCellResume.check MixedResume.entry TopCellDecoder.decode s
abbrev readback {s : Nat} := @CertifiedCellResume.readback MixedResume.entry TopCellDecoder.decode s
end Yulang.I143.C687.TopCellResume
