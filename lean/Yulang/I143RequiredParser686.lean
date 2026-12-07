import Yulang.I143RequiredDefault686

namespace Yulang.I143.C686.RequiredParser
open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (localEnv)
open C684
open C685

variable {n : Nat} {α : Type}

def keep (l : Nat) (s : OpenPiece.Source n α) (f : TyTerm (α ⊕ Fin n))
    (required : l ∈ s.normal.mandatory) : OpenPiece.Source n α where
  code := .recordDefault l s.code f
  normal := s.normal
  view e ls := by
    let v := f.eval Common.model (localEnv e ls)
    exact Common.equivalent_trans
      (Common.common_default_congr l (s.view e ls) ⟨Common.subtype_refl v,Common.subtype_refl v⟩)
      (RequiredDefault.redundant s.normal.mandatory s.normal.constrained l
        (fun j => ((s.normal.cells j).den e).value ls) v s.normal.sub required)

def fill (l : Nat) (s : OpenPiece.Source n α) (f : TyTerm (α ⊕ Fin n)) :
    Option {p : OpenPiece.Source n α // p.code = .recordDefault l s.code f} :=
  if required : l ∈ s.normal.mandatory then some ⟨keep l s f required,rfl⟩
  else StructuredFallback.fill l s f

def add (l : Nat) (s : OpenPiece.Source n α) (p : UniversalPiece.Piece n α) :
    OpenPiece.Source n α where
  code := .record l p.term s.code
  normal := s.normal.push l p
  view e ls := by
    rw [TyTerm.eval,p.interp]
    exact Common.equivalent_trans
      ⟨Common.common_record_mono l (Common.subtype_refl ((p.den e).value ls)) (s.view e ls).1,
        Common.common_record_mono l (Common.subtype_refl ((p.den e).value ls)) (s.view e ls).2⟩
      (s.normal.pushed_value l p e ls)

def scan : (t : TyTerm (α ⊕ Fin n)) → Option {s : OpenPiece.Source n α // s.code = t}
  | .union a b => OpenParser.mixedJoin a b
  | .record l p s => do
    let s' ← scan s
    let p' ← OpenParser.parse p
    some ⟨add l s'.val p'.val,by change TyTerm.record l p'.val.term s'.val.code = _; rw [s'.property,p'.property]⟩
  | .recordDefault l s f => do
    let s' ← scan s
    let t ← fill l s'.val f
    some ⟨t.val,by rw [t.property,s'.property]⟩
  | _ => none
termination_by structural t => t

def asWeak (t : TyTerm (α ⊕ Fin n)) : Option {p : UniversalPiece.Piece n α // p.term = t} :=
  (scan t).map fun x => ⟨x.val.asPiece,x.property⟩

def lower : ProbeContext.LowerDecoder n α := ProbeContext.lower SelfPiece.select fun t =>
  ((asWeak t).map fun p => ⟨DirectionalPiece.lowerBound p.val,p.property⟩).orElse
    fun _ => StructuredFallback.lower t

def upper : ProbeContext.UpperDecoder n α := ProbeContext.upper lower fun t =>
  ((asWeak t).map fun p => ⟨UpperContext.ofUniversal p.val,p.property⟩).orElse
    fun _ => StructuredFallback.upper t

def entry : C683.Pipeline.Entry := UpperResume.extendEntry StructuredResume.entry upper

abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @UpperResume.check s StructuredResume.entry upper
abbrev readback {s : Nat} := @UpperResume.readback s StructuredResume.entry upper


theorem settled {s : Nat} (i : Yulang.I142.C677.Input s)
    (prior : ∀ f : C681.EnvelopeResume.F s, StructuredResume.run i ≠ .deferred f) :
    run i = StructuredResume.run i :=
  UpperResume.passthrough StructuredResume.entry upper i prior

theorem deferred {s : Nat} (i : Yulang.I142.C677.Input s)
    (f : C681.EnvelopeResume.F s) (h : run i = .deferred f)
    (out : CommonEffectRequestGeneration.Computation) :
    f.Holds (Core.PresenceGeneration.extend Empty.elim out) ↔ Yulang.I142.C677.Declarative i out :=
  entry.pending i f h out

end Yulang.I143.C686.RequiredParser
