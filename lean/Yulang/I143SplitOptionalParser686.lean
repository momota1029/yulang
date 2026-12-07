import Yulang.I143SplitOptional686

namespace Yulang.I143.C686.SplitOptionalParser
open C684 C685
open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (Computation localEnv)
open SplitOpenPiece (Source)
open UniversalPiece (Piece)

variable {n : Nat} {α : Type}

def addDefault (s : Source n α) (k : Nat) (f : TyTerm (α ⊕ Fin n)) (p : Piece n α)
    (notM : k ∉ s.normal.m)
    (status : ∀ (e : α → Computation) (ls : Fin n → Common.Ty),
      (k ∉ s.normal.c ∧ (p.den e).value ls = .top) ∨
      (k ∈ s.normal.c ∧ (p.den e).value ls = ((s.normal.optional k).den e).value ls ∧
        Common.Subtype (f.eval Common.model (localEnv e ls)) (((s.normal.optional k).den e).value ls))) :
    Source n α where
  code := .recordDefault k s.code f
  normal := SplitOpenParser.push s.normal k p
  view e ls := by
    let v := f.eval Common.model (localEnv e ls)
    have first := Common.common_default_congr k (s.view e ls) ⟨Common.subtype_refl v,Common.subtype_refl v⟩
    have second := SplitOptional.concrete_exact
      (fun j => ((s.normal.required j).den e).value ls) (fun j => ((s.normal.optional j).den e).value ls)
      s.normal.m s.normal.c k v ((p.den e).value ls) s.normal.nested
      (fun j h => s.normal.ordered j h e ls) notM (status e ls)
    exact Common.equivalent_trans first (Common.equivalent_trans second (SplitOpenParser.pushed s.normal k p e ls))

def fill (s : Source n α) (k : Nat) (f : TyTerm (α ⊕ Fin n)) :
    Option {z : Source n α // z.code = .recordDefault k s.code f} :=
  if required : k ∈ s.normal.m then
    some ⟨SplitOpenParser.promote s k f required,rfl⟩
  else if hit : k ∈ s.normal.c then do
    let t ← FallbackSubtyping.certify f (s.normal.optional k).term
    let z := addDefault s k f (s.normal.optional k) required (fun e ls => Or.inr
      ⟨hit,rfl,by rw [← (s.normal.optional k).interp]; exact t.sound e ls⟩)
    some ⟨z,rfl⟩
  else
    some ⟨addDefault s k f SplitOpenPiece.top required (fun _ _ => Or.inl ⟨hit,rfl⟩),rfl⟩

def scan : (t : TyTerm (α ⊕ Fin n)) → Option {s : Source n α // s.code = t}
  | .inter a b => do
    let L ← (JoinParser.scan a).record?
    let R ← (JoinParser.scan b).record?
    let z ← SplitOpenPiece.merge L.val R.val
    some ⟨z.val,by rw [z.property,L.property,R.property]⟩
  | .record k p s => do
    let s' ← scan s
    let p' ← (JoinParser.scan p).payload?
    some ⟨SplitOpenParser.install s'.val k p'.val,by
      change TyTerm.record k p'.val.term s'.val.code = _
      rw [p'.property,s'.property]⟩
  | .recordDefault k s f => do
    let s' ← scan s
    let added ← fill s'.val k f
    some ⟨added.val,by rw [added.property,s'.property]⟩
  | _ => none
termination_by structural t => t

def asWeak (t : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = t} :=
  (scan t).map fun s => ⟨s.val.asPiece,s.property⟩

def lower : ProbeContext.LowerDecoder n α := ProbeContext.lower SelfPiece.select fun t =>
  ((asWeak t).map fun p => ⟨DirectionalPiece.lowerBound p.val,p.property⟩).orElse
    fun _ => SplitOpenParser.lower t

def upper : ProbeContext.UpperDecoder n α := ProbeContext.upper lower fun t =>
  ((asWeak t).map fun p => ⟨UpperContext.ofUniversal p.val,p.property⟩).orElse
    fun _ => SplitOpenParser.upper t

def entry : C683.Pipeline.Entry := UpperResume.extendEntry SplitOpenParser.entry upper

abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @UpperResume.check s SplitOpenParser.entry upper
abbrev readback {s : Nat} := @UpperResume.readback s SplitOpenParser.entry upper

theorem settled {s : Nat} (i : Yulang.I142.C677.Input s)
    (prior : ∀ f : C681.EnvelopeResume.F s, SplitOpenParser.run i ≠ .deferred f) :
    run i = SplitOpenParser.run i :=
  UpperResume.passthrough SplitOpenParser.entry upper i prior

theorem pending_exact {s : Nat} (i : Yulang.I142.C677.Input s)
    (f : C681.EnvelopeResume.F s) (h : run i = .deferred f)
    (out : CommonEffectRequestGeneration.Computation) :
    f.Holds (Core.PresenceGeneration.extend Empty.elim out) ↔ Yulang.I142.C677.Declarative i out :=
  entry.pending i f h out

end Yulang.I143.C686.SplitOptionalParser
