import Yulang.I143FallbackSubtyping685

namespace Yulang.I143.C685.StructuredFallback
open Core.PresenceGeneration (TyTerm)
open Yulang.I143.C684

variable {n : Nat} {α : Type}
def fill (l : Nat) (s : OpenPiece.Source n α) (f : TyTerm (α ⊕ Fin n)) :
    Option {p : OpenPiece.Source n α // p.code = .recordDefault l s.code f} :=
  if absent : l ∉ s.normal.constrained then
    some ⟨OpenPiece.missing l s f absent,rfl⟩
  else if notM : l ∉ s.normal.mandatory then do
    let p ← FallbackSubtyping.certify f (s.normal.cells l).term
    let q := FallbackPiece.used l s f notM (Classical.not_not.mp absent) (by
      intro e ls
      rw [← (s.normal.cells l).interp e ls]
      exact p.sound e ls)
    some ⟨q,rfl⟩
  else none

def scan : (t : TyTerm (α ⊕ Fin n)) → Option {s : OpenPiece.Source n α // s.code = t}
  | .union a b => OpenParser.mixedJoin a b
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
    fun _ => SelfPiece.lower t

def upper : ProbeContext.UpperDecoder n α := ProbeContext.upper lower fun t =>
  ((asWeak t).map fun p => ⟨UpperContext.ofUniversal p.val,p.property⟩).orElse
    fun _ => SelfPiece.upper t

end Yulang.I143.C685.StructuredFallback
