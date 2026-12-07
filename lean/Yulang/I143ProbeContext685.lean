import Yulang.I143FallbackPiece685

namespace Yulang.I143.C685.ProbeContext
open Core.PresenceGeneration (TyTerm)
open Yulang.I143.C682
open Yulang.I143.C684

abbrev SelectDecoder (n : Nat) (α : Type) :=
  (t : TyTerm (α ⊕ Fin n)) → Option {p : DirectionalPiece.SelectPiece n α // p.term = t}

abbrev LowerDecoder (n : Nat) (α : Type) :=
  (t : TyTerm (α ⊕ Fin n)) → Option {p : DirectionalPiece.LowerPiece n α // p.term = t}
abbrev UpperDecoder (n : Nat) (α : Type) :=
  (t : TyTerm (α ⊕ Fin n)) → Option {p : UpperContext.Piece n α // p.term = t}

variable {n : Nat} {α : Type}

/-- Propagate certified lower leaves only through already exact variance
channels. A failed branch retries the earlier leaf path. -/
def lower (sel : SelectDecoder n α) (leaf : LowerDecoder n α) : LowerDecoder n α
  | .pair a b => (do
      let a' ← lower sel leaf a
      let b' ← lower sel leaf b
      some (⟨Coeffective.pairTerm a'.val b'.val,by simp only [Coeffective.pairTerm,a'.property,b'.property]⟩ :
        {p : DirectionalPiece.LowerPiece n α // p.term = TyTerm.pair a b})).orElse
        fun _ => leaf (.pair a b)
  | .variant l a => ((lower sel leaf a).map fun b => (⟨Coeffective.variantTerm l b.val,
        by simp only [Coeffective.variantTerm,b.property]⟩ :
        {p : DirectionalPiece.LowerPiece n α // p.term = TyTerm.variant l a})).orElse
        fun _ => leaf (.variant l a)
  | .arrow a ri b ro => (do
      let a' ← sel a
      let b' ← lower sel leaf b
      match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
      | some ri', some ro' =>
        some (⟨DirectionalPiece.lowerFn a'.val b'.val ri' ro',
          by simp only [DirectionalPiece.lowerFn,a'.property,b'.property,
            CaptureRestore.row_exact _ _ hi,CaptureRestore.row_exact _ _ ho]⟩ :
          {p : DirectionalPiece.LowerPiece n α // p.term = TyTerm.arrow a ri b ro})
      | _,_ => none).orElse fun _ => leaf (.arrow a ri b ro)
  | t => leaf t
termination_by structural t => t

def upper (lowerDecode : LowerDecoder n α) (leaf : UpperDecoder n α) : UpperDecoder n α
  | .pair a b => (do
      let a' ← upper lowerDecode leaf a
      let b' ← upper lowerDecode leaf b
      some (⟨MeetContext.pairTerm a'.val b'.val,by simp only [MeetContext.pairTerm,a'.property,b'.property]⟩ :
        {p : UpperContext.Piece n α // p.term = TyTerm.pair a b})).orElse
        fun _ => leaf (.pair a b)
  | .variant l a => ((upper lowerDecode leaf a).map fun b => (⟨MeetContext.variantTerm l b.val,
        by simp only [MeetContext.variantTerm,b.property]⟩ :
        {p : UpperContext.Piece n α // p.term = TyTerm.variant l a})).orElse
        fun _ => leaf (.variant l a)
  | .arrow a ri b ro => (do
      let a' ← lowerDecode a
      let b' ← upper lowerDecode leaf b
      match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
      | some ri', some ro' =>
        some (⟨DirectionalPiece.upperFn a'.val b'.val ri' ro',
          by simp only [DirectionalPiece.upperFn,a'.property,b'.property,
            CaptureRestore.row_exact _ _ hi,CaptureRestore.row_exact _ _ ho]⟩ :
          {p : UpperContext.Piece n α // p.term = TyTerm.arrow a ri b ro})
      | _,_ => none).orElse fun _ => leaf (.arrow a ri b ro)
  | t => leaf t
termination_by structural t => t

def fallbackLower : LowerDecoder n α := lower Coeffective.select fun t =>
  ((FallbackPiece.asWeak t).map fun p => ⟨DirectionalPiece.lowerBound p.val,p.property⟩).orElse
    fun _ => Coeffective.lower t

def fallbackUpper : UpperDecoder n α := upper fallbackLower fun t =>
  ((FallbackPiece.asWeak t).map fun p => ⟨UpperContext.ofUniversal p.val,p.property⟩).orElse
    fun _ => Coeffective.upper t

end Yulang.I143.C685.ProbeContext
