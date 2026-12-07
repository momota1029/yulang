import Yulang.I143UniversalContext684

namespace Yulang.I143.C684.UniversalPiece
open Yulang.I143.C683
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm RowTerm)
open UniversalEnvelope (Bound)
variable {n : Nat} {α : Type}

structure Piece (n : Nat) (α : Type) where
  term : TyTerm (α ⊕ Fin n)
  pol : Bool → TyTerm α
  den : (α → Computation) → Bound (Fin n)
  interp : ∀ e ls, term.eval Common.model (localEnv e ls) = (den e).value ls
  low : ∀ e, (pol false).eval Common.model e = (den e).lower
  hi : ∀ e, (pol true).eval Common.model e = (den e).upper

def fromTag (p : SpinePiece.Piece n α) : Piece n α where
  term := p.term
  pol := p.pol
  den e := UniversalEnvelope.fromTag (p.den e)
  interp := p.interp
  low := p.low
  hi := p.hi

def fromExpression {axis : Fin n → Bool} (p : EndpointBounds.Expr axis α true) : Piece n α where
  term := p.code
  pol := p.cut
  den e := UniversalEnvelope.attained (p.value e) (EndpointBounds.endpoint axis false)
    (EndpointBounds.endpoint axis true) (fun v => ⟨p.monotone e (EndpointBounds.minimal axis v),
        p.monotone e (EndpointBounds.maximal axis v)⟩)
  interp _ _ := rfl
  low e := p.interp e false
  hi e := p.interp e true

def endpoint (t : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = t} :=
  (EndpointDecoder.parse (EndpointDecoder.orientation t) true t).map
      fun p => ⟨fromExpression p.val,p.property⟩

def Piece.exact (p : Piece n α) : EndpointDecoder.Piece n α where
  term := p.term
  pol := p.pol
  learned := true
  lower e q := by
    simp only [p.low,p.interp]
    exact ((p.den e).lower_exact q).symm
  upper e q := by
    simp only [p.hi,p.interp]
    exact ((p.den e).upper_exact q).symm

def fn (a : SpinePiece.Piece n α) (b : Piece n α) (ri ro : RowTerm α) : Piece n α where
  term := .arrow a.term (ri.rename Sum.inl) b.term (ro.rename Sum.inl)
  pol k := .arrow (a.pol (!k)) ri (b.pol k) ro
  den e := UniversalEnvelope.fn (a.den e) (b.den e) (ri.eval Common.model e) (ro.eval Common.model e)
  interp e ls := by
    simp only [TyTerm.eval,a.interp,b.interp,RowTerm.eval_rename,
      CommonEffectRequestGeneration.localEnv_comp_inl,UniversalEnvelope.fn]
    rfl
  low e := by simp only [Bool.not_false,TyTerm.eval,UniversalEnvelope.fn,a.hi,b.low]; rfl
  hi e := by simp only [Bool.not_true,TyTerm.eval,UniversalEnvelope.fn,a.low,b.hi]; rfl

def pair (a b : Piece n α) : Piece n α where
  term := .pair a.term b.term
  pol k := .pair (a.pol k) (b.pol k)
  den e := UniversalEnvelope.pair (a.den e) (b.den e)
  interp e ls := by simp only [TyTerm.eval,a.interp,b.interp,UniversalEnvelope.pair]; rfl
  low e := by simp only [TyTerm.eval,UniversalEnvelope.pair,a.low,b.low]; rfl
  hi e := by simp only [TyTerm.eval,UniversalEnvelope.pair,a.hi,b.hi]; rfl

def variant (l : Nat) (a : Piece n α) : Piece n α where
  term := .variant l a.term
  pol k := .variant l (a.pol k)
  den e := UniversalEnvelope.variant l (a.den e)
  interp e ls := by simp only [TyTerm.eval,a.interp,UniversalEnvelope.variant]; rfl
  low e := by simp only [TyTerm.eval,UniversalEnvelope.variant,a.low]; rfl
  hi e := by simp only [TyTerm.eval,UniversalEnvelope.variant,a.hi]; rfl

end Yulang.I143.C684.UniversalPiece
