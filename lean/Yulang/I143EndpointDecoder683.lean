import Yulang.I143EndpointBounds683

namespace Yulang.I143.C683.EndpointDecoder

open C682 EndpointBounds
open Common (Ty Subtype)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm RowTerm)
variable {n : Nat} {α : Type}

def parse (axis : Fin n → Bool) (p : Bool) :
    (t : TyTerm (α ⊕ Fin n)) → Option {s : Expr axis α p // s.code = t}
  | .var (.inr i) => if h : axis i = p then some ⟨.slot i h,rfl⟩ else none
  | .pair a b => do
    let a' ← parse axis p a
    let b' ← parse axis p b
    some ⟨.pair a'.val b'.val,by simp only [Expr.code,a'.property,b'.property]⟩
  | .variant l a => do
    let a' ← parse axis p a
    some ⟨.variant l a'.val,by simp only [Expr.code,a'.property]⟩
  | .arrow a ri b ro => do
    let a' ← parse axis (!p) a
    let b' ← parse axis p b
    match h₁ : CaptureRestore.row ri, h₂ : CaptureRestore.row ro with
    | some ri', some ro' =>
      some ⟨.fn a'.val ri' b'.val ro',by
        simp only [Expr.code,a'.property,b'.property,CaptureRestore.row_exact ri ri' h₁,CaptureRestore.row_exact ro ro' h₂]⟩
    | _,_ => none
  | .record l a b => do
    let a' ← parse axis p a
    let b' ← parse axis p b
    some ⟨.record l a'.val b'.val,by simp only [Expr.code,a'.property,b'.property]⟩
  | .recordDefault l a b => do
    let a' ← parse axis p a
    let b' ← parse axis p b
    some ⟨.defaulted l a'.val b'.val,by simp only [Expr.code,a'.property,b'.property]⟩
  | .union a b => do
    let a' ← parse axis p a
    let b' ← parse axis p b
    some ⟨.un a'.val b'.val,by simp only [Expr.code,a'.property,b'.property]⟩
  | .inter a b => do
    let a' ← parse axis p a
    let b' ← parse axis p b
    some ⟨.meet a'.val b'.val,by simp only [Expr.code,a'.property,b'.property]⟩
  | t => match h : CaptureRestore.ty t with
    | some a => some ⟨.fixed a,CaptureRestore.ty_exact t a h⟩
    | none => none
termination_by structural t => t

def occurrences (p : Bool) : TyTerm (α ⊕ Fin n) → List (Fin n × Bool)
  | .var (.inr i) => [(i,p)]
  | .pair a b | .union a b | .inter a b | .record _ a b | .recordDefault _ a b =>
    occurrences p a ++ occurrences p b
  | .variant _ a => occurrences p a
  | .arrow a _ b _ => occurrences (!p) a ++ occurrences p b
  | _ => []

def orientation (t : TyTerm (α ⊕ Fin n)) : Fin n → Bool :=
  fun i => ((occurrences true t).find? (fun p => p.1 == i)).map Prod.snd |>.getD false

/-- This is the exact logical interface needed by the clause rewrite.
It deliberately has no fresh-tag hypothesis. -/
structure Piece (n : Nat) (α : Type) where
  term : TyTerm (α ⊕ Fin n)
  pol : Bool → TyTerm α
  learned : Bool
  lower : ∀ (e : α → Computation) (q : Ty),
    Subtype q ((pol false).eval Common.model e) ↔
      ∀ v : Val n, Subtype q (term.eval Common.model (localEnv e v))
  upper : ∀ (e : α → Computation) (q : Ty),
    Subtype ((pol true).eval Common.model e) q ↔
      ∀ v : Val n, Subtype (term.eval Common.model (localEnv e v)) q

def Piece.ofExpr {axis : Fin n → Bool} (s : Expr axis α true) : Piece n α where
  term := s.code
  pol := s.cut
  learned := true
  lower e q := (s.lower_exact e q).symm
  upper e q := (s.upper_exact e q).symm

def Piece.ofTag (s : SpinePiece.Piece n α) : Piece n α where
  term := s.term
  pol := s.pol
  learned := s.learned
  lower e q := by
    simp only [s.low,s.interp]
    exact ((s.den e).isGreatestLower q).symm
  upper e q := by
    simp only [s.hi,s.interp]
    exact ((s.den e).isLeastUpper q).symm

def decode (t : TyTerm (α ⊕ Fin n)) : Option {s : Piece n α // s.term = t} :=
  (parse (orientation t) true t).map fun s => ⟨Piece.ofExpr s.val,s.property⟩

end Yulang.I143.C683.EndpointDecoder
