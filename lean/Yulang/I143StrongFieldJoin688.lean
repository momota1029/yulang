import Yulang.I143HeadedDecoder688

/-! Assemble the open/closed join from a certified field parser, not a
second call to the older payload parser. Membership, authored spelling,
and exact value comparison are retained from the width sources. -/
namespace Yulang.I143.C688.StrongFieldJoin
open Yulang.I143.C687
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm)
open C682.ModularEnvelope (Envelope)
open HeadedDecoder (View)
open C683.WidthPiece (Source nil last link)

variable {n : Nat} {α : Type}
abbrev Term := TyTerm (α ⊕ Fin n)

def den (t : Term (n := n) (α := α)) (lo : View false t) (hi : View true t)
    (e : α → Computation) : Envelope (Fin n) where
  value ls := t.eval Common.model (localEnv e ls)
  lower := (lo.piece.den e).bound
  upper := (hi.piece.den e).bound
  brackets ls := (HeadedDecoder.bound t lo hi e).brackets ls
  transfer d r Q tag safe := by
    let selected : Fin n → Ty := fun _ => C679.NoFiniteProbes.tagged tag
    have low := lo.piece.read e selected
    have high := hi.piece.read e selected
    rw [lo.source] at low
    rw [hi.source] at high
    constructor
    · intro h
      apply (lo.piece.den e).transfer d r Q tag safe
      change CommonFinite.ProducerLeAt Common.rowLe r Q (Common.observeTy d ((lo.piece.den e).value selected))
      rw [← low]
      exact h
    · intro h
      apply (hi.piece.den e).transfer d r Q tag safe
      change CommonFinite.ProducerLeAt Common.rowLe r (Common.observeTy d ((hi.piece.den e).value selected)) Q
      rw [← high]
      exact h

def piece (t : Term (n := n) (α := α)) (lo : View false t) (hi : View true t) :
    C683.SpinePiece.Piece n α where
  term := t
  pol b := if b then hi.piece.cut else lo.piece.cut
  den e := den t lo hi e
  learned := true
  interp _ _ := rfl
  low e := by simp only [Bool.false_eq_true,ite_false]; exact lo.piece.cut_eq e
  hi e := by simp only [ite_true]; exact hi.piece.cut_eq e

def parse (t : Term (n := n) (α := α)) : Option {p : C683.SpinePiece.Piece n α // p.term = t} := do
  let lo ← HeadedDecoder.parse false t
  let hi ← HeadedDecoder.parse true t
  pure ⟨piece t lo hi,rfl⟩

def width : (t : Term (n := n) (α := α)) → Option {s : Source n α // s.code = t}
  | .emptyRecord => some ⟨nil false,rfl⟩
  | .exactEmpty => some ⟨nil true,rfl⟩
  | .required l t => do
    let p ← parse t
    pure ⟨last l p.val,by simp only [last,p.property]⟩
  | .record k t tail => do
    let p ← parse t
    let s ← width tail
    pure ⟨link k p.val s.val,by simp only [link,p.property,s.property]⟩
  | t => C683.RepairParser.scan t
termination_by structural t => t

def mixedJoin (a b : Term (n := n) (α := α)) :
    Option {s : C686.SplitOpenPiece.Source n α // s.code = .union a b} := do
  let L ← width a
  let R ← width b
  let result ← C684.OpenPiece.either L.val R.val
  pure ⟨C686.SplitAlgebraPiece.tie result.val,by
    change result.val.code = _
    rw [result.property,L.property,R.property]⟩

end Yulang.I143.C688.StrongFieldJoin
