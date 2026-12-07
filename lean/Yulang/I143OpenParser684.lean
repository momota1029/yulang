import Yulang.I143OpenPiece684

/-! A separate recognizer for the open-profile mixed union and certified spines
around it. Non-normal or unverified inputs retain the earlier behavior. -/
namespace Yulang.I143.C684.OpenParser

open C682 C683 OpenPiece
open UniversalPiece (Piece)
open Yulang.Core.PresenceGeneration (TyTerm)
variable {n : Nat} {α : Type}

def mixedJoin (a b : TyTerm (α ⊕ Fin n)) : Option {s : Source n α // s.code = .union a b} := do
    let a' ← RepairParser.scan a
    let b' ← RepairParser.scan b
    let p ← either a'.val b'.val
    some ⟨p.val,by rw [p.property,a'.property,b'.property]⟩

mutual
  def parse : (t : TyTerm (α ⊕ Fin n)) → Option {p : Piece n α // p.term = t}
    | .arrow a ri b ro => do
      let a' ← OptionalParser.parse a
      let b' ← parse b
      match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
      | some ri', some ro' =>
        some ⟨UniversalPiece.fn a'.val b'.val ri' ro',
          by simp only [UniversalPiece.fn,a'.property,b'.property,CaptureRestore.row_exact ri ri' hi,CaptureRestore.row_exact ro ro' ho]⟩
      | _,_ => none
    | .pair a b => do
      let a' ← parse a
      let b' ← parse b
      some ⟨UniversalPiece.pair a'.val b'.val,by simp only [UniversalPiece.pair,a'.property,b'.property]⟩
    | .variant l a => do
      let a' ← parse a
      some ⟨UniversalPiece.variant l a'.val,by simp only [UniversalPiece.variant,a'.property]⟩
    | .recordDefault l s f => do
      let s' ← scan s
      if absent : l ∉ s'.val.normal.constrained then
        some ⟨(missing l s'.val f absent).asPiece,
          by simp only [Source.asPiece,missing,s'.property]⟩
      else none
    | .union a b => do
      let p ← mixedJoin a b
      some ⟨p.val.asPiece,by simpa only [Source.asPiece] using p.property⟩
    | t => MixedParser.parse t
  termination_by structural t => t

  def scan : (t : TyTerm (α ⊕ Fin n)) → Option {s : Source n α // s.code = t}
    | .union a b => mixedJoin a b
    | .recordDefault l s f => do
      let s' ← scan s
      if absent : l ∉ s'.val.normal.constrained then
        some ⟨missing l s'.val f absent,by simp only [missing,s'.property]⟩
      else none
    | _ => none
  termination_by structural t => t


end

def parseUpper : (t : TyTerm (α ⊕ Fin n)) → Option {p : UpperContext.Piece n α // p.term = t}
  | .arrow a ri b ro => do
    let a' ← parse a
    let b' ← parseUpper b
    match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
    | some ri', some ro' =>
      some ⟨UpperContext.fromFn a'.val b'.val ri' ro',
        by simp only [UpperContext.fromFn,a'.property,b'.property,CaptureRestore.row_exact ri ri' hi,CaptureRestore.row_exact ro ro' ho]⟩
    | _,_ => none
  | t => (parse t).map fun p => ⟨UpperContext.ofUniversal p.val,p.property⟩
termination_by structural t => t

end Yulang.I143.C684.OpenParser
