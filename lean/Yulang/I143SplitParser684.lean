import Yulang.I143SplitPiece684
import Yulang.I143RepairResume683

/-! A separate recognizer for the closed split profile and certified spines
around it. Non-normal or unverified inputs retain the earlier behavior. -/
namespace Yulang.I143.C684.SplitParser

open C682 C683 SplitPiece
open SpinePiece (Piece)
open Yulang.Core.PresenceGeneration (TyTerm)
variable {n : Nat} {α : Type}

def splitMeet (a b : TyTerm (α ⊕ Fin n)) : Option {s : Source n α // s.code = .inter a b} := do
    let a' ← RepairParser.scan a
    let b' ← RepairParser.scan b
    let p ← merge a'.val b'.val
    some ⟨p.val,by rw [p.property,a'.property,b'.property]⟩

mutual
  def parse : (t : TyTerm (α ⊕ Fin n)) → Option {p : Piece n α // p.term = t}
    | .arrow a ri b ro => do
      let a' ← parse a
      let b' ← parse b
      match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
      | some ri', some ro' =>
        some ⟨SpinePiece.fn a'.val b'.val ri' ro',
          by simp only [SpinePiece.fn,a'.property,b'.property,CaptureRestore.row_exact ri ri' hi,CaptureRestore.row_exact ro ro' ho]⟩
      | _,_ => none
    | .pair a b => do
      let a' ← parse a
      let b' ← parse b
      some ⟨SpinePiece.pair a'.val b'.val,by simp only [SpinePiece.pair,a'.property,b'.property]⟩
    | .variant l a => do
      let a' ← parse a
      some ⟨SpinePiece.variant l a'.val,by simp only [SpinePiece.variant,a'.property]⟩
    | .recordDefault l s f => do
      let s' ← scan s
      if absent : l ∉ s'.val.normal.mandatory then
        let f' ← parse f
        some ⟨(missing l s'.val f'.val absent).asPiece,
          by simp only [Source.asPiece,missing,s'.property,f'.property]⟩
      else none
    | .inter a b => do
      let p ← splitMeet a b
      some ⟨p.val.asPiece,by simpa only [Source.asPiece] using p.property⟩
    | t => RepairParser.parse t
  termination_by structural t => t

  def scan : (t : TyTerm (α ⊕ Fin n)) → Option {s : Source n α // s.code = t}
    | .inter a b => splitMeet a b
    | .recordDefault l s f => do
      let s' ← scan s
      if absent : l ∉ s'.val.normal.mandatory then
        let f' ← parse f
        some ⟨missing l s'.val f'.val absent,by simp only [missing,s'.property,f'.property]⟩
      else none
    | _ => none
  termination_by structural t => t


end

end Yulang.I143.C684.SplitParser
