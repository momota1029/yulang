import Yulang.I143UniversalProfile684
import Yulang.I143OptionalResume684

/-! A separate recognizer for the universal record profile with separate field witnesses and certified spines
around it. Non-normal or unverified inputs retain the earlier behavior. -/
namespace Yulang.I143.C684.UniversalParser

open C682 C683 UniversalProfile
open UniversalPiece (Piece)
open Yulang.Core.PresenceGeneration (TyTerm)
variable {n : Nat} {α : Type}

def joinClosed (a b : TyTerm (α ⊕ Fin n)) : Option {s : Source n α // s.code = .union a b} := do
    let a' ← RepairParser.scan a
    let b' ← RepairParser.scan b
    let p ← merge a'.val b'.val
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
      let f' ← parse f
      let out ← update l s'.val f'.val
      some ⟨out.val.asPiece,by simp only [Source.asPiece,out.property,s'.property,f'.property]⟩
    | .union a b => do
      let p ← joinClosed a b
      some ⟨p.val.asPiece,by simpa only [Source.asPiece] using p.property⟩
    | t => (OptionalParser.parse t).map (fun p => ⟨UniversalPiece.fromTag p.val,p.property⟩)
      |>.orElse (fun _ => UniversalPiece.endpoint t)
  termination_by structural t => t

  def scan : (t : TyTerm (α ⊕ Fin n)) → Option {s : Source n α // s.code = t}
    | .union a b => joinClosed a b
    | .recordDefault l s f => do
      let s' ← scan s
      let f' ← parse f
      let out ← update l s'.val f'.val
      some ⟨out.val,by rw [out.property,s'.property,f'.property]⟩
    | _ => none
  termination_by structural t => t


end

end Yulang.I143.C684.UniversalParser
