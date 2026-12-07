import Yulang.I143DefaultUnionRepair683
import Yulang.I143OpenMeetMerge683
import Yulang.I143LatticeParser683
import Yulang.I143OverlapMerge683
import Yulang.I143LayoutParser683
import Yulang.I143AlignedParser683

/-! Compatible unions and intersections can enter the width decoder here.
Nonnormal source alternatives remain untouched. -/
namespace Yulang.I143.C683.RepairParser

open Yulang.I143.C682
open WidthPiece
open SpinePiece (Piece)
open Core.PresenceGeneration (TyTerm)
variable {n : Nat} {α : Type}

private theorem not_true {b : Bool} : b ≠ true → b = false := by cases b <;> simp
private def older (t : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = t} := CompatibleParser.parse t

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
    | .recordDefault l (.union a b) f => do
      let a' ← scan a
      let b' ← scan b
      let f' ← parse f
      let z ← DefaultUnionRepair.applyUnion l a'.val b'.val f'.val
      some ⟨z.val.asPiece,by simp only [Source.asPiece,z.property,a'.property,b'.property,f'.property]⟩
    | .recordDefault l a f => do
      let a' ← scan a
      if has : l ∈ a'.val.normal.labels then
        some ⟨(present l a'.val f has).asPiece,by simp only [Source.asPiece,present,a'.property]⟩
      else if mode : a'.val.normal.closed = true then do
        let f' ← parse f
        some ⟨(missingClosed l a'.val f'.val has mode).asPiece,
          by simp only [Source.asPiece,missingClosed,a'.property,f'.property]⟩
      else some ⟨(missingOpen l a'.val f has (not_true mode)).asPiece,
        by simp only [Source.asPiece,missingOpen,a'.property]⟩
    | .record l a rest => do
      let a' ← parse a
      let rest' ← scan rest
      some ⟨(link l a'.val rest'.val).asPiece,by simp only [Source.asPiece,link,a'.property,rest'.property]⟩
    | .required l p => do
      let p' ← parse p
      some ⟨(last l p'.val).asPiece,by simp only [Source.asPiece,last,p'.property]⟩
    | .union l r => do
      let l' ← scan l
      let r' ← scan r
      let p ← OverlapMerge.merge l'.val r'.val
      some ⟨p.val.asPiece,by simp only [Source.asPiece,p.property,l'.property,r'.property]⟩
    | .inter l r => do
      let l' ← scan l
      let r' ← scan r
      let p ← OpenMeetMerge.merge l'.val r'.val
      some ⟨p.val.asPiece,by simp only [Source.asPiece,p.property,l'.property,r'.property]⟩
    | t => older t
  termination_by structural t => t

  def scan : (t : TyTerm (α ⊕ Fin n)) → Option {p : Source n α // p.code = t}
    | .emptyRecord => some ⟨nil false,rfl⟩
    | .exactEmpty => some ⟨nil true,rfl⟩
    | .required l p => do
      let p' ← parse p
      some ⟨last l p'.val,by simp only [last,p'.property]⟩
    | .record l a tail => do
      let a' ← parse a
      let t' ← scan tail
      some ⟨link l a'.val t'.val,by simp only [link,a'.property,t'.property]⟩
    | .recordDefault l (.union a b) f => do
      let a' ← scan a
      let b' ← scan b
      let f' ← parse f
      let z ← DefaultUnionRepair.applyUnion l a'.val b'.val f'.val
      some ⟨z.val,by simp only [z.property,a'.property,b'.property,f'.property]⟩
    | .recordDefault l a f => do
      let a' ← scan a
      if has : l ∈ a'.val.normal.labels then
        some ⟨present l a'.val f has,by simp only [present,a'.property]⟩
      else if mode : a'.val.normal.closed = true then do
        let f' ← parse f
        some ⟨missingClosed l a'.val f'.val has mode,by simp only [missingClosed,a'.property,f'.property]⟩
      else some ⟨missingOpen l a'.val f has (not_true mode),
        by simp only [missingOpen,a'.property]⟩
    | .union l r => do
      let l' ← scan l
      let r' ← scan r
      let p ← OverlapMerge.merge l'.val r'.val
      some ⟨p.val,by rw [p.property,l'.property,r'.property]⟩
    | .inter l r => do
      let l' ← scan l
      let r' ← scan r
      let p ← OpenMeetMerge.merge l'.val r'.val
      some ⟨p.val,by rw [p.property,l'.property,r'.property]⟩
    | _ => none
  termination_by structural t => t
end

end Yulang.I143.C683.RepairParser
