import Yulang.I143MixedPiece684

namespace Yulang.I143.C684.MixedParser
open C682 C683 DualPiece
open UniversalPiece (Piece)
open Yulang.Core.PresenceGeneration (TyTerm)
variable {n : Nat} {α : Type}

def liftFlat (t : TyTerm (α ⊕ Fin n)) : Option {p : Source n α // p.code = t} := do
  let a ← RepairParser.scan t
  if h : a.val.normal.closed = true then
    some ⟨fromFlat a.val h,a.property⟩
  else none

def mix (a b : TyTerm (α ⊕ Fin n)) :
    Option {s : Source n α // s.code = .inter a b} := do
  let a' ← RepairParser.scan a
  let b' ← RepairParser.scan b
  let z ← MixedPiece.either a'.val b'.val
  some ⟨fromSplit z.val,by simp only [fromSplit,z.property,a'.property,b'.property]⟩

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
    | .recordDefault l a f => do
      let a' ← scan a
      if hm : l ∈ a'.val.normal.keys false then
        some ⟨(LazyDefault.retain a'.val l f hm).asPiece,
          by simp only [Source.asPiece,LazyDefault.retain,a'.property]⟩
      else
        let f' ← parse f
        let z ← update l a'.val f'.val
        some ⟨z.val.asPiece,by simp only [Source.asPiece,z.property,a'.property,f'.property]⟩
    | .union a b => do
      let a' ← scan a
      let b' ← scan b
      let z ← merge true a'.val b'.val
      some ⟨z.val.asPiece,by simp only [Source.asPiece,z.property,DualMesh.termOp,a'.property,b'.property,ite_true]⟩
    | .inter a b => do
      let z ← (mix a b).orElse fun _ => do
        let a' ← scan a
        let b' ← scan b
        let z ← merge false a'.val b'.val
        some ⟨z.val,by simp only [z.property,DualMesh.termOp,a'.property,b'.property,Bool.false_eq_true,ite_false]⟩
      some ⟨z.val.asPiece,by simp only [Source.asPiece,z.property]⟩
    | t => UniversalParser.parse t
  termination_by structural t => t

  def scan : (t : TyTerm (α ⊕ Fin n)) → Option {s : Source n α // s.code = t}
    | .union a b => do
      let a' ← scan a
      let b' ← scan b
      let z ← merge true a'.val b'.val
      some ⟨z.val,by simp only [z.property,DualMesh.termOp,a'.property,b'.property,ite_true]⟩
    | .inter a b => (mix a b).orElse fun _ => do
      let a' ← scan a
      let b' ← scan b
      let z ← merge false a'.val b'.val
      some ⟨z.val,by simp only [z.property,DualMesh.termOp,a'.property,b'.property,Bool.false_eq_true,ite_false]⟩
    | .recordDefault l a f => do
      let a' ← scan a
      if hm : l ∈ a'.val.normal.keys false then
        some ⟨LazyDefault.retain a'.val l f hm,by simp only [LazyDefault.retain,a'.property]⟩
      else
        let f' ← parse f
        let z ← update l a'.val f'.val
        some ⟨z.val,by rw [z.property,a'.property,f'.property]⟩
    | .record l p a => do
      let a' ← scan a
      let p' ← parse p
      some ⟨pushExplicit l p'.val a'.val,by simp only [pushExplicit,p'.property,a'.property]⟩
    | t => liftFlat t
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

end Yulang.I143.C684.MixedParser
