import Yulang.I143UniversalPiece684

namespace Yulang.I143.C684.UniversalUnionMesh
open C683
open UniversalPiece (Piece)
open RawFlat (lookup labels)
variable {n : Nat} {α : Type}

private def top : Piece n α := UniversalPiece.fromTag LayeredOpen.topPiece

private def termAt (left right : List (Nat × Piece n α)) (l : Nat) :=
  OpenMeet.blend (.union · ·) (labels left) (labels right)
    (fun k => (lookup top left k).term) (fun k => (lookup top right k).term) l

private def choose (left right : List (Nat × Piece n α)) (l : Nat) :
    Option {p : Piece n α // p.term = termAt left right l} :=
  if hl : l ∈ labels left then
    if hr : l ∈ labels right then do
      let p ← UniversalPiece.endpoint (.union (lookup top left l).term (lookup top right l).term)
      some ⟨p.val,by simpa [termAt,OpenMeet.blend,hl,hr] using p.property⟩
    else some ⟨lookup top left l,by simp [termAt,OpenMeet.blend,hl,hr]⟩
  else some ⟨lookup top right l,by simp [termAt,OpenMeet.blend,hl]⟩

structure Mesh (left right : List (Nat × Piece n α)) (asked : List Nat) where
  rows : List (Nat × Piece n α)
  keys : labels rows = asked
  provides : ∀ l ∈ asked, (lookup top rows l).term = termAt left right l

def mesh (left right : List (Nat × Piece n α)) : (asked : List Nat) → Option (Mesh left right asked)
  | [] => some ⟨[],rfl,by simp⟩
  | k::ls => do
    let head ← choose left right k
    let tail ← mesh left right ls
    some ⟨(k,head.val)::tail.rows,congrArg (List.cons k) tail.keys,by
      intro l m
      rcases List.mem_cons.mp m with rfl | ml
      · simpa [lookup] using head.property
      · by_cases h : l = k
        · subst l
          simpa [lookup] using head.property
        · simpa only [lookup,ite_eq_right h] using tail.provides l ml⟩

end Yulang.I143.C684.UniversalUnionMesh
