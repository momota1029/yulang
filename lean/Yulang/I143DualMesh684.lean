import Yulang.I143LiftProfiles684
import Yulang.I143UniversalPiece684

namespace Yulang.I143.C684.DualMesh
open Yulang.I143.C683 UniversalPiece
open Yulang.Core.PresenceGeneration (TyTerm)
open RawFlat (lookup)
open C683.OpenMeet (blend)
variable {n : Nat} {α : Type}

def fallback : Piece n α := fromTag LayeredOpen.topPiece

def termOp {β : Type} (join : Bool) (a b : TyTerm β) : TyTerm β :=
  if join then .union a b else .inter a b

def cellTerm (join : Bool) (as bs : List Nat) (p q : Nat → Piece n α) (l : Nat) :=
  blend (termOp join) as bs (fun j => (p j).term) (fun j => (q j).term) l

def choose (join : Bool) (as bs : List Nat) (p q : Nat → Piece n α) (l : Nat) :
    Option {s : Piece n α // s.term = cellTerm join as bs p q l} :=
  if ha : l ∈ as then
    if hb : l ∈ bs then do
      let s ← endpoint (termOp join (p l).term (q l).term)
      some ⟨s.val,by simpa [cellTerm,blend,ha,hb] using s.property⟩
    else some ⟨p l,by simp [cellTerm,blend,ha,hb]⟩
  else some ⟨q l,by simp [cellTerm,blend,ha]⟩

structure Mesh (join : Bool) (as bs : List Nat) (p q : Nat → Piece n α) (keys : List Nat) where
  rows : List (Nat × Piece n α)
  provides : ∀ l ∈ keys, (lookup fallback rows l).term = cellTerm join as bs p q l

def mesh (join : Bool) (as bs : List Nat) (p q : Nat → Piece n α) :
    (keys : List Nat) → Option (Mesh join as bs p q keys)
  | [] => some ⟨[],by simp⟩
  | k::ks => do
    let hs ← choose join as bs p q k
    let tail ← mesh join as bs p q ks
    some ⟨(k,hs.val)::tail.rows,by
      intro l found
      rcases List.mem_cons.mp found with rfl | lt
      · simpa [lookup] using hs.property
      · by_cases same : l = k
        · subst l; simpa [lookup] using hs.property
        · simpa only [lookup,ite_eq_right same] using tail.provides l lt⟩

end Yulang.I143.C684.DualMesh
