import Yulang.I143TopCellDecoder687

namespace Yulang.I143.C687.CertifiedColumns
open C684.UniversalPiece (Piece)
open Core.PresenceGeneration (TyTerm)
open C686.SplitOpenPiece (Source Columns top)
open C686.SplitAlgebraPiece (mergeSyntax mergeValue layout layout_value tracks_binary)
open C686.SplitOpenAlgebra (binary)

variable {n : Nat} {α : Type}

abbrev Decoder (n : Nat) (α : Type) :=
  (t : TyTerm (α ⊕ Fin n)) → Option {p : Piece n α // p.term = t}

def certify (decoder : Decoder n α) (terms : Nat → TyTerm (α ⊕ Fin n)) : (keys : List Nat) → Option (Columns terms keys)
  | [] => some ⟨fun _ => top,fun _ bad => by cases bad⟩
  | k::rest => do
    let p ← decoder (terms k)
    let tail ← certify decoder terms rest
    pure ⟨fun l => if l = k then p.val else tail.cell l,by
      intro l h
      by_cases eq : l = k
      · subst l
        simpa using p.property
      · simpa [eq] using tail.exact l ((List.mem_cons.mp h).resolve_left eq)⟩

def combine (decoder : Decoder n α) (op : Bool) (a b : Source n α) :
    Option {z : Source n α // z.code = binary op (.union · ·) (.inter · ·) a.code b.code} := do
  let rr ← certify decoder (mergeSyntax op a.normal b.normal).required (mergeSyntax op a.normal b.normal).m
  let oo ← certify decoder (mergeSyntax op a.normal b.normal).optional (mergeSyntax op a.normal b.normal).c
  let z : Source n α :=
    { code := binary op (.union · ·) (.inter · ·) a.code b.code
      normal := layout op a.normal b.normal rr oo
      view := fun e ls => by
        rw [layout_value]
        exact Common.equivalent_trans (tracks_binary op a b e ls)
          (C686.SplitOpenAlgebra.concrete_exact op _ _ (fun l h => a.normal.ordered l h e ls)
            (fun l h => b.normal.ordered l h e ls)) }
  pure ⟨z,rfl⟩

end Yulang.I143.C687.CertifiedColumns
