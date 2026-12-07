import Yulang.I143OpenJoin686

namespace Yulang.I143.C686.OpenJoinPieces
open C684
open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (localEnv)
open UniversalPiece (Piece)
open OpenJoin (common common_sub)

variable {n : Nat} {α : Type}

def expected (a b : OpenPiece.Layout n α) (l : Nat) : TyTerm (α ⊕ Fin n) :=
  .union (a.cells l).term (b.cells l).term

structure Columns (a b : OpenPiece.Layout n α) (keys : List Nat) where
  cell : Nat → Piece n α
  certified : ∀ l ∈ keys, (cell l).term = expected a b l

private def top : Piece n α := UniversalPiece.fromTag C683.LayeredOpen.topPiece

def columns (a b : OpenPiece.Layout n α) : (keys : List Nat) → Option (Columns a b keys)
  | [] => some ⟨fun _ => top,fun _ h => by cases h⟩
  | k::rest => do
    let head ← UniversalPiece.endpoint (expected a b k)
    let tail ← columns a b rest
    pure ⟨fun l => if l = k then head.val else tail.cell l,by
      intro l h
      by_cases eq : l = k
      · subst l
        simpa using head.property
      · have m := (List.mem_cons.mp h).resolve_left eq
        simpa [eq] using tail.certified l m⟩

def layout (a b : OpenPiece.Layout n α) (relations : Columns a b (common a.constrained b.constrained)) :
    OpenPiece.Layout n α :=
  ⟨common a.mandatory b.mandatory,common a.constrained b.constrained,
    common_sub _ _ _ _ a.sub b.sub,relations.cell⟩

theorem correct (a b : OpenPiece.Layout n α) (relations : Columns a b (common a.constrained b.constrained))
    (e : α → CommonEffectRequestGeneration.Computation) (ls : Fin n → Common.Ty) :
    Common.Equivalent (.union ((a.env e).value ls) ((b.env e).value ls))
      (((layout a b relations).env e).value ls) := by
  let m := common a.mandatory b.mandatory
  let c := common a.constrained b.constrained
  let p := fun l => ((a.cells l).den e).value ls
  let q := fun l => ((b.cells l).den e).value ls
  let r := fun l => ((relations.cell l).den e).value ls
  have payload : ∀ l ∈ m ++ c, CommonSyntax.Layer.union (p l) (q l) = r l := by
    intro l inUnion
    have hit : l ∈ c := (List.mem_append.mp inUnion).elim (common_sub _ _ _ _ a.sub b.sub l) id
    change CommonSyntax.Layer.union (p l) (q l) = ((relations.cell l).den e).value ls
    rw [← (relations.cell l).interp,relations.certified l hit]
    simp only [expected,TyTerm.eval,UniversalPiece.Piece.interp]
    rfl
  change Common.Equivalent (.union (OpenOnly.concrete p a.mandatory a.constrained)
    (OpenOnly.concrete q b.mandatory b.constrained)) (OpenOnly.concrete r m c)
  rw [← MixedUnion.payload_change m c _ _ payload]
  exact OpenJoin.concrete_exact _ _ _ _ a.sub b.sub p q

def merge (a b : OpenPiece.Source n α) :
    Option {z : OpenPiece.Source n α // z.code = .union a.code b.code} := do
  let cert ← columns a.normal b.normal (common a.normal.constrained b.normal.constrained)
  let value : OpenPiece.Source n α :=
    { code := .union a.code b.code
      normal := layout a.normal b.normal cert
      view := fun e ls => Common.equivalent_trans
        ⟨Common.common_union_mono (a.view e ls).1 (b.view e ls).1,
          Common.common_union_mono (a.view e ls).2 (b.view e ls).2⟩ (correct a.normal b.normal cert e ls) }
  pure ⟨value,rfl⟩

end Yulang.I143.C686.OpenJoinPieces
